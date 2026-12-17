/**
 * From parsed statements to a `Spec` — the library's central object: the
 * signature, notations, coercions, and `@syntax` surface metadata of one
 * logical system, validated.
 *
 * Validation here is about the spec being *coherent* (token conflicts,
 * dangling names, non-invertible elab rules); whether the theory proves
 * anything is the engine's business, and axiom bodies pass through opaque.
 */

import {
  type DelimiterSet,
  delimiterRules,
  isReachableChunk,
  segment,
} from "../delimiters.js";
import {
  type Diagnostic,
  diagnostic,
  type Severity,
  type Span,
} from "../diagnostics.js";
import type { Binding } from "../term.js";
import { nameOnlyTerms, surfaceVocabulary } from "../vocabulary.js";
import {
  type ElabRule,
  type LintName,
  type OperandRelation,
  parseSyntaxAnnotation,
  type SyntaxAnnotation,
} from "./annotations.js";
import {
  type Annotation,
  type Binder,
  type ImportStatement,
  type NotationLiteral,
  type Precedence,
  parseStatements,
  type Statement,
} from "./statements.js";

/** A sort's metavariable letters, by the kind of binder that takes them. */
export interface Metavariables {
  readonly bound: readonly string[];
  readonly regular: readonly string[];
}

const NO_METAVARIABLES: Metavariables = { bound: [], regular: [] };

export interface SortInfo {
  readonly foreignAnnotations: readonly Annotation[];
  /**
   * The sort's hole token, read from the engine's own `@hole` annotation
   * (which stays in `foreignAnnotations`): each occurrence in a proof line
   * is a fresh hole of this sort. Null without one.
   */
  readonly hole: string | null;
  /**
   * `@syntax metavariables`: the letters a rule's binders of this sort
   * print as where a consumer shows the rule itself (𝒜, ℬ for `ph`, `ps`),
   * in order — `bound` for its `{x: s}` binders, `regular` for its
   * `(t: s)` ones, the same list when the annotation gave one. Both empty
   * without the annotation, when binders print as named.
   */
  readonly metavariables: Metavariables;
  readonly modifiers: readonly string[];
  readonly name: string;
  readonly roles: readonly string[];
  readonly span: Span;
  /**
   * The sort's variable tokens, read from the engine's own `@vars`
   * annotation (which stays in `foreignAnnotations` untouched — it is the
   * engine's, we only listen in). These are the surface lexicon's
   * identifiers of this sort; whether a quantifier can bind them falls
   * out of the quantifiers' binder sorts, not from here.
   */
  readonly vars: readonly string[];
  /**
   * The prefix of the sort's named unknowns, read from the engine's own
   * `@unknown` annotation (which stays in `foreignAnnotations`): a token
   * the prefix starts and is longer than (`?a`) is a named unknown of this
   * sort, one expression across the lines of a proof. Null without one.
   */
  readonly unknownPrefix: string | null;
}

export interface TermInfo {
  /**
   * The laws the engine normalizes this term modulo, read from its own
   * `@acui` annotation (which stays in `foreignAnnotations` — it is the
   * engine's, we only listen in). Null without one.
   */
  readonly acui: Acui | null;
  readonly binders: readonly Binder[];
  /**
   * The bound binders that bind, each with the arguments it binds in. A
   * `{x}` binder binds only when the return sort does not depend on it,
   * and binds in exactly the arguments whose types depend on it, as
   * mm0.md's free-variable rule reads a term. `term all {x: var} (ph: wff
   * x): wff` binds x in ph; `term v {x: var}: tm x` binds nothing, and
   * x passes through free.
   */
  readonly bindings: readonly Binding[];
  /** `@syntax elided`: supplied when an argument of its sort is missing. */
  readonly elided: boolean;
  readonly foreignAnnotations: readonly Annotation[];
  /** True when this came from a `def` rather than a `term`. */
  readonly isDef: boolean;
  /**
   * A def's body: its definiens as engine text, over `binders` and its own
   * dot-dummies. Null for a `term`, and for a def whose definiens the proof
   * file supplies. `unfoldDefinitions` reads it.
   */
  readonly definition: Definition | null;
  /**
   * `@syntax juxtaposed`: two operands written side by side denote it,
   * when their sorts fit its two arguments. The arguments and the result
   * may be three different sorts (`2v`, scalar times vector).
   */
  readonly juxtaposed: boolean;
  /**
   * `@syntax juxtaposed compound`: a parenthesized group may stand as a
   * glue operand in argument position, not just a single token. False
   * whenever `juxtaposed` is.
   */
  readonly juxtaposedCompound: boolean;
  /**
   * `@syntax juxtaposed bare-application`: an operand in argument
   * position may be a name applied without brackets (`Fgab`). False
   * whenever `juxtaposed` is.
   */
  readonly juxtaposedBareApplication: boolean;
  readonly name: string;
  /**
   * `@syntax forbid`: the unbracketed connective operands this term
   * refuses. Empty — the default — permits all three.
   * See {@link OperandRelation} for what each one names.
   */
  readonly refuses: ReadonlySet<OperandRelation>;
  /** The bound binders the return sort depends on: `x` in `wff x`. */
  readonly returnDependencies: readonly string[];
  readonly returnSort: string;
  readonly roles: readonly string[];
  readonly span: Span;
}

/**
 * A binary term's `@acui <assoc> <comm> <unit> <idem>`: the engine reads
 * nested applications of it as one flat list, rebuilt right-associated,
 * sorted where `comm` is named and deduplicated where `idem` is. Each law
 * is the rule stating it; `comm` and `idem` are null where the annotation
 * writes `_` (or, for `idem`, nothing). The term takes two arguments of
 * its own sort, and `unit` is a constant of that sort declared before it,
 * as the engine requires.
 */
export interface Acui {
  readonly assoc: string;
  readonly comm: string | null;
  readonly idem: string | null;
  readonly unit: string;
}

/**
 * A sort's `@relation <sort> <term> <refl> <trans> <symm> <transport>`:
 * the equivalence the engine reasons modulo at that sort, the binary
 * `term` with the rules stating its laws. `transport` (`rel a b > a > b`)
 * is null where the annotation writes `_`, as it does for a sort that is
 * not provable.
 */
export interface Relation {
  readonly refl: string;
  readonly sort: string;
  readonly symm: string;
  readonly term: string;
  readonly trans: string;
  readonly transport: string | null;
}

/** A def's definiens and the dot-dummies it binds. */
export interface Definition {
  readonly dummies: readonly Binder[];
  readonly text: string;
}

export interface CoercionInfo {
  readonly from: string;
  readonly name: string;
  readonly span: Span;
  readonly to: string;
}

/**
 * An axiom or theorem, as far as the surface layer is concerned: a name a
 * proof cites, the `@syntax alias` names it may cite it by instead, and the
 * `@syntax role`s that say what it is for. The statement itself passes
 * through opaque, on `Spec.statements`.
 */
export interface RuleInfo {
  /** In declaration order; never contains the rule's own name. */
  readonly aliases: readonly string[];
  /**
   * The rule the engine retries this one with when it fails to apply, read
   * from the engine's own `@fallback` annotation (which stays in
   * `foreignAnnotations` — it is the engine's, we only listen in). Always an
   * earlier rule, so following the chain ends; `null` without one.
   */
  readonly fallback: string | null;
  readonly foreignAnnotations: readonly Annotation[];
  readonly kind: "axiom" | "theorem";
  readonly name: string;
  /**
   * `@syntax role`: what this rule *is* to a consumer — a proof editor
   * looks for `assumption` to tell the lines that open a hypothesis from
   * the ones that cite a rule. Uninterpreted here, like a term's roles.
   */
  readonly roles: readonly string[];
  readonly span: Span;
}

export type NotationInfo =
  | {
      readonly form: "general";
      /** The notation statement's own binders, which its variables name. */
      readonly binders: readonly Binder[];
      readonly literals: readonly NotationLiteral[];
      readonly span: Span;
      readonly term: string;
    }
  | {
      readonly form: "simple";
      /**
       * `postfix` is `@syntax postfix`, which MM0 has no statement for: a
       * surface notation, read in student text and written by display,
       * never by engine text.
       */
      readonly fixity: "infixl" | "infixr" | "postfix" | "prefix";
      readonly prec: Precedence;
      readonly span: Span;
      readonly term: string;
      readonly token: string;
    };

/** An MM0 `infixl` or `infixr` notation: two operands, one token between. */
export function isInfixNotation(
  notation: NotationInfo,
): notation is NotationInfo & {
  readonly form: "simple";
  readonly fixity: "infixl" | "infixr";
} {
  return (
    notation.form === "simple" &&
    (notation.fixity === "infixl" || notation.fixity === "infixr")
  );
}

/** An `@syntax postfix` notation: one operand, the token after it. */
export function isPostfixNotation(
  notation: NotationInfo,
): notation is NotationInfo & {
  readonly form: "simple";
  readonly fixity: "postfix";
} {
  return notation.form === "simple" && notation.fixity === "postfix";
}

export interface Spec {
  readonly coercions: readonly CoercionInfo[];
  /**
   * The theory's own `delimiter` statement — how the *engine* cuts up math
   * strings. Single bytes, because that is all the engine's table holds.
   */
  readonly delimiters: DelimiterSet;
  readonly display: {
    readonly dropOuterParens: boolean;
    readonly rotateBrackets: readonly (readonly [string, string])[] | null;
  };
  /** Always starts with the built-in `("(", ")")` pair. */
  readonly groupingPairs: readonly (readonly [string, string])[];
  /**
   * The file's `import` statements, in order, repeats included. The spec
   * holds nothing of what they name, so a name declared there is reported
   * as undeclared: join the files first to read the whole theory.
   */
  readonly imports: readonly ImportStatement[];
  readonly lints: readonly LintName[];
  /**
   * In declaration order, `@syntax postfix` among them. The last notation
   * for a term is canonical, save that a postfix one is display's spelling
   * wherever it stands, and never engine text's.
   */
  readonly notations: readonly NotationInfo[];
  readonly elabRules: readonly ElabRule[];
  /**
   * Alias to the rule it names, over every `@syntax alias` in the spec —
   * the one lookup a proof reader needs: `ruleAliases.get(cited) ?? cited`
   * is what to hand the engine. Canonical names are not keys; a name that
   * is not an alias is already the engine's.
   */
  readonly ruleAliases: ReadonlyMap<string, string>;
  /**
   * Each sort's `@relation`, keyed by the sort, read from the engine's own
   * annotation on the axiom or theorem it sits on (the line stays foreign).
   * A second for one sort is an error (`relation_duplicate`): the engine
   * refuses the file.
   */
  readonly relations: ReadonlyMap<string, Relation>;
  /** Every axiom and theorem, keyed by name. */
  readonly rules: ReadonlyMap<string, RuleInfo>;
  readonly sorts: ReadonlyMap<string, SortInfo>;
  /** Every statement, in order, annotations intact — full fidelity. */
  readonly statements: readonly Statement[];
  /**
   * How *student* input is cut up: `delimiters` unioned with every
   * `@syntax delimiter` the spec declares. A spec that declares none gets
   * the theory's set unchanged — so writing textbook notation tight
   * (`~~P`, `Fxy`) is an explicit opt-in, never something a spec acquires
   * by accident.
   */
  readonly surfaceDelimiters: DelimiterSet;
  readonly terms: ReadonlyMap<string, TermInfo>;
}

export interface SpecParse {
  readonly diagnostics: readonly Diagnostic[];
  readonly spec: Spec;
}

/** The tokens MM0 reserves for grouping, which no notation may declare. */
const MM0_GROUPING: ReadonlySet<string> = new Set(["(", ")"]);

const TEMPLATES: Record<string, string> = {
  duplicate_declaration: "{name} is already declared",
  unknown_sort: "sort {name} is not declared",
  unknown_term: "term {name} is not declared",
  infix_arity: "an infix operator needs exactly two regular arguments",
  postfix_arity: "a postfix operator needs exactly one regular argument",
  postfix_target: "@syntax postfix must sit on the term it writes",
  unknown_notation_variable:
    "notation variable {name} is not one of the declaration's binders",
  token_conflict:
    "token {token} already has a meaning; a token may carry one parse rule",
  precedence_mixed_associativity:
    "precedence {prec} mixes infixl and infixr operators",
  grouping_token_conflict:
    "{token} is a grouping bracket and cannot also be a notation token",
  elab_duplicate_capture: "capture {name} appears twice in the pattern",
  elab_unknown_reference:
    "the template references {name}, which the pattern does not capture",
  elab_not_invertible:
    "capture {name} is not used exactly once in the template; mark the rule input-only if that is intended",
  elab_literal_split:
    "the literal {literal} is not one chunk — the delimiters read it as {chunks}; write those as separate elements",
  elab_literal_looks_like_capture:
    "the literal {literal} contains ?; a capture is its own element, so write it with spaces around it",
  juxtaposed_target: "@syntax juxtaposed must sit on a two-place term",
  juxtaposed_needs_notation:
    "a juxtaposed term needs an infix notation — adjacency inherits its precedence, and the engine cannot read invisibility",
  juxtaposed_duplicate:
    "sort {sort} is already the result of the juxtaposed term {other}, so a juxtaposed argument of that sort would not know which one to read",
  juxtaposed_overlap:
    "{term} and {other} could both take a {left} as their left operand, so adjacency after one would not know which it means",
  juxtaposed_bare_variadic:
    "bare-application is ambiguous here: {term} can stand in sort {sort}, and its argument sort {arg} is itself juxtaposed, so it would take every operand that follows",
  juxtaposed_below_prefix:
    "the juxtaposed {term} is at precedence {prec}, below {token} at {other}, so a name under {token} cannot take a juxtaposed argument; raise {term} above {other}",
  juxtaposed_bare_elided:
    "bare-application is ambiguous here: {term} can stand in sort {sort}, and its argument sort {elided} can be left out, so a following operand could be its argument or the next one",
  elided_target: "@syntax elided must sit on a term with no arguments",
  refusal_target:
    "@syntax forbid must sit on a two-place term with an infix notation",
  elided_duplicate: "sort {sort} already has an elided term",
  vars_term_conflict:
    "@vars token {token} is also a declared term; a name can be only one",
  hole_invalid: "@hole expects exactly one token",
  hole_duplicate: "a sort may carry only one @hole",
  hole_token_shared: "@hole token {token} is already the hole of sort {sort}",
  hole_token_taken:
    "@hole token {token} already has a meaning; a hole token can mean nothing else",
  unknown_invalid: "@unknown expects exactly one token",
  unknown_duplicate: "a sort may carry only one @unknown",
  unknown_prefix_shared:
    "@unknown prefix {prefix} is already the prefix of sort {sort}",
  unknown_prefix_delimited:
    "the delimiters split the @unknown prefix {prefix}, so no named unknown can be read",
  unknown_prefix_surface_delimited:
    "the surface delimiters split the @unknown prefix {prefix}, so a named unknown reads only in engine text",
  unknown_prefix_collision:
    "{token} starts with the @unknown prefix {prefix}, so it would read as a named unknown; no other token may start with it",
  role_target: "@syntax role must sit on a sort, a term, or a rule",
  alias_target: "@syntax alias must sit on an axiom or a theorem",
  metavariables_target: "@syntax metavariables must sit on a sort",
  metavariables_duplicate: "sort {sort} already has its metavariables",
  metavariable_repeated: "{name} is listed twice",
  metavariable_is_token:
    "{name} is also a name or token of the language, so a rule shown with it reads as that",
  alias_is_rule_name:
    "{alias} is already the name of a rule, so it cannot be an alias",
  alias_duplicate: "{alias} already names {rule}",
  fallback_unknown:
    "@fallback {rule} does not name an earlier axiom or theorem",
  fallback_duplicate: "a rule may carry only one @fallback",
  acui_combiner:
    "an @acui term must take two arguments of its own result sort",
  acui_unit:
    "@acui unit {unit} is not a constant of sort {sort} declared before it",
  relation_duplicate:
    "sort {sort} already has a @relation; the engine refuses a second",
  delimiter_unknown:
    "delimiter {token} is neither a notation token, a bracket, a lexicon name, an elab literal, nor a metavariable, so no input can ever be read as it",
  delimiter_token_not_delimited:
    "{token} is not a surface delimiter; it is only read when whitespace or a delimiter bounds it, so it will run into an adjacent token",
  delimiter_unreachable_name:
    "the delimiters split {name} into {chunks}, so it can never be read as one name",
  delimiter_splits_token:
    "the delimiters split the notation token {token} into {chunks}, so it can never be read; mm0.md requires a token not to contain a delimiter",
};

function report(
  diagnostics: Diagnostic[],
  id: string,
  params: Record<string, string>,
  span: Span,
  severity: Severity = "error",
): void {
  diagnostics.push(
    diagnostic(id, TEMPLATES[id] ?? id, params, span, severity),
  );
}

/** {@link TermInfo.bindings} for these binders and return dependencies. */
function bindingsOf(
  binders: readonly Binder[],
  returnDependencies: readonly string[],
): Binding[] {
  const bindings: Binding[] = [];

  binders.forEach((binder, at) => {
    if (!binder.binds || returnDependencies.includes(binder.name)) {
      return;
    }

    const scope: number[] = [];

    binders.forEach((other, index) => {
      if (
        !other.binds &&
        "dependencies" in other.type &&
        other.type.dependencies.includes(binder.name)
      ) {
        scope.push(index);
      }
    });

    bindings.push({ binder: at, scope });
  });

  return bindings;
}

/**
 * A term's `@acui`, checked as the engine checks it on reading the line:
 * a line short of three words is ignored, the term must take two regular
 * arguments of its own sort, and the unit must be a constant of that sort
 * declared earlier. The laws are checked by the engine once declared,
 * which may be later or in a proof file, so they are not checked here. The
 * engine keeps the last of several.
 */
function readAcui(
  foreign: readonly Annotation[],
  binders: readonly Binder[],
  returnSort: string,
  terms: ReadonlyMap<string, TermInfo>,
  diagnostics: Diagnostic[],
): Acui | null {
  let acui: Acui | null = null;

  for (const annotation of foreign) {
    const [head, assoc, comm, unit, idem] = annotation.text
      .trim()
      .split(/\s+/);

    if (
      head !== "@acui" ||
      assoc === undefined ||
      comm === undefined ||
      unit === undefined
    ) {
      continue;
    }

    if (
      binders.length !== 2 ||
      binders.some(
        (binder) => binder.binds || binderSortOf(binder) !== returnSort,
      )
    ) {
      report(diagnostics, "acui_combiner", {}, annotation.span);
      continue;
    }

    const constant = terms.get(unit);

    if (
      constant === undefined ||
      constant.binders.length !== 0 ||
      constant.returnSort !== returnSort
    ) {
      report(
        diagnostics,
        "acui_unit",
        { sort: returnSort, unit },
        annotation.span,
      );
      continue;
    }

    acui = {
      assoc,
      comm: comm === "_" ? null : comm,
      idem: idem === undefined || idem === "_" ? null : idem,
      unit,
    };
  }

  return acui;
}

/** The binder count an application must fill (bound and regular alike). */
function regularBinders(binders: readonly Binder[]): readonly Binder[] {
  return binders.filter((binder) => !binder.binds);
}

function binderSortOf(binder: Binder): string {
  return "sort" in binder.type ? binder.type.sort : "";
}

interface TokenMeaning {
  readonly key: string;
  readonly term: string;
}

/**
 * One line per parse rule a token can carry. Two identical lines are a
 * pointless duplicate but not an ambiguity; anything else sharing a token
 * is a conflict.
 */
function meaningOf(notation: NotationInfo): TokenMeaning | null {
  if (notation.form === "simple") {
    return {
      key: `${notation.fixity}:${String(notation.prec)}`,
      term: notation.term,
    };
  }

  const first = notation.literals[0];

  if (first === undefined || first.kind !== "constant") {
    return null;
  }

  return { key: "general", term: notation.term };
}

/** Where each notation constant was declared, for pointing a diagnostic. */
function tokenSpans(spec: Spec): Map<string, Span> {
  const spans = new Map<string, Span>();

  for (const notation of spec.notations) {
    const constants =
      notation.form === "simple"
        ? [notation.token]
        : notation.literals
            .filter((literal) => literal.kind === "constant")
            .map((literal) => literal.token);

    for (const token of constants) {
      if (!spans.has(token)) {
        spans.set(token, notation.span);
      }
    }
  }

  return spans;
}

/**
 * A notation token a delimiter cuts through is dead: mm0.md forbids it
 * outright ("a declared token must not contain a delimiter token as a
 * substring"), the engine cannot read it either, and the printer never
 * picks it as a spelling. A warning rather than an error, since the
 * engine tolerates the declaration — `/\\` beside `∧` in a file whose
 * `[x/t]` makes `/` a delimiter — and so does everything here.
 */
function reportDeadTokens(spec: Spec, diagnostics: Diagnostic[]): void {
  // The theory's own delimiters, not the surface set: a token the surface
  // letters split (`tsub` under forallx) is an engine-only notation, and
  // `delimiter_token_not_delimited` already says so. A postfix token is
  // the exception: the engine never reads one, so only the surface
  // delimiters can kill it.
  const rules = delimiterRules(spec.delimiters);
  const surfaceRules = delimiterRules(spec.surfaceDelimiters);
  const postfix = new Set(
    spec.notations
      .filter(isPostfixNotation)
      .map((notation) => notation.token),
  );
  const spans = tokenSpans(spec);

  for (const token of surfaceVocabulary(spec).tokens) {
    const span = spans.get(token);
    const reading = postfix.has(token) ? surfaceRules : rules;

    if (span === undefined || isReachableChunk(token, reading)) {
      continue;
    }

    report(
      diagnostics,
      "delimiter_splits_token",
      { chunks: segment(token, rules).join(" "), token },
      span,
      "warning",
    );
  }
}

/**
 * A metavariable the language could also read — a notation token, a
 * bracket, a letter or variable — would make a rule shown with it say
 * something else (`A ∧ B` with a sentence letter `A`). A warning, since
 * nothing reads a metavariable back: the shown rule is only misleading.
 */
function checkMetavariables(
  spec: Spec,
  spans: ReadonlyMap<string, Span>,
  diagnostics: Diagnostic[],
): void {
  const { names, tokens } = surfaceVocabulary(spec);

  for (const sort of spec.sorts.values()) {
    const span = spans.get(sort.name);

    if (span === undefined) {
      continue;
    }

    const { bound, regular } = sort.metavariables;

    for (const name of new Set([...bound, ...regular])) {
      if (tokens.has(name) || names.has(name)) {
        report(
          diagnostics,
          "metavariable_is_token",
          { name },
          span,
          "warning",
        );
      }
    }
  }
}

/**
 * The one token a sort's `@hole` or `@unknown` annotation names, or null
 * without one. The engine refuses a second annotation on the sort, and one
 * that names no token or several; so does this.
 */
function sortToken(
  foreign: readonly Annotation[],
  tag: "@hole" | "@unknown",
  id: "hole" | "unknown",
  diagnostics: Diagnostic[],
): string | null {
  let found: string | null = null;
  let seen = false;

  for (const annotation of foreign) {
    const words = annotation.text.trim().split(/\s+/);

    if (words[0] !== tag) {
      continue;
    }

    if (seen) {
      report(diagnostics, `${id}_duplicate`, {}, annotation.span);
      continue;
    }

    seen = true;

    if (words.length !== 2 || words[1] === undefined) {
      report(diagnostics, `${id}_invalid`, {}, annotation.span);
      continue;
    }

    found = words[1];
  }

  return found;
}

/**
 * Hole tokens and `@unknown` prefixes against the rest of the vocabulary,
 * as the engine checks them: a hole token means nothing else, a prefix
 * belongs to one sort and survives the delimiters whole, and no other
 * token starts with a prefix — so a token is a hole, a named unknown, or
 * neither, wherever it stands. A `@vars` token may equal a prefix, which
 * then names no unknown, as the engine has it; and a sort's hole token may
 * be its own prefix (`?` for both).
 */
function checkHoles(spec: Spec, diagnostics: Diagnostic[]): void {
  const holes = new Map<string, string>();
  const prefixes = new Map<string, string>();

  for (const sort of spec.sorts.values()) {
    if (sort.hole !== null) {
      const other = holes.get(sort.hole);

      if (other === undefined) {
        holes.set(sort.hole, sort.name);
      } else {
        report(
          diagnostics,
          "hole_token_shared",
          { sort: other, token: sort.hole },
          sort.span,
        );
      }
    }

    if (sort.unknownPrefix !== null) {
      const prefix = sort.unknownPrefix;
      const other = prefixes.get(prefix);

      if (other === undefined) {
        prefixes.set(prefix, sort.name);
      } else {
        report(
          diagnostics,
          "unknown_prefix_shared",
          { prefix, sort: other },
          sort.span,
        );
      }

      // The engine refuses a prefix its own delimiters split; one only the
      // surface set splits is the theory's to keep, readable as engine text.
      if (!isReachableChunk(prefix, delimiterRules(spec.delimiters))) {
        report(
          diagnostics,
          "unknown_prefix_delimited",
          { prefix },
          sort.span,
        );
      } else if (
        !isReachableChunk(prefix, delimiterRules(spec.surfaceDelimiters))
      ) {
        report(
          diagnostics,
          "unknown_prefix_surface_delimited",
          { prefix },
          sort.span,
          "warning",
        );
      }
    }
  }

  if (holes.size === 0 && prefixes.size === 0) {
    return;
  }

  const { names, tokens } = surfaceVocabulary(spec);

  for (const [token, sort] of holes) {
    const own = prefixes.get(token);

    if (
      names.has(token) ||
      tokens.has(token) ||
      (own !== undefined && own !== sort) ||
      [...prefixes.keys()].some(
        (prefix) => token.length > prefix.length && token.startsWith(prefix),
      )
    ) {
      report(
        diagnostics,
        "hole_token_taken",
        { token },
        spec.sorts.get(sort)?.span ?? { end: 0, start: 0 },
      );
    }
  }

  for (const [prefix, sort] of prefixes) {
    const span = spec.sorts.get(sort)?.span ?? { end: 0, start: 0 };
    const taken = [
      ...[...names].flatMap(([name, ref]) =>
        name.startsWith(prefix) &&
        (ref.kind === "term" || name.length > prefix.length)
          ? [name]
          : [],
      ),
      ...[...tokens].filter((token) => token.startsWith(prefix)),
    ];

    for (const token of new Set(taken)) {
      report(
        diagnostics,
        "unknown_prefix_collision",
        { prefix, token },
        span,
      );
    }
  }
}

/**
 * The surface delimiter set, checked against the vocabulary it has to cut
 * up. Only runs when the spec declares `@syntax delimiter`: a spec that
 * declares none is read under the theory's own delimiters, where tokens
 * are whitespace-separated and none of this can bite.
 */
function checkSurfaceDelimiters(
  spec: Spec,
  declarations: readonly { entries: readonly string[]; span: Span }[],
  diagnostics: Diagnostic[],
): void {
  const fallback = declarations[0]?.span;

  if (fallback === undefined) {
    return;
  }

  const vocabulary = surfaceVocabulary(spec);
  const rules = delimiterRules(spec.surfaceDelimiters);
  const declared = new Set([
    ...spec.surfaceDelimiters.left,
    ...spec.surfaceDelimiters.right,
  ]);

  // A delimiter nothing can be classified as cuts input into pieces the
  // parser must then reject — a boundary with no meaning behind it. An elab
  // literal is a meaning: the layer reads that chunk before the parser does,
  // and a delimiter is the only way to give it its own chunk when it is
  // glued to a name (`x'`).
  const literals = new Set(
    [...matchedLiterals(spec)].map(({ token }) => token),
  );
  // A metavariable is never read, but a shown rule is printed against these
  // delimiters, and one that delimits sets tight there (`∀𝑥𝒜`, `{𝑥/𝑐}`)
  // where it would otherwise be spaced off as a possible chunk-mate.
  const metavariables = new Set(
    [...spec.sorts.values()].flatMap(
      ({ metavariables: { bound, regular } }) => [...bound, ...regular],
    ),
  );

  for (const { entries, span } of declarations) {
    for (const entry of entries) {
      if (
        !vocabulary.tokens.has(entry) &&
        !vocabulary.names.has(entry) &&
        !literals.has(entry) &&
        !metavariables.has(entry)
      ) {
        report(diagnostics, "delimiter_unknown", { token: entry }, span);
      }
    }
  }

  // A token that is not itself a delimiter still reads when whitespace or a
  // delimiter bounds it — `P->Q` is fine with the letters declared — so this
  // is advice, not breakage. What it warns about is two such tokens
  // meeting: `->~` is one chunk unless one of them delimits.
  const spans = tokenSpans(spec);

  for (const token of vocabulary.tokens) {
    if (!declared.has(token)) {
      report(
        diagnostics,
        "delimiter_token_not_delimited",
        { token },
        spans.get(token) ?? fallback,
        "warning",
      );
    }
  }

  // A name the delimiters split apart is unreachable: segmentation happens
  // before anything knows the name exists, so no bracketing recovers it.
  // Only a term with no other spelling is at stake; a notated term's name
  // is MM0's application syntax, still reachable under the engine's own
  // delimiters. Elided terms are exempt — they are supplied by the parser
  // and dropped by the printer, never typed.
  const nameOnly = nameOnlyTerms(spec);

  for (const [name, ref] of vocabulary.names) {
    if (
      ref.kind === "term" &&
      (spec.terms.get(ref.term)?.elided === true || !nameOnly.has(ref.term))
    ) {
      continue;
    }

    if (isReachableChunk(name, rules)) {
      continue;
    }

    const span =
      ref.kind === "term"
        ? spec.terms.get(ref.term)?.span
        : spec.sorts.get(ref.sort)?.span;

    report(
      diagnostics,
      "delimiter_unreachable_name",
      { chunks: segment(name, rules).join(" "), name },
      span ?? fallback,
    );
  }
}

/**
 * Elab literals against the delimiters that will cut up the text they have
 * to match. A literal need not be declared vocabulary — that is the point
 * of the layer — but it is matched one chunk at a time, so a literal the
 * delimiters split can never match anything, and a rule that quietly does
 * nothing is the failure this reader exists to prevent.
 */
function checkElabLiterals(spec: Spec, diagnostics: Diagnostic[]): void {
  const rules = delimiterRules(spec.surfaceDelimiters);

  const check = (token: string, span: Span): void => {
    // `parsePattern` splits on whitespace, so `(?x:var)` arrives as one
    // literal rather than three elements. It would trip the split check
    // below as well, but this names the actual mistake.
    if (token.includes("?")) {
      report(
        diagnostics,
        "elab_literal_looks_like_capture",
        { literal: token },
        span,
      );
      return;
    }

    if (!isReachableChunk(token, rules)) {
      report(
        diagnostics,
        "elab_literal_split",
        { chunks: segment(token, rules).join(" "), literal: token },
        span,
      );
    }
  };

  for (const { token, span } of matchedLiterals(spec)) {
    check(token, span);
  }
}

/**
 * Every elab literal some direction matches against text: each rule's
 * pattern literals, and the template literals of every rule that is not
 * `input-only`, since delaboration runs the rule inverted, where the
 * template's literals *are* the pattern.
 */
function* matchedLiterals(
  spec: Spec,
): Generator<{ readonly token: string; readonly span: Span }> {
  for (const rule of spec.elabRules) {
    const elements = rule.inputOnly
      ? rule.pattern
      : [...rule.pattern, ...rule.template];

    for (const element of elements) {
      if (element.kind === "literal") {
        yield { token: element.token, span: rule.span };
      }
    }
  }
}

export function parseSpec(source: string): SpecParse {
  const { statements, diagnostics: parseDiagnostics } =
    parseStatements(source);
  const diagnostics: Diagnostic[] = [...parseDiagnostics];

  const sorts = new Map<string, SortInfo>();
  const terms = new Map<string, TermInfo>();
  const coercions: CoercionInfo[] = [];
  const rules = new Map<string, RuleInfo>();
  const relations = new Map<string, Relation>();
  const ruleAliases = new Map<string, string>();
  const notations: NotationInfo[] = [];
  const elabRules: ElabRule[] = [];
  const lints: LintName[] = [];
  const delimitersLeft = new Set<string>();
  const delimitersRight = new Set<string>();
  const surfaceLeft = new Set<string>();
  const surfaceRight = new Set<string>();
  const surfaceDeclarations: {
    readonly entries: readonly string[];
    readonly span: Span;
  }[] = [];
  const groupingPairs: (readonly [string, string])[] = [["(", ")"]];
  let dropOuterParens = false;
  let rotateBrackets: readonly (readonly [string, string])[] | null = null;

  // ── First pass: split each statement's annotations, collect declarations.

  interface Attached {
    readonly annotation: SyntaxAnnotation;
    readonly span: Span;
    readonly statement: Statement;
  }

  const attached: Attached[] = [];

  for (const statement of statements) {
    const foreign: Annotation[] = [];

    for (const annotation of statement.annotations) {
      const parsed = parseSyntaxAnnotation(annotation.text, annotation.span);

      if (parsed === null) {
        foreign.push(annotation);
        continue;
      }

      if (parsed.diagnostic !== null) {
        diagnostics.push(parsed.diagnostic);
        continue;
      }

      // A notation like MM0's own, so it joins them where it is written:
      // just before the term it sits on.
      if (parsed.annotation.kind === "postfix") {
        if (statement.kind === "term" || statement.kind === "def") {
          notations.push({
            fixity: "postfix",
            form: "simple",
            prec: parsed.annotation.prec,
            span: annotation.span,
            term: statement.name,
            token: parsed.annotation.token,
          });
        } else {
          report(diagnostics, "postfix_target", {}, annotation.span);
        }
        continue;
      }

      attached.push({
        annotation: parsed.annotation,
        span: annotation.span,
        statement,
      });
    }

    switch (statement.kind) {
      case "sort": {
        // Sorts and terms are separate namespaces (peano.mm0 declares a
        // sort `nat` and a def `nat`); each name may be declared once
        // within its own.
        if (sorts.has(statement.name)) {
          report(
            diagnostics,
            "duplicate_declaration",
            { name: statement.name },
            statement.span,
          );
          break;
        }

        // The engine's `@vars` pools are this library's variable lexicon
        // too; the lines stay foreign (they are the engine's to keep).
        const vars: string[] = [];

        for (const annotation of foreign) {
          const match = /^@vars\s+(.+)$/.exec(annotation.text.trim());

          if (match !== null) {
            vars.push(
              ...(match[1] ?? "").split(/\s+/).filter((w) => w.length > 0),
            );
          }
        }

        sorts.set(statement.name, {
          foreignAnnotations: foreign,
          hole: sortToken(foreign, "@hole", "hole", diagnostics),
          metavariables: NO_METAVARIABLES,
          modifiers: statement.modifiers,
          name: statement.name,
          roles: [],
          span: statement.span,
          unknownPrefix: sortToken(
            foreign,
            "@unknown",
            "unknown",
            diagnostics,
          ),
          vars,
        });
        break;
      }

      case "term":
      case "def": {
        if (terms.has(statement.name)) {
          report(
            diagnostics,
            "duplicate_declaration",
            { name: statement.name },
            statement.span,
          );
          break;
        }

        const returnType =
          statement.returnChain[statement.returnChain.length - 1];
        const returnSort = returnType?.sort ?? "";
        const returnDependencies = returnType?.dependencies ?? [];

        // Arrow sugar (`a > b > c`) desugars to extra anonymous regular
        // binders so arity means one thing everywhere downstream. A
        // def's dot-dummies go the other way: they are variables of the
        // definiens, never arguments, so they are no part of the
        // syntax.
        const extra: Binder[] = statement.returnChain
          .slice(0, -1)
          .map((type) => ({
            binds: false,
            dummy: false,
            name: "_",
            span: type.span,
            type,
          }));
        const arguments_ = statement.binders.filter(
          (binder) => !binder.dummy,
        );
        const binders = [...arguments_, ...extra];

        terms.set(statement.name, {
          acui: readAcui(foreign, binders, returnSort, terms, diagnostics),
          binders,
          bindings: bindingsOf(binders, returnDependencies),
          elided: false,
          foreignAnnotations: foreign,
          isDef: statement.kind === "def",
          definition:
            statement.kind === "def" && statement.definiens !== null
              ? {
                  dummies: statement.binders.filter((binder) => binder.dummy),
                  text: statement.definiens.text,
                }
              : null,
          juxtaposed: false,
          juxtaposedCompound: false,
          juxtaposedBareApplication: false,
          name: statement.name,
          refuses: new Set(),
          returnDependencies,
          returnSort,
          roles: [],
          span: statement.span,
        });
        break;
      }

      case "coercion": {
        coercions.push({
          from: statement.from,
          name: statement.name,
          span: statement.span,
          to: statement.to,
        });
        break;
      }

      case "delimiter": {
        for (const ch of statement.left) {
          delimitersLeft.add(ch);
        }
        for (const ch of statement.right) {
          delimitersRight.add(ch);
        }
        break;
      }

      case "simple-notation": {
        notations.push({
          form: "simple",
          fixity: statement.fixity,
          prec: statement.prec,
          span: statement.span,
          term: statement.term,
          token: statement.token,
        });
        break;
      }

      case "notation": {
        notations.push({
          form: "general",
          binders: statement.binders,
          literals: statement.literals,
          span: statement.span,
          term: statement.term,
        });

        for (const literal of statement.literals) {
          if (
            literal.kind === "variable" &&
            !statement.binders.some((b) => b.name === literal.name)
          ) {
            report(
              diagnostics,
              "unknown_notation_variable",
              { name: literal.name },
              literal.span,
            );
          }
        }
        break;
      }

      case "axiom":
      case "theorem": {
        // The engine refuses a second declaration of a name; recording it
        // once here keeps the alias table from ever being ambiguous.
        if (rules.has(statement.name)) {
          report(
            diagnostics,
            "duplicate_declaration",
            { name: statement.name },
            statement.span,
          );
          break;
        }

        // The engine's `@fallback` is read like `@vars`: the line stays
        // foreign, and the reader checks what the engine would, so a chain
        // a consumer follows always points backwards and ends.
        let fallback: string | null = null;
        let fallbacks = 0;

        for (const annotation of foreign) {
          const [head, target = ""] = annotation.text.trim().split(/\s+/);

          if (head !== "@fallback") {
            continue;
          }

          fallbacks += 1;

          if (fallbacks > 1) {
            report(diagnostics, "fallback_duplicate", {}, annotation.span);
            continue;
          }

          if (rules.has(target)) {
            fallback = target;
          } else {
            report(
              diagnostics,
              "fallback_unknown",
              { rule: target },
              annotation.span,
            );
          }
        }

        // `@relation` likewise. The engine checks each law's shape once
        // the law is declared, which may be later or in a proof file;
        // what it refuses on reading the line is a second bundle for one
        // sort, and a line short of six words it ignores.
        for (const annotation of foreign) {
          const [head, sort, term, refl, trans, symm, transport] =
            annotation.text.trim().split(/\s+/);

          if (
            head !== "@relation" ||
            sort === undefined ||
            term === undefined ||
            refl === undefined ||
            trans === undefined ||
            symm === undefined ||
            transport === undefined
          ) {
            continue;
          }

          if (relations.has(sort)) {
            report(
              diagnostics,
              "relation_duplicate",
              { sort },
              annotation.span,
            );
            continue;
          }

          relations.set(sort, {
            refl,
            sort,
            symm,
            term,
            trans,
            transport: transport === "_" ? null : transport,
          });
        }

        rules.set(statement.name, {
          aliases: [],
          fallback,
          roles: [],
          foreignAnnotations: foreign,
          kind: statement.kind,
          name: statement.name,
          span: statement.span,
        });
        break;
      }
    }
  }

  // ── Second pass: interpret @syntax annotations now that names resolve.

  const juxtaposedBySort = new Map<string, string>();
  const juxtaposedTerms: {
    name: string;
    result: string;
    left: string;
    right: string;
    span: Span;
  }[] = [];
  const bareApplicationSpans = new Map<string, Span>();
  const elidedBySort = new Map<string, string>();
  const metavariableSpans = new Map<string, Span>();

  for (const { annotation, span, statement } of attached) {
    switch (annotation.kind) {
      case "juxtaposed": {
        const info =
          statement.kind === "term" || statement.kind === "def"
            ? terms.get(statement.name)
            : undefined;
        const [first, second, ...rest] =
          info === undefined ? [] : regularBinders(info.binders);
        const sort = info?.returnSort ?? "";

        if (
          info === undefined ||
          info.binders.length !== 2 ||
          first === undefined ||
          second === undefined ||
          rest.length > 0
        ) {
          report(diagnostics, "juxtaposed_target", {}, span);
          break;
        }

        // An *infix* notation specifically: adjacency stands in for the
        // written operator, so it needs a precedence and an associativity
        // to inherit — and the engine cannot read invisibility either way.
        if (
          !notations.some(
            (notation) =>
              notation.term === info.name && isInfixNotation(notation),
          )
        ) {
          report(diagnostics, "juxtaposed_needs_notation", {}, span);
          break;
        }

        const other = juxtaposedBySort.get(sort);

        if (other !== undefined) {
          report(diagnostics, "juxtaposed_duplicate", { sort, other }, span);
          break;
        }

        juxtaposedBySort.set(sort, info.name);
        juxtaposedTerms.push({
          name: info.name,
          result: sort,
          left: binderSortOf(first),
          right: binderSortOf(second),
          span,
        });

        if (annotation.bareApplication) {
          bareApplicationSpans.set(sort, span);
        }

        terms.set(info.name, {
          ...info,
          juxtaposed: true,
          juxtaposedCompound: annotation.compound,
          juxtaposedBareApplication: annotation.bareApplication,
        });
        break;
      }

      case "elided": {
        const info =
          statement.kind === "term" || statement.kind === "def"
            ? terms.get(statement.name)
            : undefined;

        if (info === undefined || regularBinders(info.binders).length !== 0) {
          report(diagnostics, "elided_target", {}, span);
          break;
        }

        if (elidedBySort.has(info.returnSort)) {
          report(
            diagnostics,
            "elided_duplicate",
            { sort: info.returnSort },
            span,
          );
          break;
        }

        elidedBySort.set(info.returnSort, info.name);
        terms.set(info.name, { ...info, elided: true });
        break;
      }

      case "role": {
        if (statement.kind === "sort") {
          const info = sorts.get(statement.name);

          if (info !== undefined) {
            sorts.set(statement.name, {
              ...info,
              roles: [...info.roles, annotation.role],
            });
          }
          break;
        }

        if (statement.kind === "axiom" || statement.kind === "theorem") {
          const info = rules.get(statement.name);

          if (info !== undefined) {
            rules.set(statement.name, {
              ...info,
              roles: [...info.roles, annotation.role],
            });
          }
          break;
        }

        if (statement.kind !== "term" && statement.kind !== "def") {
          report(diagnostics, "role_target", {}, span);
          break;
        }

        const info = terms.get(statement.name);

        if (info !== undefined) {
          terms.set(statement.name, {
            ...info,
            roles: [...info.roles, annotation.role],
          });
        }
        break;
      }

      case "metavariables": {
        const info =
          statement.kind === "sort" ? sorts.get(statement.name) : undefined;

        if (info === undefined) {
          report(diagnostics, "metavariables_target", {}, span);
          break;
        }

        if (metavariableSpans.has(info.name)) {
          report(
            diagnostics,
            "metavariables_duplicate",
            { sort: info.name },
            span,
          );
          break;
        }

        // A letter once across both lists: a rule with a bound and a
        // regular binder of the sort could otherwise show both as it.
        const seen = new Set<string>();
        const keep = (list: readonly string[]): string[] =>
          list.filter((name) => {
            if (seen.has(name)) {
              report(diagnostics, "metavariable_repeated", { name }, span);
              return false;
            }
            seen.add(name);
            return true;
          });
        const bound = keep(annotation.bound);
        const regular =
          annotation.regular === annotation.bound
            ? bound
            : keep(annotation.regular);

        metavariableSpans.set(info.name, span);
        sorts.set(info.name, { ...info, metavariables: { bound, regular } });
        break;
      }

      case "alias": {
        const info =
          statement.kind === "axiom" || statement.kind === "theorem"
            ? rules.get(statement.name)
            : undefined;

        if (info === undefined) {
          report(diagnostics, "alias_target", {}, span);
          break;
        }

        for (const alias of annotation.names) {
          // A proof citing this name must mean one rule. The rule's own
          // name is the engine's, and another rule's alias is taken.
          if (rules.has(alias)) {
            report(diagnostics, "alias_is_rule_name", { alias }, span);
            continue;
          }

          const owner = ruleAliases.get(alias);

          if (owner !== undefined) {
            if (owner !== info.name) {
              report(
                diagnostics,
                "alias_duplicate",
                { alias, rule: owner },
                span,
              );
            }
            continue;
          }

          ruleAliases.set(alias, info.name);
          const current = rules.get(info.name) ?? info;
          rules.set(info.name, {
            ...current,
            aliases: [...current.aliases, alias],
          });
        }
        break;
      }

      case "brackets": {
        for (const pair of annotation.pairs) {
          const exists = groupingPairs.some(
            ([open, close]) => open === pair[0] && close === pair[1],
          );

          if (!exists) {
            groupingPairs.push(pair);
          }
        }
        break;
      }

      case "delimiter": {
        for (const entry of annotation.left) {
          surfaceLeft.add(entry);
        }

        for (const entry of annotation.right) {
          surfaceRight.add(entry);
        }

        surfaceDeclarations.push({
          entries: [...new Set([...annotation.left, ...annotation.right])],
          span,
        });
        break;
      }

      case "forbid": {
        const info =
          statement.kind === "term" || statement.kind === "def"
            ? terms.get(statement.name)
            : undefined;

        // Only an infix two-place term can *have* an unbracketed connective
        // operand, so anywhere else the annotation would sit and do nothing.
        if (
          info === undefined ||
          regularBinders(info.binders).length !== 2 ||
          !notations.some(
            (notation) =>
              notation.term === info.name && isInfixNotation(notation),
          )
        ) {
          report(diagnostics, "refusal_target", {}, span);
          break;
        }

        terms.set(info.name, {
          ...info,
          refuses: new Set([...info.refuses, ...annotation.relations]),
        });
        break;
      }

      case "lint": {
        if (!lints.includes(annotation.name)) {
          lints.push(annotation.name);
        }
        break;
      }

      case "display-drop-outer-parens": {
        dropOuterParens = true;
        break;
      }

      case "display-rotate-brackets": {
        rotateBrackets = annotation.pairs;
        break;
      }

      case "elab": {
        elabRules.push(annotation.rule);
        break;
      }
    }
  }

  // ── Validation over the collected spec.

  for (const info of terms.values()) {
    for (const binder of info.binders) {
      if ("sort" in binder.type && !sorts.has(binder.type.sort)) {
        report(
          diagnostics,
          "unknown_sort",
          { name: binder.type.sort },
          binder.type.span,
        );
      }
    }

    if (info.returnSort !== "" && !sorts.has(info.returnSort)) {
      report(
        diagnostics,
        "unknown_sort",
        { name: info.returnSort },
        info.span,
      );
    }
  }

  for (const sort of sorts.values()) {
    for (const token of sort.vars) {
      if (terms.has(token)) {
        report(diagnostics, "vars_term_conflict", { token }, sort.span);
      }
    }
  }

  for (const coercion of coercions) {
    if (!terms.has(coercion.name)) {
      report(
        diagnostics,
        "unknown_term",
        { name: coercion.name },
        coercion.span,
      );
    }
    for (const sort of [coercion.from, coercion.to]) {
      if (!sorts.has(sort)) {
        report(diagnostics, "unknown_sort", { name: sort }, coercion.span);
      }
    }
  }

  // The sorts `from` coerces to, itself included.
  const reachable = (from: string): Set<string> => {
    const seen = new Set<string>([from]);
    const queue = [from];

    while (queue.length > 0) {
      const at = queue.shift() as string;

      for (const coercion of coercions) {
        if (coercion.from === at && !seen.has(coercion.to)) {
          seen.add(coercion.to);
          queue.push(coercion.to);
        }
      }
    }

    return seen;
  };
  // A sort that coerces to both `a` and `b`, if one does.
  const meet = (a: string, b: string): string | undefined =>
    [...sorts.keys()].find((sort) => {
      const to = reachable(sort);

      return to.has(a) && to.has(b);
    });

  // Adjacency is an invisible operator, and the left operand's sort alone
  // says which: no two juxtaposed terms may take the same left operand,
  // counting coercions. With `mul` on terms and an argument comma on
  // sequences of them, `Fab` is `F(a·b)` or `F(a, b)`; with scalar and
  // number products on the left of a number, `klv` is `(kl)v` or
  // `k(lv)`, and nothing in the text says which.
  for (const [index, term] of juxtaposedTerms.entries()) {
    for (const other of juxtaposedTerms.slice(0, index)) {
      const left = meet(term.left, other.left);

      if (left !== undefined) {
        report(
          diagnostics,
          "juxtaposed_overlap",
          { term: term.name, other: other.name, left },
          term.span,
        );
        break;
      }
    }
  }

  // A juxtaposed argument is read at its combiner's precedence, as a
  // prefix notation's operand is, so it cannot stand under a prefix
  // notation that binds tighter: with the argument comma at 10 under a
  // quantifier at 40, `∀xRxy` has no reading. Warn where a name taking
  // the juxtaposed sort could be that prefix notation's operand.
  for (const term of juxtaposedTerms) {
    const canonical = notations
      .filter(
        (notation) =>
          notation.term === term.name && isInfixNotation(notation),
      )
      .at(-1);
    const prec =
      canonical?.form === "simple" && typeof canonical.prec === "number"
        ? canonical.prec
        : undefined;

    if (prec === undefined) {
      continue;
    }

    const heads = new Set(
      [...terms.values()]
        .filter((info) => {
          // A juxtaposed argument belongs to a name applied without a
          // notation, over one argument of the juxtaposed sort.
          const regular = regularBinders(info.binders);

          return (
            regular.length === 1 &&
            regular[0] !== undefined &&
            binderSortOf(regular[0]) === term.result &&
            !notations.some((notation) => notation.term === info.name)
          );
        })
        .map((info) => info.returnSort),
    );
    const under = notations.find((notation) => {
      if (
        notation.form !== "simple" ||
        notation.fixity !== "prefix" ||
        (typeof notation.prec === "number" && notation.prec <= prec)
      ) {
        return false;
      }

      const operand = regularBinders(
        terms.get(notation.term)?.binders ?? [],
      ).at(-1);

      return (
        operand !== undefined &&
        [...heads].some((sort) => reachable(sort).has(binderSortOf(operand)))
      );
    });

    if (under?.form === "simple") {
      report(
        diagnostics,
        "juxtaposed_below_prefix",
        {
          term: term.name,
          prec: String(prec),
          token: under.token,
          other: String(under.prec),
        },
        term.span,
        "warning",
      );
    }
  }

  // Bare application in a glued slot reads a name's arguments off the
  // operands that follow it; that is ambiguous when one of those
  // arguments may also be left out — `Fga` is `F(g(a))` or `F(g, a)`
  // with g's argument elided. Refuse the flag there rather than guess.
  for (const [sort, span] of bareApplicationSpans) {
    for (const info of terms.values()) {
      if (
        info.name === juxtaposedBySort.get(sort) ||
        coercions.some((coercion) => coercion.name === info.name) ||
        !reachable(info.returnSort).has(sort)
      ) {
        continue;
      }

      const argSorts = regularBinders(info.binders).map(binderSortOf);
      const elided = argSorts.find((argSort) => elidedBySort.has(argSort));
      // Under the flag a name in the slot opens its own slot over a
      // juxtaposed argument sort, which takes every operand after it:
      // `Rhab` is `R(h(a), b)` or `R(h(a, b))`.
      const variadic = argSorts.find((argSort) =>
        juxtaposedBySort.has(argSort),
      );

      if (elided !== undefined) {
        report(
          diagnostics,
          "juxtaposed_bare_elided",
          { term: info.name, sort, elided },
          span,
        );
        break;
      }

      if (variadic !== undefined) {
        report(
          diagnostics,
          "juxtaposed_bare_variadic",
          { term: info.name, sort, arg: variadic },
          span,
        );
        break;
      }
    }
  }

  const tokenMeanings = new Map<string, { key: string; term: string }>();

  for (const notation of notations) {
    const info = terms.get(notation.term);

    if (info === undefined) {
      report(
        diagnostics,
        "unknown_term",
        { name: notation.term },
        notation.span,
      );
      continue;
    }

    if (
      isInfixNotation(notation) &&
      (regularBinders(info.binders).length !== 2 ||
        info.binders.some((b) => b.binds))
    ) {
      report(diagnostics, "infix_arity", {}, notation.span);
    }

    if (
      isPostfixNotation(notation) &&
      (regularBinders(info.binders).length !== 1 ||
        info.binders.some((b) => b.binds))
    ) {
      report(diagnostics, "postfix_arity", {}, notation.span);
    }

    const token =
      notation.form === "simple"
        ? notation.token
        : notation.literals[0]?.kind === "constant"
          ? notation.literals[0].token
          : null;
    const meaning = meaningOf(notation);

    if (token === null || meaning === null) {
      continue;
    }

    const existing = tokenMeanings.get(token);

    if (existing !== undefined) {
      if (existing.key !== meaning.key || existing.term !== meaning.term) {
        report(diagnostics, "token_conflict", { token }, notation.span);
      }
      continue;
    }

    tokenMeanings.set(token, meaning);
  }

  const precFixities = new Map<number, Set<"infixl" | "infixr">>();

  for (const notation of notations) {
    if (isInfixNotation(notation) && typeof notation.prec === "number") {
      const set = precFixities.get(notation.prec) ?? new Set();
      set.add(notation.fixity);
      precFixities.set(notation.prec, set);

      if (set.size > 1) {
        report(
          diagnostics,
          "precedence_mixed_associativity",
          { prec: String(notation.prec) },
          notation.span,
        );
      }
    }
  }

  // Two rules, of different reach. A grouping bracket cannot *lead* a
  // notation: where an operand starts, the parser could not tell a group
  // from the notation. Later in a notation a bracket is harmless to the
  // parser, which reads a constant only where the notation expects it, so
  // `($box[$:max) a ($]$:0)` coexists with `[ ]` grouping. But `(` and `)`
  // are refused anywhere, because MM0 reserves them: they "are reserved
  // for grouping" and the engine refuses a theory that declares either in
  // any notation (mm0.md, notations), the closing `)` of
  // `($f($:max) x ($)$:0)` included.
  const grouping = new Set(groupingPairs.flat());

  for (const notation of notations) {
    const leading =
      notation.form === "simple"
        ? notation.token
        : notation.literals[0]?.kind === "constant"
          ? notation.literals[0].token
          : null;
    const tokens =
      notation.form === "simple"
        ? [notation.token]
        : notation.literals.flatMap((literal) =>
            literal.kind === "constant" ? [literal.token] : [],
          );

    for (const token of new Set(tokens)) {
      if (
        MM0_GROUPING.has(token) ||
        (token === leading && grouping.has(token))
      ) {
        report(
          diagnostics,
          "grouping_token_conflict",
          { token },
          notation.span,
        );
      }
    }
  }

  for (const rule of elabRules) {
    const captures = new Map<string, number>();

    for (const element of rule.pattern) {
      if (element.kind === "capture") {
        if (captures.has(element.name)) {
          report(
            diagnostics,
            "elab_duplicate_capture",
            { name: element.name },
            rule.span,
          );
        }
        captures.set(element.name, 0);
      }
    }

    for (const element of rule.template) {
      if (element.kind === "reference") {
        const count = captures.get(element.name);

        if (count === undefined) {
          report(
            diagnostics,
            "elab_unknown_reference",
            { name: element.name },
            rule.span,
          );
          continue;
        }

        captures.set(element.name, count + 1);
      }
    }

    if (!rule.inputOnly) {
      for (const [name, count] of captures) {
        if (count !== 1) {
          report(diagnostics, "elab_not_invertible", { name }, rule.span);
        }
      }
    }
  }

  const spec: Spec = {
    coercions,
    delimiters: { left: delimitersLeft, right: delimitersRight },
    display: { dropOuterParens, rotateBrackets },
    groupingPairs,
    imports: statements.filter((one) => one.kind === "import"),
    lints,
    notations,
    elabRules,
    relations,
    ruleAliases,
    rules,
    sorts,
    statements,
    // The union: what the engine splits on, plus what the textbook does.
    surfaceDelimiters: {
      left: new Set([...delimitersLeft, ...surfaceLeft]),
      right: new Set([...delimitersRight, ...surfaceRight]),
    },
    terms,
  };

  reportDeadTokens(spec, diagnostics);
  checkMetavariables(spec, metavariableSpans, diagnostics);
  checkSurfaceDelimiters(spec, surfaceDeclarations, diagnostics);
  checkElabLiterals(spec, diagnostics);
  checkHoles(spec, diagnostics);

  return { diagnostics, spec };
}
