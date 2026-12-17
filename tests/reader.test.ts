import { describe, expect, test } from "bun:test";
import { readFile } from "node:fs/promises";
import { loadCompiler } from "@aufbau/compiler";
import type { AssertStatement } from "../src/index";
import { parseSpec } from "../src/index";

const zachPath = new URL("./fixtures/zach.mm0", import.meta.url).pathname;

/** Diagnostic ids only — the assertion shape used all over this file. */
function ids(result: ReturnType<typeof parseSpec>): string[] {
  return result.diagnostics.map((d) => d.id);
}

describe("reading a real theory", () => {
  test("zach.mm0 reads clean and complete", async () => {
    const source = await readFile(zachPath, "utf8");
    const { spec, diagnostics } = parseSpec(source);

    expect(diagnostics).toEqual([]);

    expect([...spec.sorts.keys()].sort()).toEqual([
      "ctx",
      "name",
      "seq",
      "tm",
      "var",
      "wff",
    ]);
    expect(spec.terms.size).toBe(22);
    expect(spec.coercions.map((c) => c.name).sort()).toEqual([
      "hyp",
      "n2t",
      "t2s",
      "v2t",
    ]);
    expect(spec.notations).toHaveLength(12);
    expect([...spec.delimiters.left].sort()).toEqual(
      ["(", ")", ",", "/", ";", "[", "]"].sort(),
    );

    // The sequent turnstile: infixl nd: $⊢$ prec 0.
    const nd = spec.notations.find(
      (n) => n.form === "simple" && n.term === "nd",
    );
    expect(nd).toMatchObject({ fixity: "infixl", prec: 0, token: "⊢" });

    // The substitution mixfix keeps its literal shape.
    const sbf = spec.notations.find(
      (n) => n.form === "general" && n.term === "sb_f",
    );
    expect(sbf?.form === "general" && sbf.literals[0]).toMatchObject({
      kind: "constant",
      token: "[",
      prec: 41,
    });

    // A quantifier's binder structure survives: {x: var} (p: wff x).
    const all = spec.terms.get("all");
    expect(all?.binders).toHaveLength(2);
    expect(all?.binders[0]).toMatchObject({ binds: true, name: "x" });
    expect(all?.binders[1]?.type).toMatchObject({
      sort: "wff",
      dependencies: ["x"],
    });

    // Foreign annotations pass through where they were written.
    const scomma = spec.terms.get("scomma");
    expect(scomma?.foreignAnnotations.map((a) => a.text)).toEqual([
      "@acui seq_assoc _ snil _",
    ]);
    expect(
      spec.sorts.get("var")?.foreignAnnotations.map((a) => a.text),
    ).toEqual(["@vars x y z"]);

    // …and `@vars` is *also* read: the engine's variable pools are the
    // surface lexicon's variables.
    expect(spec.sorts.get("var")?.vars).toEqual(["x", "y", "z"]);
    expect(spec.sorts.get("name")?.vars).toEqual(["a", "b", "c", "d"]);

    // Axioms and theorems ride along opaque, annotations intact.
    const axioms = spec.statements.filter(
      (s): s is AssertStatement => s.kind === "axiom",
    );
    expect(axioms.length).toBeGreaterThan(20);
    const allIntro = axioms.find((s) => s.name === "all_intro");
    expect(allIntro?.annotations.map((a) => a.text.split(" ")[0])).toEqual([
      "@view",
      "@recover",
    ]);
  });
});

describe("@syntax annotations", () => {
  const CALGARYISH = `
delimiter $ ( ) $;
provable sort wff;
--| @vars x y z
sort var;
--| @vars a b c d e
sort name;
sort tm;
sort seq;
term v2t (x: var): tm;
coercion v2t: var > tm;
term t2s (t: tm): seq;
coercion t2s: tm > seq;
term n2t (a: name): tm;
coercion n2t: name > tm;
--| @syntax elided
term snil: seq;
--| @syntax juxtaposed
term scomma (s t: seq): seq;
infixl scomma: $,$ prec 60;
--| @syntax role predicate
term F (s: seq): wff;
term G (s: seq): wff;
--| @syntax role conditional
--| @syntax forbid chain nest
term imp (p q: wff): wff;
infixr imp: $->$ prec 25;
infixr imp: $→$ prec 25;
term and (p q: wff): wff;
infixl and: $/\\$ prec 30;
infixl and: $∧$ prec 30;
--| @syntax brackets ( ) [ ]
--| @syntax lint parenthesize-binary-only
--| @syntax lint closed-sentences
--| @syntax display drop-outer-parens
--| @syntax elab $ ?F:wff ?ts:tm+ $ => $ ?F ( ?ts,* ) $
term all {x: var} (p: wff x): wff;
prefix all: $∀$ prec 46;
`;

  test("a spec fragment carries every axis", () => {
    const { spec, diagnostics } = parseSpec(CALGARYISH);

    expect(diagnostics).toEqual([]);

    // The lexicon: `@vars` pools on the sorts, ordinary declarations for
    // the letters, and the two per-term flags.
    expect(spec.sorts.get("var")?.vars).toEqual(["x", "y", "z"]);
    expect(spec.sorts.get("name")?.vars).toEqual(["a", "b", "c", "d", "e"]);
    expect(spec.terms.get("snil")).toMatchObject({
      elided: true,
      juxtaposed: false,
    });
    expect(spec.terms.get("scomma")).toMatchObject({
      elided: false,
      juxtaposed: true,
    });
    expect(spec.terms.get("F")?.returnSort).toBe("wff");

    expect(spec.groupingPairs).toEqual([
      ["(", ")"],
      ["[", "]"],
    ]);
    // The refusal flags ride onto their term, one relation each.
    expect([...(spec.terms.get("imp")?.refuses ?? [])].sort()).toEqual([
      "chain",
      "nest",
    ]);
    expect(spec.terms.get("and")?.refuses.size ?? 0).toBe(0);
    expect(spec.lints).toEqual([
      "parenthesize-binary-only",
      "closed-sentences",
    ]);
    expect(spec.display.dropOuterParens).toBe(true);
    expect(spec.display.rotateBrackets).toBeNull();

    // The role rode the annotation onto its term.
    expect(spec.terms.get("imp")?.roles).toEqual(["conditional"]);
    expect(spec.terms.get("F")?.roles).toEqual(["predicate"]);

    // Alias spellings are plain repeated notations; order is declaration
    // order, so the printer's canonical pick (last) is the Unicode one.
    const imps = spec.notations.filter((n) => n.term === "imp");
    expect(imps.map((n) => (n.form === "simple" ? n.token : ""))).toEqual([
      "->",
      "→",
    ]);

    // The elab rule parsed structurally.
    expect(spec.elabRules).toHaveLength(1);
    expect(spec.elabRules[0]?.pattern).toEqual([
      { kind: "capture", name: "F", class: "wff", quantifier: "" },
      { kind: "capture", name: "ts", class: "tm", quantifier: "+" },
    ]);
    expect(spec.elabRules[0]?.template).toEqual([
      { kind: "reference", name: "F", separator: null },
      { kind: "literal", token: "(" },
      { kind: "reference", name: "ts", separator: "," },
      { kind: "literal", token: ")" },
    ]);
    expect(spec.elabRules[0]?.inputOnly).toBe(false);
  });
});

describe("spec validation", () => {
  const WFF = "provable sort wff;\n";

  test("duplicate declarations are reported", () => {
    const result = parseSpec(`${WFF}sort wff;`);
    expect(ids(result)).toEqual(["duplicate_declaration"]);
  });

  test("an unknown sort in a term is reported", () => {
    const result = parseSpec(`${WFF}term p (a: gap): wff;`);
    expect(ids(result)).toEqual(["unknown_sort"]);
  });

  test("a notation for an undeclared term is reported", () => {
    const result = parseSpec(`${WFF}infixl ghost: $+$ prec 30;`);
    expect(ids(result)).toEqual(["unknown_term"]);
  });

  test("an infix notation on a non-binary term is reported", () => {
    const result = parseSpec(
      `${WFF}term neg (p: wff): wff;\ninfixl neg: $-$ prec 30;`,
    );
    expect(ids(result)).toEqual(["infix_arity"]);
  });

  test("one token cannot carry two precedences", () => {
    const result = parseSpec(
      `${WFF}term a (p q: wff): wff;\nterm b (p q: wff): wff;\n` +
        "infixl a: $+$ prec 30;\ninfixl b: $+$ prec 40;",
    );
    expect(ids(result)).toEqual(["token_conflict"]);
  });

  test("a precedence level cannot mix associativities", () => {
    const result = parseSpec(
      `${WFF}term a (p q: wff): wff;\nterm b (p q: wff): wff;\n` +
        "infixl a: $+$ prec 30;\ninfixr b: $*$ prec 30;",
    );
    expect(ids(result)).toEqual(["precedence_mixed_associativity"]);
  });

  test("a grouping bracket cannot also be a notation token", () => {
    const result = parseSpec(
      `${WFF}term box (p: wff): wff;\nprefix box: $[$ prec 40;\n` +
        "--| @syntax brackets [ ]\nsort other;",
    );
    expect(ids(result)).toEqual(["grouping_token_conflict"]);
  });

  test("a closing ) is refused, reported at the notation", () => {
    // The closing constant, not the leading one: `f(` is a token of its
    // own, and only the `)` after the argument is the grouping bracket.
    const source = `${WFF}term f (p: wff): wff;\nnotation f (p: wff): wff = ($f($:max) p ($)$:0);`;
    const result = parseSpec(source);

    expect(ids(result)).toEqual(["grouping_token_conflict"]);
    expect(result.diagnostics[0]?.message).toContain(")");

    const span = result.diagnostics[0]?.span;

    expect(source.slice(span?.start, span?.end)).toStartWith("notation f");
  });

  test("( and ) are MM0's grouping, with no brackets annotation", async () => {
    // mm0.md: "The tokens ( and ) are not permitted to be declared in any
    // notation command; they are reserved for grouping." The engine
    // refuses such a theory outright, so a spec that reads clean here
    // would only fail later, wherever the engine first sees it.
    const sources = [
      `${WFF}term box (p: wff): wff;\nprefix box: $($ prec 40;`,
      `${WFF}term f (p: wff): wff;\nnotation f (p: wff): wff = ($f$:max) ($($:max) p ($)$:0);`,
    ];
    const compiler = await loadCompiler();

    for (const source of sources) {
      expect(ids(parseSpec(source))).toContain("grouping_token_conflict");
      expect(compiler.compile(source, "").ok).toBe(false);
    }

    // A variant pair is only refused where it would lead: a closing `]`
    // later in a notation is read only where the notation expects it, so it
    // coexists with `[ ]` grouping, in the engine and here.
    const boxed = `delimiter $ ( [ $ $ ) ] $;
--| @syntax brackets ( ) [ ]
--| @syntax delimiter $ box[ $ $ ] $
${WFF}term p: wff;
term box (a: wff): wff;
notation box (a: wff): wff = ($box[$:max) a ($]$:0);`;

    expect(ids(parseSpec(boxed))).toEqual([]);
    expect(compiler.compile(`${boxed}\naxiom ax: $ box[ p ] $;`, "").ok).toBe(
      true,
    );

    // `(` inside a longer token is not the bracket, for either of them.
    const glued = `${WFF}term f (p: wff): wff;\nprefix f: $f($ prec max;`;

    expect(ids(parseSpec(glued))).toEqual([]);
    expect(compiler.compile(glued, "").ok).toBe(true);
  });

  test("elab rules must be invertible unless marked input-only", () => {
    const dropped = parseSpec(
      `${WFF}--| @syntax elab $ ?a:wff ?b:wff $ => $ ?a $\nsort s2;`,
    );
    expect(ids(dropped)).toEqual(["elab_not_invertible"]);

    const marked = parseSpec(
      `${WFF}--| @syntax elab $ ?a:wff ?b:wff $ => $ ?a $ input-only\nsort s2;`,
    );
    expect(ids(marked)).toEqual([]);

    const unknown = parseSpec(
      `${WFF}--| @syntax elab $ ?a:wff $ => $ ?a ?b $\nsort s2;`,
    );
    expect(ids(unknown)).toEqual(["elab_unknown_reference"]);

    const duplicated = parseSpec(
      `${WFF}--| @syntax elab $ ?a:wff ?a:wff $ => $ ?a $ input-only\nsort s2;`,
    );
    expect(ids(duplicated)).toEqual(["elab_duplicate_capture"]);
  });

  test("juxtaposed demands a two-place term with a notation", () => {
    const onSort = parseSpec(`--| @syntax juxtaposed\n${WFF}`);
    expect(ids(onSort)).toEqual(["juxtaposed_target"]);

    const onUnary = parseSpec(
      `${WFF}--| @syntax juxtaposed\nterm neg (p: wff): wff;`,
    );
    expect(ids(onUnary)).toEqual(["juxtaposed_target"]);

    // The two arguments and the result may be three different sorts.
    const mixedSorts = parseSpec(
      `${WFF}sort tm;\n--| @syntax juxtaposed\nterm eq (s t: tm): wff;\ninfixl eq: $=$ prec 50;`,
    );
    expect(ids(mixedSorts)).toEqual([]);

    // No notation: the engine could never read what adjacency means.
    const unnotated = parseSpec(
      `${WFF}--| @syntax juxtaposed\nterm both (p q: wff): wff;`,
    );
    expect(ids(unnotated)).toEqual(["juxtaposed_needs_notation"]);

    // A prefix notation is not enough either: the adjacency arc inherits
    // precedence and associativity from an *infix* spelling.
    const prefixOnly = parseSpec(
      `${WFF}--| @syntax juxtaposed\nterm both (p q: wff): wff;\nprefix both: $&$ prec 30;`,
    );
    expect(ids(prefixOnly)).toEqual(["juxtaposed_needs_notation"]);

    const twice = parseSpec(
      `${WFF}--| @syntax juxtaposed\nterm a (p q: wff): wff;\ninfixl a: $+$ prec 30;\n` +
        "--| @syntax juxtaposed\nterm b (p q: wff): wff;\ninfixl b: $*$ prec 40;",
    );
    expect(ids(twice)).toEqual(["juxtaposed_duplicate"]);
  });

  test("no two juxtaposed terms take the same left operand", () => {
    const SORTS = `${WFF}sort tm;\nsort seq;\nterm one (t: tm): seq;\ncoercion one: tm > seq;\n`;
    const SEQ =
      "--| @syntax juxtaposed\nterm sc (s t: seq): seq;\ninfixl sc: $,$ prec 10;\n";

    // `ab` over terms is a product, and also a sequence of two.
    const product = parseSpec(
      `${SORTS}${SEQ}--| @syntax juxtaposed\nterm mul (s t: tm): tm;\ninfixl mul: $*$ prec 70;`,
    );
    expect(ids(product)).toEqual(["juxtaposed_overlap"]);
    expect(product.diagnostics[0]?.message).toBe(
      "mul and sc could both take a tm as their left operand, so adjacency after one would not know which it means",
    );

    // A scalar product and a product of scalars both follow a scalar:
    // `klv` is `(kl)v` or `k(lv)`, whatever the right operands' sorts.
    const scalar = parseSpec(
      `${SORTS}sort vec;\n--| @syntax juxtaposed\nterm smul (k: tm) (v: vec): vec;\ninfixr smul: $.$ prec 70;\n` +
        "--| @syntax juxtaposed\nterm nmul (k l: tm): tm;\ninfixl nmul: $*$ prec 80;",
    );
    expect(ids(scalar)).toEqual(["juxtaposed_overlap"]);

    // Left sorts that nothing coerces to both: no overlap.
    const apart = parseSpec(
      `${SORTS}sort vec;\nsort num;\n--| @syntax juxtaposed\nterm smul (k: tm) (v: vec): vec;\ninfixr smul: $.$ prec 70;\n` +
        "--| @syntax juxtaposed\nterm dot (v w: vec): num;\ninfixl dot: $*$ prec 50;",
    );
    expect(ids(apart)).toEqual([]);
  });

  test("juxtaposed takes the compound flag, and nothing else", () => {
    const compound = parseSpec(
      `${WFF}--| @syntax juxtaposed compound\nterm both (p q: wff): wff;\ninfixl both: $&$ prec 30;`,
    );
    expect(ids(compound)).toEqual([]);
    expect(compound.spec.terms.get("both")).toMatchObject({
      juxtaposed: true,
      juxtaposedCompound: true,
    });

    const bare = parseSpec(
      `${WFF}--| @syntax juxtaposed\nterm both (p q: wff): wff;\ninfixl both: $&$ prec 30;`,
    );
    expect(bare.spec.terms.get("both")).toMatchObject({
      juxtaposed: true,
      juxtaposedCompound: false,
    });

    const unknown = parseSpec(
      `${WFF}--| @syntax juxtaposed nonsense\nterm both (p q: wff): wff;\ninfixl both: $&$ prec 30;`,
    );
    expect(ids(unknown)).toEqual(["syntax_bad_juxtaposed"]);
  });

  test("elided demands a nullary term, one per sort", () => {
    const onUnary = parseSpec(
      `${WFF}--| @syntax elided\nterm neg (p: wff): wff;`,
    );
    expect(ids(onUnary)).toEqual(["elided_target"]);

    const twice = parseSpec(
      `${WFF}--| @syntax elided\nterm t1: wff;\n--| @syntax elided\nterm t2: wff;`,
    );
    expect(ids(twice)).toEqual(["elided_duplicate"]);
  });

  test("role annotations check their attachment", () => {
    const onDelimiter = parseSpec(
      `${WFF}--| @syntax role sentence\ndelimiter $ ( ) $;`,
    );
    expect(ids(onDelimiter)).toEqual(["role_target"]);
  });

  test("a role sits on a rule too, beside its aliases", () => {
    const { spec, diagnostics } = parseSpec(
      `${WFF}term t: wff;\n--| @syntax role assumption\n--| @syntax alias AS\naxiom ax: $ t $;\n--| @syntax role premise\ntheorem pr: $ t $;`,
    );
    expect(diagnostics).toEqual([]);
    expect(spec.rules.get("ax")?.roles).toEqual(["assumption"]);
    expect(spec.rules.get("ax")?.aliases).toEqual(["AS"]);
    expect(spec.rules.get("pr")?.roles).toEqual(["premise"]);
  });

  test("a role sits on a sort as readily as on a term, uninterpreted", () => {
    const { spec, diagnostics } = parseSpec(
      "--| @syntax role sentence\nsort wff;\n--| @syntax role falsum\nterm bot: wff;",
    );
    expect(diagnostics).toEqual([]);
    expect(spec.sorts.get("wff")?.roles).toEqual(["sentence"]);
    expect(spec.terms.get("bot")?.roles).toEqual(["falsum"]);
  });

  test("metavariables are the letters a sort's rule binders print as", () => {
    const { spec, diagnostics } = parseSpec(
      "--| @syntax metavariables $ 𝒜 ℬ 𝒞 $\nsort wff;\n--| @syntax metavariables $ Γ Δ $\nsort ctx;\nsort tm;",
    );
    expect(diagnostics).toEqual([]);
    // One list serves both kinds of binder.
    expect(spec.sorts.get("wff")?.metavariables).toEqual({
      bound: ["𝒜", "ℬ", "𝒞"],
      regular: ["𝒜", "ℬ", "𝒞"],
    });
    expect(spec.sorts.get("ctx")?.metavariables.regular).toEqual(["Γ", "Δ"]);
    // Without the annotation a binder prints as named.
    expect(spec.sorts.get("tm")?.metavariables).toEqual({
      bound: [],
      regular: [],
    });
  });

  test("two metavariable lists are the bound binders', then the regular ones'", () => {
    const { spec, diagnostics } = parseSpec(
      "--| @syntax metavariables $ 𝑥 𝑦 𝑧 $ $ 𝑡 𝑢 $\nsort obj;",
    );
    expect(diagnostics).toEqual([]);
    expect(spec.sorts.get("obj")?.metavariables).toEqual({
      bound: ["𝑥", "𝑦", "𝑧"],
      regular: ["𝑡", "𝑢"],
    });
  });

  test("metavariables sit on a sort, once, each letter once", () => {
    const onTerm = parseSpec(
      `${WFF}--| @syntax metavariables $ 𝒜 $\nterm t: wff;`,
    );
    expect(ids(onTerm)).toEqual(["metavariables_target"]);

    for (const bad of ["", "$ $", "𝒜 ℬ", "$ 𝒜 $ $ $", "$ 𝒜 $ ℬ"]) {
      const parse = parseSpec(`--| @syntax metavariables ${bad}\nsort wff;`);
      expect(ids(parse)).toEqual(["syntax_bad_metavariables"]);
    }

    const twice = parseSpec(
      "--| @syntax metavariables $ 𝒜 $\n--| @syntax metavariables $ ℬ $\nsort wff;",
    );
    expect(ids(twice)).toEqual(["metavariables_duplicate"]);
    expect(twice.spec.sorts.get("wff")?.metavariables.regular).toEqual(["𝒜"]);

    const repeated = parseSpec(
      "--| @syntax metavariables $ 𝒜 ℬ 𝒜 $\nsort wff;",
    );
    expect(ids(repeated)).toEqual(["metavariable_repeated"]);
    expect(repeated.spec.sorts.get("wff")?.metavariables.regular).toEqual([
      "𝒜",
      "ℬ",
    ]);

    // A letter in both lists would let a bound and a regular binder of one
    // rule show as the same letter.
    const across = parseSpec(
      "--| @syntax metavariables $ 𝑥 𝑦 $ $ 𝑡 𝑥 $\nsort obj;",
    );
    expect(ids(across)).toEqual(["metavariable_repeated"]);
    expect(across.spec.sorts.get("obj")?.metavariables).toEqual({
      bound: ["𝑥", "𝑦"],
      regular: ["𝑡"],
    });
  });

  test("a metavariable may be a delimiter, so a shown rule sets it tight", () => {
    const declared = parseSpec(
      "--| @syntax delimiter $ 𝒜 ℬ $\n--| @syntax metavariables $ 𝒜 ℬ $\nsort wff;",
    );
    expect(ids(declared)).not.toContain("delimiter_unknown");

    // Undeclared anywhere, it is still a delimiter nothing can be.
    const stray = parseSpec("--| @syntax delimiter $ 𝒞 $\nsort wff;");
    expect(ids(stray)).toContain("delimiter_unknown");
  });

  test("a metavariable the language also reads is a warning", () => {
    const { diagnostics } = parseSpec(
      "--| @syntax metavariables $ A ¬ B $\nsort wff;\nterm A: wff;\nterm neg (p: wff): wff;\nprefix neg: $¬$ prec 40;",
    );
    expect(
      diagnostics.map(({ id, params, severity }) => ({
        id,
        name: params.name,
        severity,
      })),
    ).toEqual([
      { id: "metavariable_is_token", name: "A", severity: "warning" },
      { id: "metavariable_is_token", name: "¬", severity: "warning" },
    ]);
  });

  test("an alias is a further name a proof may cite a rule by", () => {
    const { spec, diagnostics } = parseSpec(
      `${WFF}term t: wff;
--| @syntax alias ∧I &I
axiom and_intro: $ t $;
--| @syntax alias ∧E
--| @syntax alias ^E
theorem and_elim: $ t $;
axiom plain: $ t $;`,
    );
    expect(diagnostics).toEqual([]);
    expect([...spec.rules.keys()]).toEqual([
      "and_intro",
      "and_elim",
      "plain",
    ]);
    expect(spec.rules.get("and_intro")?.aliases).toEqual(["∧I", "&I"]);
    expect(spec.rules.get("and_elim")?.aliases).toEqual(["∧E", "^E"]);
    expect(spec.rules.get("and_elim")?.kind).toBe("theorem");
    expect(spec.rules.get("plain")?.aliases).toEqual([]);
    expect([...spec.ruleAliases]).toEqual([
      ["∧I", "and_intro"],
      ["&I", "and_intro"],
      ["∧E", "and_elim"],
      ["^E", "and_elim"],
    ]);
    // The lookup a proof reader makes: an alias resolves, a name stands.
    expect(spec.ruleAliases.get("∧I") ?? "∧I").toBe("and_intro");
    expect(spec.ruleAliases.get("and_intro") ?? "and_intro").toBe(
      "and_intro",
    );
  });

  test("an alias must mean exactly one rule", () => {
    const onTerm = parseSpec(`${WFF}--| @syntax alias t'\nterm t: wff;`);
    expect(ids(onTerm)).toEqual(["alias_target"]);

    const empty = parseSpec(
      `${WFF}term t: wff;\n--| @syntax alias\naxiom a: $ t $;`,
    );
    expect(ids(empty)).toEqual(["syntax_bad_alias"]);

    // A rule's name is the engine's; aliasing it, from any rule, is refused.
    const ownName = parseSpec(
      `${WFF}term t: wff;\naxiom b: $ t $;\n--| @syntax alias a b\naxiom a: $ t $;`,
    );
    expect(ids(ownName)).toEqual([
      "alias_is_rule_name",
      "alias_is_rule_name",
    ]);
    expect(ownName.spec.rules.get("a")?.aliases).toEqual([]);

    // The same alias on two rules keeps its first owner.
    const shared = parseSpec(
      `${WFF}term t: wff;\n--| @syntax alias X\naxiom a: $ t $;\n--| @syntax alias X\naxiom b: $ t $;`,
    );
    expect(ids(shared)).toEqual(["alias_duplicate"]);
    expect(shared.spec.ruleAliases.get("X")).toBe("a");
    expect(shared.spec.rules.get("b")?.aliases).toEqual([]);

    // Repeating an alias on its own rule is idle, not a conflict.
    const repeated = parseSpec(
      `${WFF}term t: wff;\n--| @syntax alias X X\naxiom a: $ t $;`,
    );
    expect(ids(repeated)).toEqual([]);
    expect(repeated.spec.rules.get("a")?.aliases).toEqual(["X"]);

    // Two declarations of one rule name: the engine refuses it, and so
    // does the index, which would otherwise not know which one an alias meant.
    const twice = parseSpec(
      `${WFF}term t: wff;\naxiom a: $ t $;\naxiom a: $ t $;`,
    );
    expect(ids(twice)).toEqual(["duplicate_declaration"]);
  });

  test("the engine's @fallback is read onto the rule, and left foreign", () => {
    const { spec, diagnostics } = parseSpec(
      `${WFF}term t: wff;
axiom and_elim_l: $ t $;
--| @fallback and_elim_l
--| @syntax alias ∧E
axiom and_elim_r: $ t $;`,
    );
    expect(diagnostics).toEqual([]);
    expect(spec.rules.get("and_elim_r")?.fallback).toBe("and_elim_l");
    expect(spec.rules.get("and_elim_l")?.fallback).toBeNull();
    // Still the engine's line, which it reads after the strip.
    expect(
      spec.rules.get("and_elim_r")?.foreignAnnotations.map((a) => a.text),
    ).toEqual(["@fallback and_elim_l"]);
  });

  test("a @fallback names one earlier rule, as the engine requires", () => {
    // Forwards, to itself, or to nothing: a chain that could loop or dangle.
    const later = parseSpec(
      `${WFF}term t: wff;\n--| @fallback b\naxiom a: $ t $;\naxiom b: $ t $;`,
    );
    expect(ids(later)).toEqual(["fallback_unknown"]);
    expect(later.spec.rules.get("a")?.fallback).toBeNull();
    expect(
      ids(parseSpec(`${WFF}term t: wff;\n--| @fallback a\naxiom a: $ t $;`)),
    ).toEqual(["fallback_unknown"]);
    expect(
      ids(parseSpec(`${WFF}term t: wff;\n--| @fallback\naxiom a: $ t $;`)),
    ).toEqual(["fallback_unknown"]);

    // Two on one rule: the first stands.
    const twice = parseSpec(
      `${WFF}term t: wff;\naxiom a: $ t $;\naxiom b: $ t $;\n--| @fallback a\n--| @fallback b\naxiom c: $ t $;`,
    );
    expect(ids(twice)).toEqual(["fallback_duplicate"]);
    expect(twice.spec.rules.get("c")?.fallback).toBe("a");
  });

  test("the engine's @acui is read onto its term, and left foreign", () => {
    const { spec, diagnostics } = parseSpec(`sort ctx;
term emp: ctx;
--| @acui ctx_assoc ctx_comm emp ctx_idem
term join (g h: ctx): ctx;
term nil: ctx;
--| @acui seq_assoc _ nil _
term seq (g h: ctx): ctx;
--| @acui seq_assoc _ nil
term cat (g h: ctx): ctx;`);

    expect(diagnostics).toEqual([]);
    expect(spec.terms.get("join")?.acui).toEqual({
      assoc: "ctx_assoc",
      comm: "ctx_comm",
      idem: "ctx_idem",
      unit: "emp",
    });
    expect(spec.terms.get("seq")?.acui).toEqual({
      assoc: "seq_assoc",
      comm: null,
      idem: null,
      unit: "nil",
    });
    // The engine reads a missing idempotence law as none.
    expect(spec.terms.get("cat")?.acui?.idem).toBeNull();
    expect(spec.terms.get("emp")?.acui).toBeNull();
    expect(
      spec.terms.get("join")?.foreignAnnotations.map((a) => a.text),
    ).toEqual(["@acui ctx_assoc ctx_comm emp ctx_idem"]);
  });

  test("an @acui term and unit have the shapes the engine requires", () => {
    const CTX = "sort ctx;\nsort other;\nterm emp: ctx;\nterm o: other;\n";
    const acui = (line: string, term: string) =>
      parseSpec(`${CTX}--| @acui a _ ${line}\n${term}`);

    expect(ids(acui("emp _", "term f (g: ctx): ctx;"))).toEqual([
      "acui_combiner",
    ]);
    expect(ids(acui("emp _", "term f (g: ctx) (h: other): ctx;"))).toEqual([
      "acui_combiner",
    ]);
    expect(ids(acui("emp _", "term f {g: ctx} (h: ctx): ctx;"))).toEqual([
      "acui_combiner",
    ]);
    expect(ids(acui("o _", "term f (g h: ctx): ctx;"))).toEqual([
      "acui_unit",
    ]);
    expect(ids(acui("_ _", "term f (g h: ctx): ctx;"))).toEqual([
      "acui_unit",
    ]);
    // Declared after the combiner is too late.
    expect(
      ids(
        parseSpec(
          "sort ctx;\n--| @acui a _ late _\nterm f (g h: ctx): ctx;\nterm late: ctx;",
        ),
      ),
    ).toEqual(["acui_unit"]);
    // Short of a unit, the engine ignores the line.
    const short = acui("", "term f (g h: ctx): ctx;");
    expect(ids(short)).toEqual([]);
    expect(short.spec.terms.get("f")?.acui).toBeNull();
  });

  test("the engine's @relation is read per sort, once", () => {
    const { spec, diagnostics } = parseSpec(`${WFF}sort nat;
term bi (a b: wff): wff;
term eq (a b: nat): wff;
--| @relation wff bi biid bitr bisym mpbi
axiom biid (a: wff): $ bi a a $;
--| @relation nat eq eq_refl eq_trans eq_sym _
--| @relation nat eq too few
axiom eq_refl (a: nat): $ eq a a $;`);

    expect(diagnostics).toEqual([]);
    expect(spec.relations.get("wff")).toEqual({
      refl: "biid",
      sort: "wff",
      symm: "bisym",
      term: "bi",
      trans: "bitr",
      transport: "mpbi",
    });
    expect(spec.relations.get("nat")?.transport).toBeNull();
    expect(
      spec.rules.get("biid")?.foreignAnnotations.map((a) => a.text),
    ).toEqual(["@relation wff bi biid bitr bisym mpbi"]);

    const twice = parseSpec(`${WFF}term bi (a b: wff): wff;
--| @relation wff bi r t s m
axiom r (a: wff): $ bi a a $;
--| @relation wff bi r2 t s m
axiom r2 (a: wff): $ bi a a $;`);
    // The engine refuses the file, so it is an error, not a choice.
    expect(twice.diagnostics).toMatchObject([
      { id: "relation_duplicate", severity: "error" },
    ]);
  });

  test("a @vars token cannot also be a declared term", () => {
    const conflict = parseSpec(`--| @vars a b\nsort wff;\nterm a: wff;`);
    expect(ids(conflict)).toEqual(["vars_term_conflict"]);
  });

  test("malformed @syntax lines name their problem", () => {
    expect(ids(parseSpec("--| @syntax banana\nsort wff;"))).toEqual([
      "syntax_unknown_subcommand",
    ]);
    expect(ids(parseSpec("--| @syntax lint tidy-desk\nsort wff;"))).toEqual([
      "syntax_unknown_lint",
    ]);
    expect(ids(parseSpec("--| @syntax elab nope\nsort wff;"))).toEqual([
      "syntax_bad_elab",
    ]);
    expect(ids(parseSpec("--| @syntax brackets (\nsort wff;"))).toEqual([
      "syntax_bad_brackets",
    ]);
    expect(ids(parseSpec("--| @syntax forbid\nsort wff;"))).toEqual([
      "syntax_bad_forbid",
    ]);
    expect(
      ids(parseSpec("--| @syntax forbid chain wobble\nsort wff;")),
    ).toEqual(["syntax_bad_forbid"]);
  });

  test("@syntax forbid must sit somewhere it can bite", () => {
    // A sort, a nullary term, an infix-less term: in each case there is no
    // operand for it to refuse, so it would read clean and quietly do
    // nothing. That silence is what the diagnostic is for.
    const connective =
      "provable sort wff;\nterm and (p q: wff): wff;\ninfixl and: $/\\$ prec 30;\n";

    expect(
      ids(parseSpec(`${connective}--| @syntax forbid chain\nsort other;`)),
    ).toEqual(["refusal_target"]);
    expect(
      ids(parseSpec(`${connective}--| @syntax forbid chain\nterm bot: wff;`)),
    ).toEqual(["refusal_target"]);
    expect(
      ids(
        parseSpec(
          `${connective}--| @syntax forbid chain\nterm nay (p q: wff): wff;`,
        ),
      ),
    ).toEqual(["refusal_target"]);

    // On a real infix connective it lands, and accumulates across lines.
    const { diagnostics, spec } = parseSpec(
      "provable sort wff;\n--| @syntax forbid chain\n--| @syntax forbid mix nest\nterm and (p q: wff): wff;\ninfixl and: $/\\$ prec 30;",
    );

    expect(diagnostics).toEqual([]);
    expect([...(spec.terms.get("and")?.refuses ?? [])].sort()).toEqual([
      "chain",
      "mix",
      "nest",
    ]);
  });

  test("engine limits are enforced on delimiters", () => {
    expect(ids(parseSpec("delimiter $ ( ) λ $;"))).toEqual([
      "multibyte_delimiter",
    ]);
  });

  test("a broken statement is skipped, not fatal", () => {
    const result = parseSpec(
      "term orphan (p: ): wff;\nprovable sort wff;\nsort tm;",
    );

    expect(result.diagnostics.length).toBeGreaterThan(0);
    expect([...result.spec.sorts.keys()].sort()).toEqual(["tm", "wff"]);
  });
});

describe("surface delimiters", () => {
  /**
   * Small but complete: an elided term whose name the letters would split
   * (`snil` against the `s n i l` variable pool), two letters, and operator
   * spellings of one, two, and three characters.
   */
  const BASE = `
delimiter $ ( ) $;
provable sort wff;
--| @vars s n i l
sort var;
sort tm;
sort seq;
term v2t (x: var): tm;
coercion v2t: var > tm;
term t2s (t: tm): seq;
coercion t2s: tm > seq;
--| @syntax elided
term snil: seq;
term F (s: seq): wff;
term G (s: seq): wff;
term not (p: wff): wff;
prefix not: $~$ prec 40;
term and (p q: wff): wff;
infixl and: $/\\$ prec 30;
infixl and: $∧$ prec 30;
`;

  /** Everything `BASE` declares, written out one entry at a time. */
  const FULL = "F G s n i l ( ) ~ /\\ ∧";

  const declaring = (entries: string) =>
    parseSpec(`--| @syntax delimiter $ ${entries} $\n${BASE}`);

  test("a spec that declares none is read under the theory's own set", () => {
    const { spec, diagnostics } = parseSpec(BASE);

    expect(diagnostics).toEqual([]);
    expect([...spec.surfaceDelimiters.left].sort()).toEqual(["(", ")"]);
    expect([...spec.surfaceDelimiters.right].sort()).toEqual(["(", ")"]);
  });

  test("a declaration unions with the theory's own delimiters", () => {
    const { spec, diagnostics } = declaring(FULL);

    expect(diagnostics).toEqual([]);

    // The theory's set is untouched — engine text still reads under it.
    expect([...spec.delimiters.left].sort()).toEqual(["(", ")"]);

    expect([...spec.surfaceDelimiters.left].sort()).toEqual(
      ["(", ")", "/\\", "F", "G", "i", "l", "n", "s", "~", "∧"].sort(),
    );
  });

  test("a surface delimiter may be a string, where the engine's cannot", () => {
    // `delimiter $ ∧ $;` is rejected as multibyte — the engine splits on
    // bytes. The surface set has no such limit.
    expect(ids(parseSpec("delimiter $ ∧ $;"))).toEqual([
      "multibyte_delimiter",
    ]);

    const { spec } = declaring(FULL);
    expect(spec.surfaceDelimiters.left.has("∧")).toBe(true);
    expect(spec.surfaceDelimiters.left.has("/\\")).toBe(true);
  });

  test("the two-list form splits left from right", () => {
    const { spec, diagnostics } = parseSpec(
      `--| @syntax delimiter $ F G s n i l ( ~ /\\ ∧ $ $ ) $\n${BASE}`,
    );

    expect(diagnostics).toEqual([]);
    expect(spec.surfaceDelimiters.left.has(")")).toBe(true); // from the statement
    expect(spec.surfaceDelimiters.right.has("~")).toBe(false);
    expect(spec.surfaceDelimiters.right.has(")")).toBe(true);
  });

  test("malformed declarations name their problem", () => {
    expect(ids(parseSpec(`--| @syntax delimiter F G\n${BASE}`))).toEqual([
      "syntax_bad_delimiter",
    ]);
    expect(ids(parseSpec(`--| @syntax delimiter $  $\n${BASE}`))).toEqual([
      "syntax_empty_delimiter",
    ]);
    expect(
      ids(parseSpec(`--| @syntax delimiter $ F $ $  $\n${BASE}`)),
    ).toEqual(["syntax_empty_delimiter"]);
  });

  test("a delimiter that names nothing is an error", () => {
    // Including a range shorthand written by an author who assumed one
    // exists: `A-Z` is a three-character delimiter, and nothing else.
    const result = declaring(`${FULL} FG A-Z`);

    expect(ids(result)).toEqual(["delimiter_unknown", "delimiter_unknown"]);
    expect(result.diagnostics.map((d) => d.params.token)).toEqual([
      "FG",
      "A-Z",
    ]);
  });

  test("a token left out of the declaration warns, and only warns", () => {
    const result = declaring("F G s n i l ( ) /\\ ∧");

    expect(result.diagnostics).toHaveLength(1);
    expect(result.diagnostics[0]).toMatchObject({
      id: "delimiter_token_not_delimited",
      params: { token: "~" },
      severity: "warning",
    });
  });

  test("a name the delimiters would split can never be read", () => {
    const result = parseSpec(
      `--| @syntax delimiter $ ${FULL} $\n${BASE}\nterm sn (s: seq): wff;\n`,
    );

    expect(ids(result)).toEqual(["delimiter_unreachable_name"]);
    expect(result.diagnostics[0]).toMatchObject({
      params: { chunks: "s n", name: "sn" },
      severity: "error",
    });
  });

  test("an elided term is exempt: nobody types it", () => {
    // `snil` splits into `s n i l` under the same declaration, and that is
    // fine — the parser supplies it and the printer drops it.
    expect(ids(declaring(FULL))).toEqual([]);
    expect(declaring(FULL).spec.terms.get("snil")?.elided).toBe(true);
  });

  test("nothing is checked until a spec opts in", () => {
    // No declaration, so no claim that input can be written tight — and no
    // complaint that `~` and `∧` are not delimiters, which they are not.
    expect(ids(parseSpec(`${BASE}\nterm sn (s: seq): wff;\n`))).toEqual([]);
  });
});
