# Changelog

## Unreleased

**One reading of juxtaposition.** A juxtaposed argument (`Rxy`) is now
read as one expression of the combiner's sort at the combiner's own
precedence, as MM0 reads a prefix notation's operand, through the same
invisible operator as free-standing adjacency, instead of by a loop over
single-token operands. An operand is anything that binds tighter:
besides variables and constants, a name applied to bracketed arguments
(`Ff(a)`, the Logic Book's functors) and a postfix application (`Fx'`).
Precedence alone ends an argument, so an operator that binds tighter
than the combiner is read into it (`Rab+c` is `R(a, b+c)`, `Fa,b` is
`F(a,b)`) and a looser one ends it (`Fx ∧ Gy`); and the argument stands
only where its context admits that precedence, needing brackets
elsewhere (`needs_parentheses`). **An argument comma must therefore sit
above the connectives, `=` and the quantifiers**: a spec with its comma
below them, as the forallx specs had at 10, no longer reads `∀xRxy`, and
the reader warns of it (**`juxtaposed_below_prefix`**). The bundled
Magnus spec's comma is now at 70. Display leaves a juxtaposed
application's argument open at the combiner's precedence and brackets it
where a following operator would be read in (`h(a) + b`, not `ha+b`).

An unbracketed application in an argument is refused (`Ffa`) unless the
combiner carries the new flag **`@syntax juxtaposed bare-application`**
(`TermInfo` gains `juxtaposedBareApplication`); the reader refuses the
flag where an argument sort is elided (`juxtaposed_bare_elided`) or is
itself juxtaposed (**`juxtaposed_bare_variadic`**). Display glues the
same operands back (`Ff(a)`, `Rx'y`) and prints bare application under
the flag.

**Juxtaposition across sorts.** A juxtaposed term need no longer be
`S × S → S`: its two arguments and its result may be three sorts
(`kv` for scalar times vector, `Rxyz` over a `cons (t: tm) (s: seq)`
list). The left operand's sort chooses the combiner: the reader refuses
two juxtaposed terms that take the same left operand, counting coercions
(**`juxtaposed_overlap`**), so each is an invisible operator of its own
and precedence treats it as it would a written one. With a product on
terms and an argument comma on sequences of them, `Fab` had two readings,
and the printer could write one that read back as the other.
`juxtaposed_target` now asks only for a two-place term, and
`juxtaposed_duplicate` (one combiner per result sort) names the other
term. An argument's operands fold along the notation's associativity,
`infixr` included, in reading and in display.

**`@syntax metavariables`.** `--| @syntax metavariables $ 𝒜 ℬ 𝒞 $`,
on a sort, says what letters a rule's binders of that sort print as where
a consumer shows the rule itself (MM0 binder names are ASCII: `ph`, `ga`).
A second math string, as in `delimiter`, splits them by binder kind:
`$ 𝑥 𝑦 $ $ 𝑡 𝑢 $` gives the bound `{x: s}` binders, then the regular
`(t: s)` ones. They are on the new **`SortInfo.metavariables`** (`bound`,
`regular`; type **`Metavariables`**), in order, empty without the
annotation; which binder takes which letter is the consumer's. The reader
refuses the annotation off a sort (`metavariables_target`), twice on one
(`metavariables_duplicate`), and a letter listed twice, in either list
(`metavariable_repeated`), and warns of a letter the language also reads
(`metavariable_is_token`). A metavariable may be listed in `@syntax
delimiter` (it no longer counts as `delimiter_unknown`), so a rule printed
with it sets the letter tight.

**`import "file";` reads.** The statement is not MM0, but Aufbau and
mm0-rs join files by it, and the reader refused it as an unknown
statement. It is now an **`ImportStatement`** (`path`, `pathSpan`, and
`importSpan`, what a join replaces), listed on **`Spec.imports`**. The
library follows none of them: a consumer joins the texts, or hands the
engine all of them. A consumer that relied on `unknown_statement` to refuse
an import must now refuse it itself. A quote anywhere else is still an
unexpected character. `tests/import.test.ts` has the engine compile a
theory joined at these spans and from its separate files to the same bytes.

## 0.0.7 — 2026-12-05

**`grouping_token_conflict` refuses `(` and `)` anywhere in a
notation.** It checked only the token a notation starts with, and
reported it at an empty span, so `notation f (p: wff): wff = ($f($:max)
p ($)$:0);` read clean here although the engine refuses it: MM0 reserves
`(` and `)` for grouping and forbids them in any notation. Now every
constant is checked against those two, a `@syntax brackets` pair is still
refused only as a notation's first token (later it is unambiguous, and
the engine has no such rule), and the diagnostic points at the notation.

**`@syntax postfix`.** `--| @syntax postfix $'$ prec 1000`, on the term it
writes, declares a notation written after its one argument — Open Logic's successor, `x'`,
`0'''`, `(x + y)'` — which MM0 cannot: a notation's first literal must be
a constant. Surface only: it is a `simple` notation of the new fixity
**`"postfix"`** in `Spec.notations` (declaration order), read by the
precedence loop at its precedence, iterated, and written by display, but
engine-mode input refuses it and engine text spells the term by its MM0
notation or its name. **`SurfaceLanguage.canonical` is now display's
spelling**, a term's postfix notation where it has one, and the new
**`engineCanonical`** is the engine's; **`Fixity` gains `"postfix"`**, so
a consumer that read `fixity !== "prefix"` as infix must now say infix
(`isInfixNotation`, exported beside `isPostfixNotation`). New diagnostics `syntax_bad_postfix`,
`postfix_target` and `postfix_arity`. The annotation reference's
attachment table now lists `forbid`, which was always refused anywhere but
a two-place infix term. `tests/postfix.test.ts` covers reading, precedence against
prefix and infix, printing, and the compiler reading the engine text; the
round-trip test gains the Open Logic arithmetic fixture and a spec that
sets postfixes beside infixes of their own precedence.

**Glued constants.** A juxtaposed argument may now be a constant declared
by a nullary `prefix` notation (`prefix zero: $0$ prec max`), as it could
be one declared by a general notation, so `R00` reads back as it prints;
and display glues only a variable or a constant onto a name, never an
applied notation, which the glue reader would stop short of (`Rx'y` read
`R(x)` and then a stray `'`).

**Holes and named unknowns.** The reader takes the engine's `@hole` and
`@unknown` sort annotations (Aufbau 0.0.20) onto **`SortInfo.hole` and
`SortInfo.unknownPrefix`**, with the engine's checks: one token each, once
per sort, owned by one sort, a prefix the theory's delimiters keep whole
(the surface set only warns), a hole
token that means nothing else, and no other token starting with a prefix.
`parse(text, { holes: true })` reads a hole token or a named unknown
(`?a`, by the longest prefix it is longer than) as a leaf of its sort,
**a new `Term` kind, `HoleTerm`** (`kind: "hole"`, `name`, `named`,
`sort`), which a walk over terms must now handle; without the option one
is refused as `hole_not_allowed`. A hole prints as its name, normalizes
to itself, and keys apart from a variable; `freeVariables`, `variables`,
`substitute` and the lints pass it by. `tests/holes.test.ts` has the
engine solve a proof's named unknowns from its lines as written and as
this library reprints them, and get the same values.

**Aufbau 0.0.20.** The development compiler is 0.0.20, and the corpus is
copied again from its tree, with the four new named theories and each
`import` spliced in. The compile check drops `input` and `output`
statements, which the engine now refuses as mm0-c does (the reader still
reads them, as mm0.md has them), and reprints each math string with the
notations declared above it, since a file may give a term its token after
statements that write the term by name. `martin_lof`'s one known
disagreement with the engine is gone: 0.0.20 compares through definitions
without a search, as this library does.

**Binding follows MM0's dependencies.** A `{x}` binder binds only when the
return sort does not depend on x, and binds in exactly the arguments whose
types depend on x, as mm0.md's free-variable rule reads a term. Before,
every bound binder was read as binding, over every argument after it, so
`term v {x: var}: tm x` hid a free x and `term sb {x: var} (t: tm) (p: wff
x): wff` bound the x of `t`. `TermInfo` gains `returnDependencies` and
`bindings` (`{ binder, scope }` argument indices), and **`AppTerm` gains a
required `bindings` field**, copied from its constructor (empty for a
coercion), so a walk scopes a binding without the spec; a term built by
hand must now supply it. A variable in a binder slot that binds nothing is
a free occurrence (`binder: false`), and its sort no longer counts toward
`bindableSorts`. `bindsAt(bindings, at)` says whether argument `at` binds,
`scopeOf(term, at, bound)` is the names in scope at one argument, and
`bindingSites(term)` links each non-binding variable occurrence to the
path of the binding occurrence that binds it, the innermost, or `null`
when it is free. Every shipped theory reads as
before: their binders all return an undependent sort and bind in every
argument after them.

**Two binder lints.** `lint distinct-binders` refuses a quantifier on a
variable a quantifier around it already binds (`∀x∃xFx`), at the inner
one; `lint non-vacuous-binders` refuses a quantifier that binds nothing
(`∀xFa`), at its variable. forall x: UBC wants the first, Magnus's forallx
both; Calgary and the Open Logic Project allow both formulas.

**Building terms.** `SurfaceLanguage` builds the trees a caller would
otherwise spell out field by field. `app(name, args)` applies a
constructor to its arguments as written: the node at the return sort, each
argument in the coercions to its binder's sort, a variable filling a bound
binder marked as binding, and a `TermBuildError` for a name, an argument
count, or a sort the parser could not have read. `variable(name, sort?)`
takes its sort from the name's `@vars` pool when none is given, and
`sortOfName(name)` is that lookup. `freshName(sort, avoid)` is a pool token
of the sort none of `avoid` names, or of a pool that coerces into the sort,
inside the coercions; `unfoldDefinitions` renames a dot-dummy with it.
`coerceTerm(term, sort)` and `uncoerced(term)` put a term's coercions on
and take them off; the parser and the printer use them too. Three tree
operations are exported: `substitute(term, values)`, by name, keeping an
occurrence's binding flag when a variable replaces it, `freeVariables(term)`,
and `variables(term)`, every variable name with its sort.
`tests/build.test.ts` rebuilds every generated term from its constructors
and variables and gets it back.

**Display text, attributed.** `printPieces(lang, term)` is `printTerm`'s
display text as pieces, each with the path of the node it came from and
whether it is a notation's token, a bracket, a name or a space. Their texts
join to exactly the display text; a notation's tokens and a connective's
own pair are its node's, an application's argument brackets the
application's, and text an `@syntax elab` rule rewrites keeps the node of
the text it came from. `tests/pieces.test.ts` checks it over generated
terms: the join, every path a node of the term, and each node's pieces one
unbroken run where no rule rewrites the text.

**Elab offsets count UTF-16 units.** The offset map an elab pass keeps
was built over code points while the scanner counts UTF-16 units, so in a
language with elab rules every offset after an astral character (`𝕋`) was
one short per character: a diagnostic after `1.1 𝕋 A` pointed at the space
before its token.

**Normal forms and identity, as the engine has them.** `normalTerm(lang,
term, { variables? })` is a term's normal form under the theory's
`@rewrite` rules and `@acui` laws, with defs left folded: children first,
bags flattened, a member folded into a def member of its bag that covers
it, sorted where they commute, merged where they are idempotent and rid
of the unit where a rule of unit-law shape allows, then rewrites in
declaration order with their binders' sorts, boundness and
dependencies checked. `sameTerm(lang, derived, stated, { variables? })`
says whether the engine accepts a line stating `stated` where its rule
derives `derived`, by the engine's own ladder (`convertTo`): through defs,
a def with dot-dummies opened against the variables the other side
writes; then the defs `stated` keeps folded, folded in; then the two
normal forms and a common target between them; then one normal form
through defs to the other side. Only steps the engine can state count,
and a congruence step that breaks its rule's dependencies refuses the
line, as the engine's check of the finished proof does. `termKey` is a
key that implies it: the normal form where the engine can prove its way
there, the term as written otherwise, and a variable never keyed like a
constant of its name. `statementVariables(statement)` gives the
dependency check a statement's binders, and a rewrite cycle or a
thousandth step throws `RewriteLimitError`, as the engine refuses it; the
thousand steps are counted per rung, across both sides of the line.
`normalTerm` also throws `Unstatable` (exported) where folding a member
into a def leaves one of the def's dot-dummies without a witness, as the
engine gives up there too; `termKey` then keys the term as written.
`tests/normal-engine.test.ts` checks `sameTerm` against the Aufbau
compiler on random terms of Carnap's theories (copied under
`tests/fixtures/carnap/`) and the corpus.

**The form the engine compares, and `@abstract`.** `engineForm(lang, term,
{ variables? })` is a term's normal form where the engine can prove its
way there and the term as written otherwise: the term `termKey` keys,
where `normalTerm` goes as far as the rules go. `abstractContext(lang,
{ left, right?, leftPlug, rightPlug, hole }, { variables? })` is the engine's `@abstract`
walk with bare-name plugs (`applyAbstractBinding` in
`derived_bindings.zig`): the sort where the hole and plugs meet, as
`meetSort` picks it, each site the plug under its coercions there, a
parallel walk that must agree elsewhere, and one retry with defs opened
and normalized. Without `right`, every site of the left plug is the hole.
`tests/abstract-engine.test.ts` checks it against the compiler through a
probe rule whose conclusion shows the context, on Leibniz's one sort and on
names and a variable meeting at terms.

**Engine text reads MM0's application, not the surface's.** In engine
mode `@syntax elided` and `@syntax juxtaposed` no longer apply, since the
engine never sees them: `U sq` is `U` applied to `sq`, as a theory's own
`U_congr` writes it, and bare `U` is incomplete. Surface text is
unchanged, and so is engine output, which writes the elided term out.

**`boundVariableBinders(terms, declared?)`** leaves out the names a
statement already binds; the engine (0.0.18) refuses a name bound twice.
The compiler the tests use is now the `eb0b7920` canary of 0.0.18.

**The engine's `@acui` and `@relation` are data.** `TermInfo.acui`
carries a term's ACUI laws and unit, and `Spec.relations` each sort's
relation bundle, read from the engine's own annotations, which stay
foreign. The reader checks what the engine checks on reading the line: a
binary combiner over its own sort (`acui_combiner`), a unit constant of
that sort declared earlier (`acui_unit`), and no second relation for a
sort (`relation_duplicate`, an error, as the engine refuses the file).

**A statement's formulas read in its own scope.**
`statementScope(statement)` is an axiom's, theorem's or def's binders,
name to sort, and `parseStatement(language, statement, { sort? })` reads
every hypothesis (binders first, then the `>`-chain, the engine's citation
order) and the conclusion in engine mode in that scope, each at the first
provable sort that takes it unless a sort is named.
`binderShadows(language, scope)` is the lint for a binder that pushes a
notation, a term or a variable of another sort aside.

**Spellings both ways, and lists.** `spellingsOf(language, term)` is the
tokens a term is written with, canonical first; `spellingMeanings(language,
spelling)` is the terms and `@vars` sorts a spelling can stand for, through
notations and elab rules; `notationToken` is the token a notation is known
by. `splitTopLevel(language, text, separator)` splits text at a separator
outside the grouping pairs the language declares, `@syntax brackets`
included.

## 0.0.6 — 2026-10-18

**Elab rules a text cannot use cost nothing.** A rule with a literal the
text does not contain cannot match, so both directions now skip its pass.
Output is unchanged; a forallx UBC formula, with two hundred subscript
rules, reads and prints in about a tenth of a millisecond, down from 3–20.

**An elab literal may be a delimiter.** `delimiter_unknown` no longer
refuses an entry that only an elab rule reads — a pattern literal, or the
template literal of a rule delaboration runs — so `$ ?t:tm ' $` can fire
on an unspaced `x'` once `'` delimits.

**Defs unfold.** `unfoldDefinitions(language, term)` replaces every `def`
application with its definiens, the def's binders filled by the arguments,
so a consumer comparing terms by shape sees what the engine sees: `a ≠ b`
and `¬ a = b` are one formula. A dot-dummy an argument also names is
renamed from its sort's `@vars` pool rather than capturing it, and a term
with no def in it comes back as the same object. `TermInfo.definition`
carries the definiens it reads.

**Display resets where the sort changes.** Under `drop-outer-parens` a
formula is now outermost wherever the constructor above it returns
another sort, not only at the top of the printed term, so a signed row
prints as the book writes it: `𝕋 A ∧ B`, not `𝕋(A ∧ B)`, and a sequent
`A ∧ B; C ⊢ D`. An operator of the formula's own sort keeps the pair
(`𝔽 ¬(A ∧ B)`), and the precedence check still brackets whatever would
not read back bare. A notation that changes sort is spaced as a
connective is — `𝕋 A`, `1.1 𝔽 □A`, `Γ ⊢ A`, and `a = b`, which was
`a=b`. And a notation token declared a delimiter on one side only hugs
that side and stands off the other: a right-only comma prints `R(a, b)`.

**A rule's `@fallback` is data.** `RuleInfo.fallback` names the rule the
engine retries a failed application with, read from the engine's own
`@fallback` annotation, which stays foreign — `@vars` was the one such
annotation the reader listened in on, and this is the second. The reader
checks what the engine would: one per rule (`fallback_duplicate`), naming
an earlier axiom or theorem (`fallback_unknown`), so a chain always ends.
A consumer showing ∧E as both its axioms no longer has to match
annotation text.

**Printing then parsing is the identity, for every term.** Display text
used to set its pieces tight whatever the delimiters said, so under a spec
without letter delimiters `∀x Cube(x)` printed as `∀xCube(x)` — one chunk
`xCube` to its own reader. Every seam now goes through `adjoin` (exported
from the delimiter module): tight where the reader's delimiters cut
anyway, a space where they would not. Engine text uses the same rule with
the theory's delimiters, which subsumes the old grouping-spacing special
case. Delaboration joins its output the same way.

Display parentheses are now exactly what the parser needs, read from its
own precedence table (`generalParts` shares the general-notation slots
with the printer): a piece stands bare when its head binds as tight as
the slot reads and nothing open on its right edge would take in the next
operator. Before, only connectives were ever parenthesized, so
`(1 + 0) * 0` printed as `1 + 0 * 0` in any theory with term-level
arithmetic. Also fixed on the way: a bound variable in display
application prints bare (`sb x(t)(p)`, which is what the reader takes),
a right-nested juxtaposed argument keeps its brackets rather than
flattening into the left-nested `Rxyz`, and `drop-outer-parens` drops the
connective's own pair rather than slicing any text that happened to
start with `(`.

The one term display text cannot spell is an `@syntax elided` term
anywhere but where the reader supplies it — `F(snil,b)` — and there
`printTerm` now throws `UnprintableTermError` rather than write `snil`,
which Calgary cannot read back and Magnus would glue into three more
arguments. Engine text spells it by name, as before.

`tests/round-trip.test.ts` holds the law over random well-sorted terms on
every spec and every corpus file, in both modes.

**The math-string parser reads all of MM0's application syntax.** A
constructor applied by name — `S x`, `pair a b`, `succ (succ x)` — reads
as `expression(1024) → FUNC expression(max){n}`, exactly as the engine
reads it; before, an argument had to be bracketed (`S(x)`), and a
two-place term with no notation could only be written `pair(a)(b)`. Every
term is now a lexicon name — one with a notation, one with bound binders
(`sb x t p`, `all x p`) — with the bound slots filled positionally by a
variable. The declared surface shapes keep precedence: an `@syntax
elided` sort still reads a bare letter as the elision, `@syntax
juxtaposed` still glues. `delimiter_unreachable_name` now fires only for
a term whose name is its only spelling.

**The statement reader takes the rest of the grammar**: `input`/`output`
statements (carried as `InOutStatement`, uninterpreted), the arrow sugar
on a `def` (`DefStatement.returnChain` replaces `returnType`), a def's
dot-dummies excluded from its arity (they are variables of the
definiens, never arguments — `def le {.k: nat} (a b: nat)` takes an
`infixl`), and sorts and terms as separate namespaces (`sort nat` beside
`def nat`, as in peano.mm0).

**Dead tokens.** A notation token the delimiters cut through (`/\` in a
file whose `[x/t]` makes `/` a delimiter) is reported as a
`delimiter_splits_token` warning — mm0.md forbids it, the engine cannot
read it either — and the printer no longer chooses it as the canonical
spelling. Engine-mode printing also spaces its grouping (`F ( a )`) for a
theory that declares no delimiters at all, since there `(a)` is one
token, and writes a bound binder's variable bare.

**An MM0 corpus** under `tests/fixtures/mm0/` — the upstream examples
(peano, set, hol, mm0.mm0, x86) and the Aufbau repository's theories —
now gates all of this: every math string parses, round-trips through
engine printing, and compiles with the Aufbau compiler to byte-identical
MMB with the original text.

**`@syntax role` may sit on a rule** (`RuleInfo.roles`, symmetric with
sorts and terms). A calculus can now say which of its axioms is the
assumption rule — `role assumption` beside `alias AS` — so a proof editor
reads that off the spec instead of taking it per exercise or guessing
from a spelling. Uninterpreted here, as every role is. `role_target` now
reads "a sort, a term, or a rule".

**A rule can carry the names a proof cites it by.** A new per-rule
`@syntax alias <name>…` annotation, attached to an `axiom` or a
`theorem`. MM0 identifiers are ASCII, so a textbook's `∧I` was never
going to be the axiom's own name; the alias is the surface name for the
rule, as a notation is the surface spelling of a term, and it is a
whitespace-free token by construction — the shape a citation has wherever
a proof line is read. `Spec` gains `rules` (every axiom and theorem, keyed
by name, with a `RuleInfo` carrying its `aliases`) and `ruleAliases`, the
inverted map that is the whole consumer contract:
`spec.ruleAliases.get(cited) ?? cited` is what to hand the engine. The
library resolves nothing itself. The reader refuses an alias that is any
rule's name (`alias_is_rule_name`), one another rule already claimed
(`alias_duplicate`), and — new — a second declaration of one rule name
(`duplicate_declaration`), which the engine refuses too.

## 0.0.5

**Free-standing adjacency.** `@syntax juxtaposed` is now read in its full
generality: adjacency of two expressions of the combiner's sort denotes
the combiner *anywhere*, not only in argument position of a declared name.
With a juxtaposed product `mul` spelled `infixl … prec 70`, `ab` is `a*b`,
`abc` folds left, and `a(bc)` nests right — the arc is the combiner's
canonical infix notation written as nothing, at the same precedence and
associativity, which is why that notation is now required to be infix
(previously any notation satisfied the validator). The arc never reaches
across a written operator, and it is only an offer: a right-hand side
that fails to parse or to coerce simply ends the expression, without
disturbing the diagnostics. Consequence for spec authors: the combiner's
precedence must sit above the predicates over its sort (`*` at 70 over
`=` at 60), just as any written term-level infix must.

Display mode prints the combiner invisibly when the glued form would
reparse to the same tree, parenthesizes an operand whose own notation
rebinds below its slot — nesting against the associativity (`a*(bc)`),
or a loose prefix whose body would swallow what follows (`(λxx)·y`) —
and falls back to the visible token otherwise; engine mode writes the
operator out in full, as before.

**`@syntax juxtaposed compound`.** An opt-in flag admitting parenthesized
groups as glue operands in argument position — `F(x)(y)`, `(lambda x)a` —
folding through the combiner like any other leaf. Opt-in rather than
inferred, because under a variadic sequence with an elided unit (Magnus's
`seq`) a group is already parenthesized application, and a second reading
of the same text is exactly the ambiguity this parser exists to refuse.
`TermInfo` gains a `juxtaposedCompound` field.

**A connective says which unbracketed operands it refuses.** A new per-term
`@syntax forbid <relation>…` annotation, replacing `@syntax assoc-none
<prec>`, which is gone. An operand that is itself an
infix connective and carries no brackets of its own stands in exactly one
of three relations to the operator above it, and each is refused
separately:

| relation | forbids an unbracketed operand that is… | example |
| --- | --- | --- |
| `chain` | the same term, repeated | `A ∧ B ∧ C` |
| `mix` | a different term on the same rung | `A ∧ B ∨ C` |
| `nest` | a term on a tighter rung | `A → B ∧ C` |

The list is closed. Precedence climbing parses an operand of an operator
at `p` with `min ≥ p` and admits only operators at `prec ≥ min`, so an
unbracketed operand's own operator is never *looser* than its parent's,
and a same-rung operand can only fall on the associative side. There is no
fourth case to name.

The old form could say only "this whole rung refuses to chain", which is
at once too coarse and too weak. Too coarse: it cannot forbid `A ∧ B ∨ C`
while allowing `A ∧ B ∧ C`, because a rung has one setting for every
operator on it. Too weak: it cannot state forallx Calgary at all.
`calgary2019OpTable` puts all four connectives on one level with the
conditionals non-associative, so it refuses `P ∧ Q → R` and `P → Q ∧ R`
as well as `P → Q → R`; under the old form the first two parsed happily,
∧ and → being on different rungs.

Saying it by renumbering rungs was not open to us: precedence and
`infixl`/`infixr` are shared with the engine, which refuses two
associativities on one rung (`precedence_mixed_associativity` here,
`PrecedenceAssocMismatch` there), and moving a connective to another rung
would silently re-read the theory's own math strings. So the refusal sits
on the term and is decided on the parse tree — nothing that parsed before
parses differently now, and the accepted set only ever shrinks.

`Spec.assocNone` gives way to `TermInfo.refuses`, a set of the new
`OperandRelation` type. `chain_refused` keeps its name and its
`{operator}` parameter; `mix_refused` and `nest_refused` are new and carry
`{inner, outer}`. The annotation may only sit on a two-place term with an
infix notation — anywhere else it would do nothing — which is validated.

`specs/forallx-calgary-2019.mm0` gives `imp` and `iff` `forbid chain mix
nest` and leaves `and`/`or` untouched, so `P ∧ Q ∨ R` still reads as `(P ∧ Q) ∨ R`
while `P ∧ Q → R` now wants its brackets, as the textbook does.

## 0.0.4 — 2026-08-26

**A parse can be given the enclosing theorem's binder scope.**
`parse(text, { scope })` takes a `Map` of name to sort. A name in scope
reads as a variable of that sort and *stops* reading as whatever the
lexicon declares it to be — which is what the engine's own math parser
does, a theorem's binders shadowing the file's declarations for the length
of that theorem. Nothing is shadowed by default, so no existing call
behaves differently.

Without it, text belonging to a schematic theorem cannot be read at all,
and fails in the worse of the two possible ways. `theorem mp (a b: wff)`
stated as `P → Q` does not refuse against a spec that spells `P` as a
predicate letter — it parses, to `(P snil) → (Q snil)`, and every
downstream artifact is silently about the wrong thing. The *sort* is not
what makes a collision dangerous: `{f: tm}` reads as the function letter
applied to the empty sequence on exactly the same terms.

Scope reaches **elab literals** too. A rule like `$ A ?x:var $ => $ ∀ ?x $`
is how a spec spells a quantifier with a letter that is also a predicate
letter, and its literal matches the raw chunk — so without this a bound `A`
was eaten before it was ever classified, and no scope could reach it. Elab
is a surface convenience the engine never sees, so a binder displaces it on
the same grounds it displaces the lexicon. The consequence is worth stating:
inside a theorem binding `A`, the `A x` spelling of `∀ x` is gone, and `Ax
Fx` refuses rather than silently quantifying.

Two things scope deliberately does not do. It does not shadow **notation** —
a declared token keeps its meaning, because that is what MM0 does with a
math constant however the enclosing theorem binds its variables. (A spec may
therefore still have a letter that is at once a token and a binder name, and
backtracking settles which reading an occurrence wants; a spec that spells
its quantifiers through elab instead, as a merged theory-and-language file
must, does not.) And it does not reach `delaborate`, the display-printing
direction — engine mode does not delaborate, which is the whole output path
a schematic theorem's text takes.

A scoped name is also *bound* for `closed-sentences`: a line of a proof of
`theorem unimp {x: var} …` may mention `x`, because the theorem binds it.

`tests/engine-align.test.ts` now runs two schematic cases through the real
Aufbau compiler, so the claim that our scoped emission is what the engine
reads inside those binders is checked against the engine rather than
asserted.

## 0.0.3 — 2026-08-25

**The sort input is read at is a `parse` argument.**
`parse(text, { sort })` names it; the text must parse to that sort or
coerce into it. The default is unchanged — `provableSort`, the first sort
the file marks `provable` — so no existing call behaves differently. What
this is for is a file that declares several provable sorts, which is what
a merged theory-and-language artifact does when its judgements are
`Γ ⊢ φ`: the caller knows whether it wants a formula or a sequent, and
declaration order is not an answer. `term_not_sentence` now carries the
sort it wanted as well as the sort it got.

**`@syntax role` may sit on a sort** (`SortInfo.roles`, symmetric with
`TermInfo`), and is still **interpreted nowhere**. It is the recommended
place for an application to record which sort *it* means to read at, so
that stays in the spec — which is data — instead of hard-coded per
language id in the caller. The library reading such a role itself was
considered and rejected: a general-purpose parser should not privilege
one sort name.

**`isConnective` no longer keys on a distinguished sort.** A connective is
now an infix constructor *closed over* a `provable` sort — two arguments
of that sort and a result of the same one. `∧` qualifies; `=` over terms
does not (its arguments are of another sort); a turnstile from two
formulas to a judgement does not (it does not return what it takes); the
argument comma does not (`seq` is not provable). A judgement-level
conjunction now gets the same spacing and bracketing as a formula-level
one, which it should. The `parenthesize-binary-only` lint goes through the
same predicate rather than its own copy of it.

**An elab pattern literal is any chunk, declared or not.** It used to have
to be a declared notation token, which it enforced by not matching: a rule
whose literal was a lexicon name read clean and quietly did nothing. The
guard was also only half-applied (template literals were never checked)
and it was not what held chunk anchoring — the delimiters do that. So it
is gone. This is what lets a merged theory-and-language file spell a
quantifier `A` while `A` is also a predicate letter: MM0 gives a math
token one meaning, so the notation has to go, and elab puts the spelling
back.

Two read-time diagnostics take its place, both aimed at rules that would
otherwise be silently dead: `elab_literal_split` for a literal the surface
delimiters cut in two (write it as separate elements), and
`elab_literal_looks_like_capture` for a literal containing `?`, which is a
mis-spaced capture — patterns split on whitespace, so `$ (?x:var) $` is
one literal. Template literals are checked as well for any rule that is
not `input-only`, since delaboration matches them.

`docs/syntax-annotations.md` now also states the three commitments the
layer makes — leftmost, greedy, one sweep per rule — and the shape of rule
to prefer, since a rule can eat a span that had another reading.

## 0.0.2 — 2026-08-24

**Breaking: student input is segmented by declared delimiters, not by the
vocabulary.** 0.0.1 cut input up with character-level maximal munch over
the declared tokens and lexicon names, which made segmentation depend on
what the spec happened to contain — so declaring a term could silently
re-read a string that already parsed. Appending `term ab: tm;` to the
Magnus spec turned `Fab` from `F` of `a` and `b` into `F` of `ab`, and the
printer spelled the new tree back as `Fab`, so no round trip could see it.
Segmentation is now MM0's own tokenizer rule over a delimiter set the spec
declares, fixed before anything is looked up.

**What a 0.0.1 spec must add.** Tight textbook notation is now an explicit
opt-in: a spec that declares no `@syntax delimiter` is read under the
theory's own `delimiter` statement alone, where input is whitespace- and
bracket-separated, so `~~P` and `AxF(x)` stop parsing. Declare the letters
and the operator spellings the language glues — the three specs in
`specs/` show the shape, and `docs/authoring-a-spec.md` covers the choice
this forces (a spec with letter delimiters has one-character letters; a
spec without them has multi-character names and spaced adjacency; no spec
has both).

- `@syntax delimiter` (`docs/syntax-annotations.md`) declares the surface
  set, in both of MM0's forms, unioned with the file's own `delimiter`
  statement, and generalized so that an entry may be any string — `∧`,
  `<->` — where the engine's `[256]bool` table holds only single bytes.
- Three authoring-time checks: `delimiter_unknown` and
  `delimiter_unreachable_name` are errors, `delimiter_token_not_delimited`
  is advice. `Diagnostic` therefore gained a `severity`, and a caller that
  treated every diagnostic as fatal should now filter on it.
- A chunk nothing can be classified as is reported whole — the new
  `unrecognized_chunk` diagnostic — rather than by its first character.
- The property the rewrite exists to buy is under test
  (`tests/monotonicity.test.ts`): vocabulary growth either leaves every
  existing reading identical or is refused at the declaration, never both
  parses and means something else. One consequence worth knowing: a spec
  that declares all 52 letters and spends all 52 as lexicon names — as all
  three examples do — is closed to any further name containing a letter.

Also: a Nix development shell (`nix develop`, or `direnv allow`), carrying
the toolchain CI runs with.

## 0.0.1 — 2026-08-24

Initial development. The layer stack is complete and tested end to end:

- MM0 statement reader (`parseSpec`) with `@syntax` annotations and spec
  validation.
- Character-level scanner: no-whitespace textbook input, declared-name
  and `@vars` lexicon tokens, alternative readings.
- Surface parser: a port of MM0's dynamic math parser with declared
  extensions only (grouping pairs, assoc-none levels, a closed lint set,
  per-term `elided` and `juxtaposed`), coercion insertion, and
  backtracking disambiguation.
- Printer: display mode (canonical-last spellings, full-paren-drop-outer,
  derived spacing, elision, juxtaposed atoms) and engine mode, with
  round-trip laws under test.
- Bidirectional token-elaboration layer (`@syntax elab`) with source-span
  origin mapping.
- Engine helpers: `stripSyntaxAnnotations`, `boundVariableBinders`;
  alignment with the real Aufbau compiler is proven in
  `tests/engine-align.test.ts`.
- Example specs: `forallx-calgary-2019`, `forallx-magnus`, `carnap-prop`.
- Packaging and CI: the published package is code only — `dist/` — with the
  specs in this repository demoted to examples and fixtures, since a spec
  encodes a textbook's conventions and belongs to the application teaching
  from it. A `tsc` build to `dist/` (JavaScript plus declarations),
  a Node smoke test of the built artifact, and the two GitHub Actions
  workflows Aufbau uses — tests on every push and pull request, canary
  publishes from `main`, stable publishes from a `v1.2.3` tag, both with npm
  provenance. See `docs/releasing.md`.

Replaced before this first release: the original `@syntax family`
letter-schema mechanism (letter ranges, subscript lexing, template
elaboration, combiner discovery by shape). The lexicon is now ordinary
MM0 — declared terms plus the engine's `@vars` pools — with two per-term
annotations, `elided` and `juxtaposed`, carrying what the declarations
cannot say. Deliberate casualties: subscripted atoms (`x_1`, `P0`; the
vocabulary is finite) and one-letter-two-kinds (bare `P` is now the
seq-taking declaration applied to the elided empty sequence, so trees read
`P(snil)`).

Also renamed before this first release: `@syntax rewrite` is now `@syntax
elab`. The engine's `@rewrite` marks directed rules over *terms* for
proof-search normalization, and theories carrying both annotations read
badly; this layer only ever rewrites tokens, elaborating surface spelling
on the way in and delaborating on the way out.
