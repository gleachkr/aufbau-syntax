# The `@syntax` annotation reference

`@syntax` annotations ride MM0's `--|` doc-comment channel — the same one
Aufbau uses for `@acui`, `@congr`, `@rewrite`, `@vars` and the rest. One annotation per
line, attached to the statement that follows it. Anything that is not
`@syntax` is *foreign*: preserved as data, never interpreted here — with
six deliberate exceptions, `@vars`, `@fallback`, `@acui`, `@relation`,
`@hole` and `@unknown`, which are read *and* preserved (see below). Before a spec is handed to the Aufbau engine (which rejects
annotations it does not know), strip the `@syntax` lines with
`stripSyntaxAnnotations`; everything else in the file is already the
engine's language.

Attachment rules:

| Annotation | Attaches to |
|---|---|
| `juxtaposed` | a two-place term with an infix notation |
| `elided` | a nullary term |
| `role` | a `sort`, a `term`, a `def`, an `axiom`, or a `theorem` |
| `alias` | an `axiom` or a `theorem` |
| `forbid` | a two-place term with an infix notation |
| `postfix` | a one-place term |
| `metavariables` | a `sort` |
| everything else | any statement — the effect is spec-wide |

An annotation about one declaration sits on it and never names it; a
misplaced one is refused (`juxtaposed_target`, `refusal_target`,
`postfix_target`, `metavariables_target`).

## The lexicon needs no `@syntax` at all

The letters of a textbook language are ordinary MM0 declarations, and the
variables are the engine's own `@vars` pools:

```text
--| @vars s t u v w x y z
sort var;

term F (s: seq): wff;
term f (s: seq): tm;
```

- **Variables and constants** are `@vars` tokens: a token in a sort's pool
  is a leaf identifier of that sort. Whether a quantifier can bind it
  falls out of the quantifiers' binder sorts (`all {x: var}` binds `var`,
  not `name`), so Calgary-style names are just `@vars` on `name` — the
  same treatment the proof theories already give them. `@vars` is an
  engine annotation; it is never stripped, and a token in a pool may not
  also be a declared term (validated).
- **Predicates, function symbols, and sentence letters** are declared
  terms. Every term is applicable by name — MM0's own rule, `FUNC
  expression(max){n}`, so `S x`, `pair a b` and `succ (succ x)` read as
  the engine reads them, and a term *with* a notation is spelled by it
  and still applicable by name (`sb x t p` beside `[t/x] p`). On top of
  that, a name applied to a bracketed argument list — `F(a,b)`, `S(x)` —
  is an atom, so a textbook's application syntax can sit anywhere an atom
  can. The argument-sequence trick (one `seq` argument, built by an infix
  comma) makes one letter variadic; `elided` (below) makes its nullary
  use — the sentence letter, the constant — the same declaration, and
  takes precedence over bare application for that sort: `P a` is a
  sentence letter followed by a stray `a`, not `P(a)`.
- **Alias spellings** are extra notations on one constructor; all parse,
  and the **last declared is canonical** — it is what the printer writes.
  Put the ASCII forms first and the display glyph last.
- **Spacing** is derived: the display printer spaces sentential
  connectives (infix closed over a `provable` sort: `P ∧ Q`) and any
  notation that takes its operands to another sort, returning none of
  theirs (`a = b`, `𝕋 A`, `Γ ⊢ A`). Everything else is set as tight as
  the surface delimiters allow (`¬P`, `∀x`, `R(a,b)`). Where two pieces
  would run together into one chunk — `∀x` against `Cube(x)` in a spec
  with no letter delimiters — they keep a space (`∀x Cube(x)`). A
  notation token declared a delimiter on one side only overrides both:
  see the two sides under `delimiter` below.
- **Display parenthesization** is derived: connective compounds are always
  parenthesized (the textbook full-paren convention); everything else
  gets exactly the parentheses the parser needs, read from its own
  precedence table (`1 + 0 * 0`, but `(1 + 0) * 0`). See `display
  drop-outer-parens` for the outermost pair.

The vocabulary is finite — MM0's nature. There is no subscript scheme; a
book that leans on `x_1` can declare a few such names explicitly (they
are valid MM0 identifiers).

## `delimiter $ <entries…> $`

```text
--| @syntax delimiter $ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z $
--| @syntax delimiter $ a b c d e f g h i j k l m n o p q r s t u v w x y z $
--| @syntax delimiter $ ( ) [ ] , $
--| @syntax delimiter $ -> => ⊃ → <-> <=> ≡ ↔ $
```

Where one chunk of student input ends and the next begins. This is the
most consequential line in a spec, because segmentation runs *before*
anything is looked up: the delimiters — not the term table, not the
notations — decide that `AxF(x)` is `A x F ( x )`. Only once a chunk's
boundaries are fixed is it classified, as a notation token, as a lexicon
name, or as both.

The shape and the meaning are MM0's own `delimiter` statement, and the
entries are **unioned** with it: whatever the file's `delimiter $ … $;`
declares for the engine stays in force for student input too. Both of
MM0's forms are accepted — one math string means both sides,

```text
--| @syntax delimiter $ ( ) , $
```

and two give the left and the right lists separately:

```text
--| @syntax delimiter $ ( $ $ ) $
```

The rule the two sides name is the engine's (`MathCursor.readToken` in
Aufbau's `src/trusted/parse.zig`): consume, then break **after** a *left*
delimiter and **before** whitespace or a *right* delimiter. An entry in
both lists therefore always stands alone as its own chunk, which is what
the one-list form gives you and what every spec in `specs/` uses. A
left-only entry closes the chunk it ends but does not break a run that
arrives at it, and a right-only entry does the reverse. Where two entries
could match at one position, the longest spelling wins, so `<->` is one
chunk and not `<`, `-`, `>`.

The display printer reads a one-sided notation token's declaration as
layout too: the token hugs the side it breaks at and stands off the
other. A right-only comma prints `R(a, b)` and a right-only context join
`A; B ⊢ C`, even where every letter is a delimiter and `R(a,b)` would
read back just as well. The cost is on the reading side: nothing breaks
after a right-only entry, so in a spec whose names are not delimiters a
student must type the space the printer writes (`a, b`, not `a,b`). The
union with the theory's own `delimiter` statement is per side, so an
entry that statement lists on both sides stays two-sided here, and has to
move to its right list as well.

One generalization beyond MM0: an entry may be **any string**, not a
single byte. That is the whole reason this annotation exists rather than
the plain statement — the engine's delimiter table is a `[256]bool`
indexed by byte, so it cannot hold `∧` (several bytes) or `->` (several
characters), and it does not need to, since engine math strings are
whitespace-separated. Student input is not.

### The quiet default

A spec that declares no `@syntax delimiter` is read under the theory's own
delimiters alone. There, tokens are separated by whitespace and brackets
and nothing else, so `~~P` is one chunk and does not parse. **Tight
textbook notation is an explicit opt-in** — a spec never acquires it by
accident, and adding a notation or a letter never grants it.

### What the reader checks

Only when the spec declares at least one `@syntax delimiter`; without one
none of this can bite.

- `delimiter_unknown` (error) — an entry that is neither a notation
  token, a grouping bracket, a lexicon name, nor an elab literal. It would
  cut input into a piece the parser must then reject: a boundary with
  nothing behind it. An elab literal counts because the layer reads that
  chunk before the parser does — a pattern literal always, a template
  literal when the rule is not `input-only` and delaboration matches it —
  and a delimiter is the only way to give a literal glued to a name its
  own chunk: `$ ?t:tm ' $` fires on `x'` only if `'` delimits.
- `delimiter_token_not_delimited` (warning) — a notation token that is
  not itself a delimiter. Advice, not breakage: the token still reads
  wherever something else bounds it, so with the letters declared `P->Q`
  is fine even if `->` is not. What it warns about is two such tokens
  meeting — `->~` is one chunk unless one of them delimits.
- `delimiter_unreachable_name` (error) — a lexicon name the delimiters
  split, reported with the pieces. No bracketing recovers it, because
  segmentation happened before anything knew the name existed. `elided`
  terms are exempt: they are supplied by the parser and dropped by the
  printer, never typed.

### What it buys

Boundaries fixed before any lookup are what make **declaring vocabulary
unable to change how existing input is cut up.** Under the character-level
maximal munch this replaced, appending `term ab: tm;` to the Magnus spec
silently turned `Fab` from `F` of `a` and `b` into `F` of the single name
`ab` — and since the printer spelled the new tree back as `Fab`, every
round trip stayed clean and nothing downstream could tell. Now a new
declaration has exactly two ways to go: the name survives segmentation and
existing input reads exactly as it did, or the delimiters split it and the
*spec* is refused, at authoring time, naming the pieces. There is no third
outcome in which a student's formula quietly means something else.
`tests/monotonicity.test.ts` holds the property to a corpus.

Only widening the delimiter set can move a boundary — which is why the set
is one visible declaration at the top of the file rather than something
that accumulates as the vocabulary grows.

## `elided`

```text
--| @syntax elided
term snil: seq;
```

This term may go unwritten. Parsing, a declared name expecting an
argument of `snil`'s sort that finds none gets `snil` supplied — bare `P`
parses as `P(snil)`, the 0-ary use of the predicate letter. Printing,
display drops it again (bare `P`), and engine mode writes it out in full
(`P (snil)`). One nullary term per sort (validated).

Engine text has no elision, since the engine never sees the annotation:
read in engine mode, as a theory's own statements are, `P s` is `P`
applied to `s`, and bare `P` is incomplete.

## `juxtaposed [compound] [bare-application]`

```text
--| @syntax juxtaposed
term scomma (s t: seq): seq;
```

Two operands written side by side denote this term anywhere in surface
text, when their sorts fit its two arguments. The annotated term must
take two arguments and carry an *infix* notation — adjacency inherits its
precedence and associativity, and the engine cannot read invisibility
either way (engine mode prints `x , y`). Its arguments and result may be
three different sorts: `term smul (c: num) (x: vec): vec` written `kv`.

A language may have several juxtaposed terms, and the sort of the left
operand says which one adjacency means, so the reader refuses two that
take the same left operand, counting coercions (`juxtaposed_overlap`).
Each is then an operator of its own, written as nothing, and precedence
treats it exactly as it would a visible one. With a product `mul` on
terms and an argument comma on sequences of them, `Fab` could be
`F(a·b)` or `F(a, b)`; with scalar and number products both after a
number, `klv` could be `(kl)v` or `k(lv)`. Nothing in the text says
which. The reader also refuses two with the same result sort
(`juxtaposed_duplicate`), since a juxtaposed argument of that sort reads
through its one combiner.

The reading has two faces, which are one mechanism. **Free-standing**,
adjacency of any two expressions of the sort is the combiner itself,
written as nothing: with a juxtaposed product `mul` at `infixl … prec
70`, `ab` is `a*b`, `abc` folds left, and `a(bc)` nests right, exactly as
the visible operator would. In **argument position**, a declared name's
argument is an expression of the combiner's sort read at the combiner's
precedence — `Rxy` is `R` applied to the sequence `x·y`, the pre-2019
forallx shape — so its operands fold through the same invisible
operator. An operand is therefore anything that binds tighter than the
arc: a variable, a constant, a name applied to bracketed arguments
(`Ff(a)`, `Rf(a)g(b)`), a postfix application (`Fx'`). The arc is only
ever an offer: a right-hand side that fails to parse, or to coerce into
the combiner's sort, simply ends the expression.

The operands fold along the notation's associativity: an `infixl`
comma builds `((x,y),z)`, an `infixr` one `x,(y,z)` — so an argument list
built by `term cons (t: tm) (s: seq): seq` and a coercion from `tm` reads
`Rxyz` too. A combiner whose result does not fit back into the side it
chains on does not chain: `num × vec → vec` reads `klv` as `k(lv)` under
`infixr`, and refuses it under `infixl`.

A juxtaposed argument is read the way MM0 reads a prefix notation's
operand, at the combiner's precedence, so precedence alone says where it
ends. An operator that binds tighter is read into it: with `+` above the
argument comma, `Rab+c` is `R(a, b+c)` and `ha+b` is `h(a+b)`. One that
binds looser ends it: `Fx ∧ Gy` ends at `∧`. And like a prefix notation,
the argument stands only where its context admits that precedence; where
the context binds tighter, the argument needs brackets
(`needs_parentheses`). Display follows suit: `h(a) + b` keeps its
brackets, since `ha+b` would read otherwise.

So an argument comma belongs **above** everything an atom can stand
under or beside: the connectives, `=`, and the prefix notations whose
operand can be an atom — a quantifier, negation. Magnus, the Logic Book
and the other built-in languages put it at 60. Under a quantifier at 40
a comma at 10 could never take an argument (`∀xRxy` has no reading), and
the reader warns of it (`juxtaposed_below_prefix`, naming the prefix
notation). MM0 refuses a prefix notation at the same precedence as a
left-associative infix, so a prefix notation that must hold an atom sits
at most one below the comma (the truth trees' `✓` is at 59).

Because adjacency *is* the combiner's notation, the notation's
precedence must sit where a written term-level infix would: **above**
the predicates over its sort. A product at `prec 70` under an `=` at
`prec 60` reads `ab=c` as `(ab)=c`; number them the other way around and
`ab=c` has no parse at all, since the glue slot swallows `b=c` and then
cannot coerce it.

An application inside an argument slot takes its arguments bracketed —
`Ff(a)`, never `Ffa` — as MM0 itself requires of an application in an
argument slot (`succ succ x` is refused). `@syntax juxtaposed
bare-application` lifts that: `Ffa` is `F(f(a))` and `Rgabc` is
`R(g(a,b), c)` for a binary `g`, each argument of the bare application
read at max (so `f(f(a))` glues as `ff(a)`). The reader refuses the flag
where it would be ambiguous. When a name that can stand in the slot has
an argument sort with an `@syntax elided` unit, `Fga` could be `F(g(a))`
or `F(g, a)` (`juxtaposed_bare_elided`). When its argument sort is itself
juxtaposed, the name would take every operand after it, and `Rhab` could
be `R(h(a), b)` or `R(h(a, b))` (`juxtaposed_bare_variadic`). Display
follows the flag.

`@syntax juxtaposed compound` additionally admits a parenthesized group
as an operand in argument position — `F(x)(y)`, `Fa(b)`, `(lambda x)a`
— folding through the combiner like any other operand, and a leading
group is then the first operand rather than application syntax. It suits
a sort whose compound operands are only ever written as groups, as in a
lambda calculus or a composition of functions. It is opt-in, not
inferred, because in a sort where names apply to bracketed arguments
(the Logic Book's functors) a group after one has two plausible owners:
`Ff(a)(b)` reads as `F(f(a), b)` inside a predicate, while `f(a)(b)` on
its own would fold into `f`. Without the flag a group is never an
operand, so `F(x)(y)` and `Fa(b)` are refused, as Magnus refuses them.
The two flags combine, in either order.

Engine text has neither face, since the engine never sees the
annotation: read in engine mode, as a theory's own statements are,
arguments are written out (`R (x , y)`), and `R x y` is `R` applied to
`x` with `y` left over.

Glue is not this annotation's to grant, though: `Rxy` is three operands
only if the delimiters already cut it into three chunks. A spec that
glues declares its letters (see `delimiter` above); one that does not
gets `R x y`, spaced.

This is a *parser* behavior, deliberately not an elab rule: `AxFx`
versus `Axy` can only be settled by trying the quantifier reading first
and falling back — Carnap's ordered alternatives, reproduced.

## `brackets <open> <close> [<open> <close>…]`

```text
--| @syntax brackets ( ) [ ]
```

Variant grouping pairs. `( )` is always available; a group must close with
the partner of the bracket that opened it. A grouping token may not also
be the token a notation starts with, where an operand could begin either
(validated, `grouping_token_conflict`). Later in a notation a variant
bracket is fine — `($box[$:max) a ($]$:0)` beside `[ ]` grouping — since
the parser reads a constant only where the notation expects it. `(` and
`)` are refused anywhere in a notation, the closing constant of
`($f($:max) x ($)$:0)` included: that is MM0's own rule, which reserves
them for grouping, and the engine refuses a theory that breaks it. A
longer token that contains one, such as `f(`, is not the bracket — though
in MM0 it only survives tokenizing where `(` is not a *right* delimiter.

## `forbid <relation>…`

```text
--| @syntax role conditional
--| @syntax forbid chain mix nest
term imp (ph ps: wff): wff;
```

Which unbracketed operands this connective refuses. The annotation sits on
the `term` and lists the relations an operand may not stand in to it:

| relation | forbids an unbracketed operand that is… | example |
| --- | --- | --- |
| `chain` | the same term, repeated | `A ∧ B ∧ C` |
| `mix` | a different term on the same rung | `A ∧ B ∨ C` |
| `nest` | a term on a tighter rung | `A → B ∧ C` |

The three are exhaustive. Precedence climbing parses an operand of an
operator at `p` with `min ≥ p` and admits only operators at `prec ≥ min`,
so an unbracketed operand's own operator is never *looser* than its
parent's; and a same-rung operand can only fall on the associative side,
since the other side parses at `p + 1`. There is no fourth case to name.

An unlisted relation is permitted, so an unmarked term refuses nothing,
which is the ordinary reading and the default. Repeating the annotation
accumulates. It is per-operator, so forbidding something of the
conditionals says nothing about conjunction. Only a two-place term with an
infix notation may carry it (validated) — anywhere else it would sit and do
nothing.

They constrain the *surface* only. Precedence and `infixl`/`infixr` are
shared with the engine, which will not accept two associativities on one
rung, so a refusal is stated here rather than by moving a notation to
another level — and setting one never re-reads a formula that already
parsed.

Some conventions, for orientation:

- forallx Calgary 2019 gives `imp` and `iff` `forbid chain mix nest` and
  leaves `and`/`or` alone: `(P ∧ Q) → R` wants its brackets, `P ∧ Q ∨ R`
  does not.
- Carnap's default table is `forbid chain mix`, so `P ∧ Q → R` passes while
  `P → Q → R` does not.
- `forbid mix` on `and`/`or` is "∧ and ∨ never abut unbracketed", leaving
  each free to repeat.

## `lint <name>`

The closed set of refusal conventions:

- `parenthesize-binary-only` — brackets may enclose only a compound whose
  main operator is a sentential connective; `(P)`, `(~P)`, `(a = b)` are
  mistakes, not noise (forallx). Argument parentheses — `R(a,b)` — are
  application syntax and exempt.
- `closed-sentences` — a free variable is an error, reported at its own
  position. Only variables of sorts some quantifier binds count; a
  `@vars` constant (Calgary's names) cannot be "free". A binder whose
  return sort depends on it (`term v {x: var}: tm x`) binds nothing, so
  it does not make its sort bindable.
- `distinct-binders` — a quantifier on a variable already bound by a
  quantifier around it is an error, reported at the inner one's variable:
  `∀x∃xFx` and `∀x(Fx ∧ ∃xGx)` are refused, `∀xFx ∧ ∃xGx` is not
  (forall x: UBC and Magnus's forallx: "A contains no x-quantifiers").
- `non-vacuous-binders` — a quantifier whose variable occurs free nowhere
  it binds is an error, reported at its variable: `∀xFa` is refused
  (Magnus's forallx: "A contains at least one occurrence of x"). With
  `distinct-binders` on as well, `∀x∃xFx` gets both errors, since the
  inner quantifier leaves the outer one nothing to bind.

`parse(text, { lints: false })` reads text without them — for input that
is grammatical but not surface-idiomatic. `parse(text, { mode: "engine" })`
reads this library's own engine-mode output instead: the theory's
delimiters rather than the surface set, no elaboration, and lints off
unless asked for.

`parse(text, { sort })` names the sort the result is read at: the text
must parse to that sort or coerce into it, or it is refused
(`term_not_sentence`, which carries both the sort it got and the one it
wanted). The default is `provableSort` — the first sort the file marks
`provable`, MM0's own way of saying "assertable" — which is the whole
story for a file with one such sort. A file with several has a real
choice to make, and the caller is who knows: from one merged
theory-and-language artifact, a translation exercise reads at the formula
sort and a proof widget at the judgement sort. The library privileges
neither; see `role` below for keeping the choice in the spec.

## `display <option>`

- `drop-outer-parens` — remove the one redundant pair the full-paren
  convention leaves around the whole formula. A formula is outermost
  wherever the sort changes above it, not only at the top: under a sign
  (`𝕋 A ∧ B`), either side of a turnstile, or as one entry of a context
  (`A ∧ B; C ⊢ D`, through the coercion that makes a formula a context).
  An operator of the formula's own sort keeps its operand's pair, so
  `¬(A ∧ B)` and `∀x(Fx → Gx)` are unchanged, and a pair the parser needs
  stays — a sign declared tighter than the connective writes `■ (A ∧ B)`.
- `rotate-brackets <pairs…>` — reserved: accepted and carried on the spec,
  not yet honored by the printer.

## `postfix $<token>$ prec <precedence>`

```text
--| @syntax delimiter $ ( ) 0 ' + × $
--| @syntax postfix $'$ prec 1000
term suc (n: tm): tm;
```

A notation written after its one argument, as Open Logic writes
successor: `x'`, `0'''`, `(x + y)'`. MM0 has none — a notation's first
literal must be a constant — so this one is the surface's alone. Student
text reads it, display writes it, and engine text spells the term by its
last MM0 notation or, with none, by name (`suc (x)`); `stripSyntaxAnnotations`
leaves the engine nothing to see. A `postfix` token in engine-mode input
is refused.

- **Precedence** is an operator's, read the way the precedence parser
  reads every other: the token applies to the expression before it when
  its precedence is at least the slot's. It iterates (`x''`), and a prefix
  operand takes it exactly when it binds tighter than the prefix — with
  `'` at 1000 and `¬` at 40, `¬x' = 0` is `¬((x') = 0)`; a prefix tighter
  than the postfix gives `(-x)'` for `-x'`. An infix of the same
  precedence groups as associativity says: `x + y'` is `(x + y)'` beside
  an `infixl +` at the postfix's precedence, `x + (y')` beside an `infixr`
  one, and the printer brackets accordingly.
- **The token** is a token like any notation's, so it may mean nothing
  else (`token_conflict`), and it reads glued to its operand (`x'`) only
  where a surface delimiter cuts it off — declare it one. Only the surface
  delimiters can kill it (`delimiter_splits_token`), since the engine never
  reads it.
- **The term** is the `term` or `def` the annotation sits on
  (`postfix_target` anywhere else), and must take exactly one regular
  argument and no bound one (`postfix_arity`). The shape is MM0's `prefix`
  statement without the name, which the attachment already gives.
- **Canonical spelling.** A term's postfix notation is how display writes
  it, whatever else it declares — that is what declaring one is for — and
  `spellingsOf` lists it first. `SurfaceLanguage.canonical` is display's
  choice; `engineCanonical` is the engine's, and never holds one.
- **Juxtaposition.** A postfix notation binds tighter than an argument
  comma, so a postfix application is an operand of a juxtaposed argument
  like any other, and display glues it: `Rx'y`.

## `elab $ <pattern> $ => $ <template> $ [input-only]`

```text
--| @syntax elab $ ( ?x:var ) $ => $ ∀ ?x $
```

A bidirectional token rule, named for the direction it runs on input:
elaboration, surface spelling to canonical tokens, with the reverse pass
delaborating canonical output back into the textbook's spelling. (The
engine's own `@rewrite` is a different thing entirely — directed rules
over *terms*, used for normalization during proof search. This layer never
sees a term.)

The pattern is a sequence of literal tokens and captures `?name:sort`
(optionally `+` one-or-more or `?` optional); the template is literal
tokens and references `?name`, where `?name<sep>*` joins a `+` capture's
repeats with a separator token.

A capture's class is a **sort**: it matches any single lexicon name — a
`@vars` token or a nullary declared term — whose sort coerces into it
(`?t:tm` takes constants and variables alike). The layer is deliberately
regular, and nesting facts (bracket matching, precedence) belong to the
parser.

A literal is **any single chunk**, with no requirement that it appear in
the spec's vocabulary. That is the point of the layer: it exists to accept
surface forms the MM0 grammar rejects, and the Quine rule above already
makes `(x)` mean something no declaration mentions — so constraining the
pieces while the whole is unconstrained would buy nothing. The one
requirement is *single chunk*: matching compares a literal against the
chunk at the scan point, and the surface delimiters fixed that chunk's
boundaries before anything was looked up. A literal the delimiters would
split is reported at read time (`elab_literal_split`) rather than left to
match nothing; write it as separate elements, as the rules here already
write `$ ( ?x:var ) $`. The converse is allowed: a literal may itself be a
delimiter, which is how it gets its own chunk where it is glued to a name. A literal containing `?` is reported too
(`elab_literal_looks_like_capture`) — a capture is its own element, and
the pattern is split on whitespace, so `$ (?x:var) $` is one literal and
never what was meant.

**A consequence worth stating.** Once literals need not be declared, the
spec's declarations are no longer the complete account of what a student
may type: whatever an elab literal absorbs is gone before the parser runs.
Tooling that enumerates a language's surface vocabulary — a symbol
palette, an "expected one of…" message — must read `spec.elabRules` as
well as the notations and the lexicon.

Forward, each rule makes **one left-to-right pass** in declaration order,
resuming after each replacement — no fixpoints, termination by
construction. An origin map carries every offset back to the source, so
diagnostics and term spans point at what the writer typed. A rule with a
literal the text does not contain is skipped without a pass, so a spec can
carry many rules that a given formula never uses (forallx UBC's two hundred
subscripts) at almost no cost.

**What that commits you to.** Three properties, none of which the parser
has — the parser backtracks over ambiguity, but only over what reaches it,
and this layer decides what does:

- *Leftmost* — the first match at the earliest scan point wins, and the
  span it consumed is replaced and never re-examined.
- *Greedy* — a `+` capture takes the maximum it can, and never gives one
  back so that the rest of the pattern can match.
- *One sweep per rule*, in declaration order — a later rule sees what
  earlier rules emitted, never the reverse.

So a rule can eat a span that had another reading. Prefer patterns
**anchored by a leading literal**, a spelling you chose, over
capture-initial ones, which fire wherever the sorts line up. Anchoring
lowers the odds; it does not prove the span had no other parse, and
nothing at read time can. The dialect where it genuinely breaks is one
with **both letter-spelled quantifiers and juxtaposed predication**, where
`Ax` really is both `∀x` and A-applied-to-x: there juxtaposition has to be
a parser behavior (`@syntax juxtaposed`), as it is for Magnus. Calgary has
the first and not the second, Magnus the second and not the first.

Backward — delaboration — the invertible rules run over display output in
reverse order: template as pattern, pattern as replacement. A linear rule
read backward *is* the display convention — the Quine rule above prints
`∀x` as `(x)`. A rule that drops or duplicates a capture has no
delaborator, so it must be marked `input-only` (validated) and is skipped
when printing.

## `role <name>`

```text
--| @syntax role conditional
term imp (p q: wff): wff;
```

Passthrough metadata naming what a declaration *means* to a consumer — a
truth-table evaluator looks for `conjunction`, a model checker for
`forall`. The library records roles and **interprets none of them**.
Lexicon letters need no roles: a predicate *is* a term returning a
provable sort, a function one returning a term sort — derivable from
shape.

A role may sit on a **sort** as readily as on a term, recorded the same
way, on `SortInfo.roles`:

```text
--| @syntax role sentence
sort wff;
```

Still uninterpreted here — but this is the shape to reach for when an
application has to pick a sort out of a file that declares several. The
sort student input is read at is a `parse` argument, not a property of
the spec (see below); a consumer that would rather not hard-code `"wff"`
against a language id can read it off the spec instead:

```ts
const sentence = [...spec.sorts.values()].find((s) =>
  s.roles.includes("sentence"),
)?.name;
language.parse(text, { sort: sentence ?? undefined });
```

That keeps the choice where it belongs — in the spec, which is data —
without the library privileging one sort name. The same shape serves a
consumer that evaluates terms: Carnap marks the sort its model domains
interpret (`@syntax role individual` on `tm`; sorts coercing into it
count) and the sort a textbook's variadic letters take their argument
list in (`@syntax role argument-list` on `seq`), and flattens a node of
the latter by structure, so it never needs the comma's name.

A role may sit on a **rule** as well, on `RuleInfo.roles`, for what a
consumer needs to know about a rule beyond its name. A proof editor that
lays lines out in the Fitch style has to tell the lines that open a
hypothesis from the ones that cite a rule; that is a fact about the
calculus, not about any one proof, so the calculus says it:

```text
--| @syntax role assumption
--| @syntax alias AS
axiom ax (ga: ctx) (ph: wff): $ ga ; ph ⊢ ph $;
```

The role names what the rule *is*; the alias, what a proof *writes*.
Keep them apart: a consumer that looked for the rule spelled `AS` would
break the moment a book spelled it `PR`.

## `metavariables $ <names…> $ [$ <names…> $]`

```text
--| @syntax metavariables $ 𝒜 ℬ 𝒞 𝒟 ℰ $
provable sort wff;
--| @syntax metavariables $ Γ Δ Σ Π $
sort ctx;
--| @syntax metavariables $ 𝑥 𝑦 𝑧 $ $ 𝑡 𝑢 𝑣 $
sort obj;
```

The letters a rule's binders of this sort print as, where a consumer shows
the rule itself: an editor saying which rule a proof line failed, a rule
card. MM0 identifiers are ASCII, so `axiom imp_elim (ga de si: ctx) (ph ps:
wff)` can never name its binders 𝒜 and Γ; this says how they print, the way
a notation says how a term does.

One math string serves every binder of the sort. Two, as with
`delimiter`, split them by the kind of binder: the first for bound
`{x: obj}` binders, the second for regular `(t: obj)` ones — the order MM0
declarations usually list them in. A one-sort first-order theory needs
this, since its variables and its terms are binders of the same sort:
with two lists, ∀E shows as `∀𝑥 𝒜 ∴ {𝑥 / 𝑡}𝒜` rather than running the
two together. The kind is the binder's in the rule's own declaration.

The reader records the lists, in order, on `SortInfo.metavariables`
(`bound` and `regular`, the same list when one was written; both empty
without the annotation). Which binder gets which letter is the
consumer's, since only it knows how it lays the rule out; the convention
is the order the shown rule meets them, each binder of the sort taking the
next letter of its kind's list not yet used in that rule, so `ph ∨ ps,
ph … ch, ps … ch ∴ ch` shows as `𝒜 ∨ ℬ, 𝒜 … 𝒞, ℬ … 𝒞 ∴ 𝒞`. A binder left
over when its list runs out prints as named. Nothing reads a metavariable
back: the names are display only, and no token table holds them. The
printer spaces a letter off its neighbours unless a delimiter separates
them, as it would any chunk it cannot prove reads back alone; declare the
letters `@syntax delimiter`s, like a lexicon's one-letter names, and the
shown rule sets them tight.

What the reader checks: the annotation sits on a sort
(`metavariables_target`), once per sort (`metavariables_duplicate`), and
names each letter once across both lists (`metavariable_repeated`). A
letter the language could also read — a notation token, a bracket, a
name, a variable — is a warning (`metavariable_is_token`): with a sentence
letter `A`, a rule shown as `A ∧ B` would say something else. Two sorts
may share letters; a consumer that skips a letter already used in the
rule keeps them apart.

## `alias <name>…`

```text
--| @syntax alias ∧I &I ^I
axiom and_intro (ga: ctx) (ph ps: wff): $ ga ⊢ ph $ > $ ga ⊢ ps $ > $ ga ⊢ ph ∧ ps $;
```

Further names a proof may cite the rule by. MM0 identifiers are ASCII, so
a textbook's `∧I` can never be the axiom's own name; the alias is the
surface name for it, the way a notation is the surface spelling of a
term. Several aliases on one rule, and several `alias` lines, both read;
the alias is a whitespace-free token by construction, which is the shape
a citation has wherever a proof line is read.

The reader records them on `RuleInfo.aliases` (`Spec.rules`, every axiom
and theorem keyed by name) and inverts them once into `Spec.ruleAliases`,
alias to rule. That map is the whole consumer contract:

```ts
const rule = spec.ruleAliases.get(cited) ?? cited; // what the engine sees
```

A canonical name is never a key, so a citation that is already the
engine's passes through unchanged, and an unknown name reaches the engine
to be refused there, spelled as the student wrote it. The library
resolves nothing itself: a proof format is a consumer's, not the spec's.

What the reader checks: an alias must mean exactly one rule. A name any
rule already has (`alias_is_rule_name`) and an alias another rule already
claimed (`alias_duplicate`, the first owner keeps it) are both refused;
so is a second declaration of one rule name (`duplicate_declaration`),
which the engine would refuse anyway and which would leave the table
unable to say which declaration an alias meant. Repeating an alias on its
own rule is idle. An `alias` line on anything but an axiom or theorem is
`alias_target`.

### The engine's `@fallback`

A textbook rule the theory states as two axioms — ∧E, whose left and
right sides are `and_elim_l` and `and_elim_r` — gets one citation name
from the engine's own `@fallback`, not from a many-rule alias: the alias
sits on the second axiom, which falls back to the first.

```text
axiom and_elim_l (ga: ctx) (ph ps: wff): $ ga ⊢ ph ∧ ps $ > $ ga ⊢ ph $;
--| @fallback and_elim_l
--| @syntax alias ∧E
axiom and_elim_r (ga: ctx) (ph ps: wff): $ ga ⊢ ph ∧ ps $ > $ ga ⊢ ps $;
```

The reader listens in, as it does for `@vars`: the line stays in
`foreignAnnotations` for the engine, and the target is recorded on
`RuleInfo.fallback` (`null` without one), so a consumer that shows a rule
can show the rest of its family without parsing annotation text. It
checks what the engine requires — one `@fallback` per rule
(`fallback_duplicate`, the first stands), naming an earlier axiom or
theorem (`fallback_unknown`) — so following `fallback` from any rule
always ends.

### The engine's `@acui` and `@relation`

A consumer that compares terms the way the engine does needs to know what
the engine compares them modulo, so the reader listens in on these two as
well, the lines staying foreign:

```text
term emp: ctx;
--| @acui ctx_assoc ctx_comm emp ctx_idem
term join (g h: ctx): ctx;

--| @relation wff bi biid bitr bisym mpbi
axiom biid (a: wff): $ a <-> a $;
```

`TermInfo.acui` holds a term's laws (`assoc`, `comm`, `unit`, `idem`, the
optional two `null` where the line writes `_`), and `Spec.relations` each
sort's relation bundle (`term`, `refl`, `trans`, `symm`, and `transport`,
`null` for `_`). The reader checks what the engine checks on reading the
line: an `@acui` term takes two regular arguments of its own sort
(`acui_combiner`) and its unit is a constant of that sort declared before
it (`acui_unit`); a second `@relation` for one sort is an error
(`relation_duplicate`), since the engine refuses the file. A line short of its words is ignored, as the engine ignores
it, and the laws' shapes are left to the engine, which checks them once
they are declared — perhaps later, perhaps in a proof file.

### The engine's `@hole` and `@unknown`

A proof line may leave parts to be filled: a sort's hole token stands for
a fresh hole at each occurrence, and a token its `@unknown` prefix starts
and is longer than is a *named unknown*, one expression across the lines
of a proof (Aufbau 0.0.20).

```text
--| @hole _wff
--| @unknown ?
provable sort wff;
```

The reader records them on `SortInfo.hole` and `SortInfo.unknownPrefix`
(`null` without), and checks what the engine checks: one token each
(`hole_invalid`, `unknown_invalid`), once per sort (`hole_duplicate`,
`unknown_duplicate`), a prefix and a hole token belonging to one sort
(`unknown_prefix_shared`, `hole_token_shared`), a prefix the theory's
delimiters leave whole (`unknown_prefix_delimited`; one only the surface
set splits is a warning, `unknown_prefix_surface_delimited`, since it still
reads as engine text), a hole token that means nothing
else (`hole_token_taken`), and no other token starting with a prefix
(`unknown_prefix_collision`) — so a token is a hole, a named unknown, or
neither, wherever it stands. As in the engine, a `@vars` token may equal a
prefix, a sort's hole token may be its own prefix, and a token that is
exactly a prefix names nothing, even where a shorter prefix starts it.

A parse reads holes only when asked, `parse(text, { holes: true })`, as
the engine reads them only in proof lines; each is a `HoleTerm` (`kind:
"hole"`, with `name`, `sort`, and `named`). Without it, a hole token is
refused as `hole_not_allowed`. A hole is a leaf of its sort: it coerces,
prints as its name, and normalizes to itself, but it never fills a binder
and is never a variable — `freeVariables`, `variables` and `substitute`
pass it by, and its `termKey` is apart from any variable's. The library
fills no hole; the engine's compile result lists what it solved each
named unknown to, as engine text to read back with `holes: true`.
