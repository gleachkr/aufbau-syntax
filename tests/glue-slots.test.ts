import { describe, expect, test } from "bun:test";
import type { Term } from "../src/index";
import { parseSpec, printTerm, SurfaceLanguage } from "../src/index";

/**
 * A juxtaposed argument slot — `Fxy` — read as one expression at the
 * combiner's precedence, the same arc the free-standing face uses. An
 * operand is then anything that binds tighter than the arc: a variable,
 * a constant, a functor applied to bracketed arguments (`Ff(a)`, the
 * Logic Book's PDE), a postfix application (`Fx'`). An operator that
 * binds looser ends it, as it ends a prefix notation's operand, so the
 * argument comma sits above the connectives, `=` and the quantifiers.
 *
 * An unbracketed application inside a slot is refused unless the
 * combiner says `bare-application`: `Ffa` needs to be `Ff(a)`, as MM0
 * itself refuses `succ succ x`.
 */

const LETTERS = "F G R a b c f g h x y";

const base = (
  juxtaposed: string,
  functors: string,
): string => `--| @syntax delimiter $ ${LETTERS} ( ) , ∧ = ' + ι $
delimiter $ ( ) , $;

provable sort wff;
--| @vars x y
sort tm;
sort seq;

term t2s (t: tm): seq;
coercion t2s: tm > seq;

--| @syntax elided
term snil: seq;

--| @syntax ${juxtaposed}
term scomma (s t: seq): seq;
infixl scomma: $,$ prec 60;

term F (s: seq): wff;
term G (s: seq): wff;
term R (s: seq): wff;

term a: tm;
term b: tm;
term c: tm;

${functors}

--| @syntax postfix $'$ prec 1000
term suc (t: tm): tm;

term and (p q: wff): wff;
infixl and: $∧$ prec 40;

term eq (s t: tm): wff;
infixl eq: $=$ prec 50;

term plus (s t: tm): tm;
infixl plus: $+$ prec 65;

term the {x: tm} (p: wff x): tm;
prefix the: $ι$ prec 50;
`;

/** Unary and binary functors over terms, plus a variadic one over seq. */
const FUNCTORS = `term f (t: tm): tm;
term g (s t: tm): tm;
term h (s: seq): tm;`;

const bracketed = language(base("juxtaposed", FUNCTORS));
/** No functor over the elided seq, so bare application is unambiguous. */
const bare = language(
  base(
    "juxtaposed bare-application",
    "term f (t: tm): tm;\nterm g (s t: tm): tm;\nterm h: tm;",
  ),
);

function language(source: string): SurfaceLanguage {
  const { spec, diagnostics } = parseSpec(source);

  expect(diagnostics.map((d) => d.message)).toEqual([]);

  return new SurfaceLanguage(spec);
}

function sexpr(term: Term, lang: SurfaceLanguage): string {
  if (term.kind !== "app") {
    return term.kind === "variable" ? term.name : term.name;
  }

  if (term.args.length === 1 && lang.coercionNames.has(term.term)) {
    const inner = term.args[0];

    if (inner !== undefined) {
      return sexpr(inner, lang);
    }
  }

  return term.args.length === 0
    ? term.term
    : `(${[term.term, ...term.args.map((arg) => sexpr(arg, lang))].join(" ")})`;
}

function read(lang: SurfaceLanguage, source: string): string {
  const result = lang.parse(source);

  if (!result.ok) {
    throw new Error(
      `Expected '${source}' to parse: ${result.diagnostics[0]?.message}`,
    );
  }

  return sexpr(result.term, lang);
}

function refused(lang: SurfaceLanguage, source: string): string[] {
  const result = lang.parse(source);

  expect(result.ok).toBe(false);

  return result.diagnostics.map((d) => d.id);
}

function shown(lang: SurfaceLanguage, source: string): string {
  const result = lang.parse(source);

  if (!result.ok) {
    throw new Error(`Expected '${source}' to parse.`);
  }

  return printTerm(lang, result.term, "display");
}

describe("operands in a juxtaposed slot", () => {
  test("a functor applied to bracketed arguments is one operand", () => {
    expect(read(bracketed, "Ff(a)")).toBe("(F (f a))");
    expect(read(bracketed, "Rf(a)b")).toBe("(R (scomma (f a) b))");
    expect(read(bracketed, "Rbf(a)")).toBe("(R (scomma b (f a)))");
    expect(read(bracketed, "Ff(f(a))")).toBe("(F (f (f a)))");
    expect(read(bracketed, "Rf(a)g(b)(c)")).toBe(
      "(R (scomma (f a) (g b c)))",
    );
    expect(read(bracketed, "Fh(a,b)")).toBe("(F (h (scomma a b)))");
    expect(read(bracketed, "Fh(ab)")).toBe("(F (h (scomma a b)))");
  });

  test("a postfix application is one operand", () => {
    expect(read(bracketed, "Fx'")).toBe("(F (suc x))");
    expect(read(bracketed, "Rx'y")).toBe("(R (scomma (suc x) y))");
    expect(read(bracketed, "Ff(a)'")).toBe("(F (suc (f a)))");
  });

  test("a looser connective ends the slot", () => {
    expect(read(bracketed, "Ff(a) ∧ Gb")).toBe("(and (F (f a)) (G b))");
    expect(read(bracketed, "Fab ∧ Rx'")).toBe(
      "(and (F (scomma a b)) (R (suc x)))",
    );
    expect(read(bracketed, "f(a) = b ∧ Fa")).toBe("(and (eq (f a) b) (F a))");
  });

  test("the combiner's written spelling continues the slot", () => {
    // The arc is the comma written as nothing, at the same precedence, so
    // the visible comma reads inside the slot exactly as adjacency does.
    expect(read(bracketed, "Fa,b")).toBe(read(bracketed, "Fab"));
    expect(read(bracketed, "Fa,f(b)")).toBe("(F (scomma a (f b)))");
  });

  test("a looser operator ends the slot", () => {
    // `=` at 50 binds looser than the comma at 60: the slot of `h` ends
    // before it, as a prefix notation's operand would.
    expect(read(bracketed, "ha = c")).toBe("(eq (h a) c)");
    expect(read(bracketed, "hab = c")).toBe("(eq (h (scomma a b)) c)");
    expect(shown(bracketed, "h(a) = c")).toBe("ha = c");
  });

  test("a tighter operator is read into the slot, and display agrees", () => {
    // `+` at 65 binds tighter than the comma, so `ha + b` is `h(a+b)`,
    // as `Rab+c` is `R(a, b+c)`; `h(a) + b` keeps its brackets.
    expect(read(bracketed, "ha + b = c")).toBe("(eq (h (plus a b)) c)");
    expect(read(bracketed, "Rab+c")).toBe("(R (scomma a (plus b c)))");

    for (const [source, display] of [
      ["h(a) + b = c", "h(a)+b = c"],
      // A written infix is never glued: its operand keeps the brackets.
      ["h(a+b) = c", "h(a+b) = c"],
      ["F(h(a)+b)", "F(h(a)+b)"],
      ["h(ab)+c = a", "h(ab)+c = a"],
      ["h(a)' = b", "h(a)' = b"],
    ] as const) {
      expect(shown(bracketed, source)).toBe(display);
      expect(read(bracketed, display)).toBe(read(bracketed, source));
    }
  });

  test("a slot stands only where its precedence may", () => {
    // `ι` at 50 cannot stand in a slot read at 60, and its body, read at
    // 50, holds a slot of its own.
    expect(refused(bracketed, "GιxFx")).toContain("needs_parentheses");
    expect(read(bracketed, "G(ιxFx)")).toBe("(G (the x (F x)))");
    // The comma binds tighter than `ι`, so it belongs to `F` in there.
    expect(read(bracketed, "G(ιxFx, a)")).toBe(
      "(G (the x (F (scomma x a))))",
    );

    for (const source of ["G(ιxFx)", "G((ιxFx), a)", "G(ιxFxa)"]) {
      const display = shown(bracketed, source);

      expect(read(bracketed, display)).toBe(read(bracketed, source));
    }
  });

  test("a bare letter still elides its arguments", () => {
    expect(read(bracketed, "F ∧ G")).toBe("(and (F snil) (G snil))");
    expect(read(bracketed, "Fh")).toBe("(F (h snil))");
  });

  test("an unbracketed application is refused by default", () => {
    expect(refused(bracketed, "Ffa")).toContain("needs_parentheses");
    expect(refused(bracketed, "Rgab")).toContain("needs_parentheses");
  });

  test("bare-application lets the application stand unbracketed", () => {
    expect(read(bare, "Ffa")).toBe("(F (f a))");
    expect(read(bare, "Rfab")).toBe("(R (scomma (f a) b))");
    expect(read(bare, "Fgab")).toBe("(F (g a b))");
    expect(read(bare, "Rgabc")).toBe("(R (scomma (g a b) c))");
    expect(read(bare, "Fff(a)")).toBe("(F (f (f a)))");
    // The bracketed spelling still reads.
    expect(read(bare, "Rg(a)(b)c")).toBe("(R (scomma (g a b) c))");
  });
});

describe("reading the flag", () => {
  test("bare-application is refused over an elided argument sort", () => {
    const { diagnostics } = parseSpec(
      base("juxtaposed bare-application", FUNCTORS),
    );

    expect(diagnostics.map((d) => d.id)).toEqual(["juxtaposed_bare_elided"]);
  });

  test("bare-application is refused over a juxtaposed argument sort", () => {
    // With nothing elided, `h` over seq would still swallow every operand
    // after it: `Rhab` is `R(h(a), b)` or `R(h(a, b))`.
    const { diagnostics } = parseSpec(
      base("juxtaposed bare-application", FUNCTORS).replace(
        "--| @syntax elided\n",
        "",
      ),
    );

    expect(diagnostics.map((d) => d.id)).toEqual([
      "juxtaposed_bare_variadic",
    ]);
  });

  test("a comma below a prefix operator draws a warning", () => {
    const { diagnostics } = parseSpec(
      base("juxtaposed", FUNCTORS).replace("$,$ prec 60", "$,$ prec 10"),
    );

    expect(diagnostics.map((d) => [d.id, d.severity])).toEqual([
      ["juxtaposed_below_prefix", "warning"],
    ]);
    expect(diagnostics[0]?.message).toBe(
      "the juxtaposed scomma is at precedence 10, below ι at 50, so a name under ι cannot take a juxtaposed argument; raise scomma above 50",
    );

    // And indeed: under `ι` the argument needs its brackets.
    const low = new SurfaceLanguage(
      parseSpec(
        base("juxtaposed", FUNCTORS).replace("$,$ prec 60", "$,$ prec 10"),
      ).spec,
    );

    expect(refused(low, "G(ιxFx)")).toContain("needs_parentheses");
    expect(read(low, "G(ιxF(x))")).toBe("(G (the x (F x)))");
  });

  test("the flags combine, in either order, once each", () => {
    for (const flags of [
      "compound bare-application",
      "bare-application compound",
    ]) {
      const { spec, diagnostics } = parseSpec(
        base(
          `juxtaposed ${flags}`,
          "term f (t: tm): tm;\nterm g: tm;\nterm h: tm;",
        ),
      );

      expect(diagnostics).toEqual([]);
      expect(spec.terms.get("scomma")).toMatchObject({
        juxtaposedCompound: true,
        juxtaposedBareApplication: true,
      });
    }

    const twice = parseSpec(
      base(
        "juxtaposed compound compound",
        "term f: tm;\nterm g: tm;\nterm h: tm;",
      ),
    );

    expect(twice.diagnostics.map((d) => d.id)).toEqual([
      "syntax_bad_juxtaposed",
    ]);
  });
});

describe("printing operands in a juxtaposed slot", () => {
  test("a bracketed application glues, and reads back", () => {
    for (const [source, display] of [
      ["Ff(a)", "Ff(a)"],
      ["Rf(a)b", "Rf(a)b"],
      ["Rbf(a)", "Rbf(a)"],
      ["Ff(f(a))", "Ff(f(a))"],
      ["Fx'", "Fx'"],
      ["Rx'y", "Rx'y"],
      ["Fh(ab)", "Fh(ab)"],
    ] as const) {
      expect(shown(bracketed, source)).toBe(display);
      expect(read(bracketed, display)).toBe(read(bracketed, source));
    }
  });

  test("bare-application prints the application bare", () => {
    for (const [source, display] of [
      ["Ff(a)", "Ffa"],
      ["Rf(a)b", "Rfab"],
      ["Fg(a)(b)", "Fgab"],
      // An application's own arguments are read at max, where only a
      // bracketed application stands.
      ["Ff(f(a))", "Fff(a)"],
    ] as const) {
      expect(shown(bare, source)).toBe(display);
      expect(read(bare, display)).toBe(read(bare, source));
    }
  });
});

describe("combiners over different sorts", () => {
  /** Scalar times vector, written by juxtaposition: `kv`. */
  const vectors = language(`--| @syntax delimiter $ k l v w ( ) + . $
delimiter $ ( ) $;

sort num;
provable sort vec;

term k: num;
term l: num;
term v: vec;
term w: vec;

--| @syntax juxtaposed
term smul (c: num) (x: vec): vec;
infixr smul: $.$ prec 70;

term add (x y: vec): vec;
infixl add: $+$ prec 50;
`);

  test("adjacency picks the combiner by the operands' sorts", () => {
    expect(read(vectors, "kv")).toBe("(smul k v)");
    expect(read(vectors, "klv")).toBe("(smul k (smul l v))");
    expect(read(vectors, "kv + w")).toBe("(add (smul k v) w)");
    // Two vectors have no invisible operator between them.
    expect(refused(vectors, "vw")).not.toEqual([]);
  });

  test("a scaled vector prints by juxtaposition, and reads back", () => {
    for (const [source, display] of [
      ["k.v", "kv"],
      ["k.(l.v)", "klv"],
      ["k.(v + w)", "k.(v + w)"],
    ] as const) {
      expect(shown(vectors, source)).toBe(display);
      expect(read(vectors, display)).toBe(read(vectors, source));
    }
  });

  test("a left operand's own operators stay in the slot", () => {
    // `!` makes a number, not a vector, but `k!` is the left operand of
    // the scaling, which makes one.
    const scaled = language(`--| @syntax delimiter $ P k v ( ) . ! $
delimiter $ ( ) $;

sort num;
sort vec;
provable sort wff;

term k: num;
term v: vec;

--| @syntax postfix $!$ prec 1000
term fact (n: num): num;

--| @syntax juxtaposed
term smul (c: num) (x: vec): vec;
infixr smul: $.$ prec 70;

term P (x: vec): wff;
`);

    expect(read(scaled, "Pk!v")).toBe("(P (smul (fact k) v))");
    expect(shown(scaled, "P(k!.v)")).toBe("Pk!v");
  });

  /** An argument list built by `cons` onto a one-element list. */
  const lists = language(`--| @syntax delimiter $ F a b c ( ) , $
delimiter $ ( ) , $;

provable sort wff;
sort tm;
sort seq;

term one (t: tm): seq;
coercion one: tm > seq;

--| @syntax elided
term nil: seq;

--| @syntax juxtaposed
term cons (t: tm) (s: seq): seq;
infixr cons: $,$ prec 60;

term F (s: seq): wff;
term a: tm;
term b: tm;
term c: tm;
`);

  test("a juxtaposed argument folds along a right-nested combiner", () => {
    expect(read(lists, "Fabc")).toBe("(F (cons a (cons b c)))");
    expect(read(lists, "Fa,b")).toBe("(F (cons a b))");
    expect(read(lists, "F")).toBe("(F nil)");

    for (const source of ["Fabc", "F(a,b)", "Fa"]) {
      const display = shown(lists, source);

      expect(display).toBe(source === "F(a,b)" ? "Fab" : source);
      expect(read(lists, display)).toBe(read(lists, source));
    }
  });
});
