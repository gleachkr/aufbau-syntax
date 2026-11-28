import { describe, expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { loadCompiler } from "@aufbau/compiler";
import type { Term } from "../src/index";
import {
  parseSpec,
  printTerm,
  SurfaceLanguage,
  spellingsOf,
  stripSyntaxAnnotations,
} from "../src/index";

/**
 * `@syntax postfix`: a notation written after its one argument, which MM0
 * cannot declare. Open Logic's arithmetic writes successor so — `x'`,
 * `0'''`, `(x + y)'` — and the fixture is that language. Student text
 * reads it and display writes it; engine text never has one.
 */
const ARITHMETIC = readFileSync(
  new URL("./fixtures/arithmetic.mm0", import.meta.url).pathname,
  "utf8",
);

const lang = new SurfaceLanguage(parseSpec(ARITHMETIC).spec);

function read(text: string, sort = "tm"): Term {
  const result = lang.parse(text, { sort });

  if (!result.ok) {
    throw new Error(result.diagnostics.map((d) => d.message).join("; "));
  }

  return result.term;
}

/** The tree as nested names, the coercion-free shape of a term. */
function shape(term: Term): string {
  if (term.kind !== "app") {
    return term.name;
  }

  return term.args.length === 0
    ? term.term
    : `${term.term}(${term.args.map(shape).join(",")})`;
}

function ids(source: string): string[] {
  return parseSpec(source).diagnostics.map((d) => d.id);
}

describe("reading @syntax postfix", () => {
  test("it is a notation of its term, in declaration order", () => {
    const { spec, diagnostics } = parseSpec(ARITHMETIC);

    expect(diagnostics).toEqual([]);
    expect(
      spec.notations
        .filter((n) => n.term === "suc")
        .map((n) => (n.form === "simple" ? [n.fixity, n.token, n.prec] : [])),
    ).toEqual([["postfix", "'", 1000]]);
  });

  test("the engine never sees it", () => {
    expect(stripSyntaxAnnotations(ARITHMETIC)).not.toContain("@syntax");
  });

  test("a malformed one names its shape", () => {
    expect(
      ids("sort s;\n--| @syntax postfix $'$\nterm f (a: s): s;"),
    ).toEqual(["syntax_bad_postfix"]);
    // MM0's statement shape, term name and all, is not this one.
    expect(
      ids("sort s;\n--| @syntax postfix f: $'$ prec 10\nterm f (a: s): s;"),
    ).toEqual(["syntax_bad_postfix"]);
  });

  test("it sits on a term that takes exactly one argument", () => {
    expect(ids("sort s;\n--| @syntax postfix $!$ prec 10\nsort t;")).toEqual([
      "postfix_target",
    ]);
    expect(
      ids("sort s;\n--| @syntax postfix $!$ prec 10\nterm f (a b: s): s;"),
    ).toEqual(["postfix_arity"]);
    expect(
      ids(
        "sort s;\n--| @syntax postfix $!$ prec 10\nterm f {x: s} (a: s x): s;",
      ),
    ).toEqual(["postfix_arity"]);
  });

  test("its token means nothing else", () => {
    expect(
      ids(
        "sort s;\n--| @syntax postfix $!$ prec 10\nterm f (a: s): s;\nterm g (a b: s): s;\ninfixl g: $!$ prec 10;",
      ),
    ).toEqual(["token_conflict"]);
  });
});

describe("parsing", () => {
  test("it iterates, and takes a group or a constant", () => {
    expect(shape(read("0'''"))).toBe("suc(suc(suc(zero)))");
    expect(shape(read("(x+y)'"))).toBe("suc(add(x,y))");
    expect(shape(read("x '"))).toBe("suc(x)");
  });

  test("it binds at its precedence, here tighter than every infix", () => {
    expect(shape(read("x + y'"))).toBe("add(x,suc(y))");
    expect(shape(read("x' × y"))).toBe("mul(suc(x),y)");
    expect(shape(read("x'' < y × z'", "wff"))).toBe(
      "lt(suc(suc(x)),mul(y,suc(z)))",
    );
  });

  test("a prefix's operand takes it when it binds tighter than the prefix", () => {
    // `~` binds looser than `'`, `-` tighter.
    const source = `--| @syntax delimiter $ ( ) ' ~ - $
delimiter $ ( ) $;
--| @vars x
sort tm;
--| @syntax postfix $'$ prec 50
term suc (n: tm): tm;
term inv (n: tm): tm;
prefix inv: $~$ prec 40;
term neg (n: tm): tm;
prefix neg: $-$ prec 60;
`;
    const local = new SurfaceLanguage(parseSpec(source).spec);
    const parsed = (text: string) => {
      const result = local.parse(text, { sort: "tm" });

      return result.ok ? shape(result.term) : "✗";
    };

    expect(parsed("~x'")).toBe("inv(suc(x))");
    expect(parsed("-x'")).toBe("suc(neg(x))");
    expect(parsed("-(x')")).toBe("neg(suc(x))");
  });

  test("it is a stray token where nothing precedes it", () => {
    expect(lang.parse("'x", { sort: "tm" }).ok).toBe(false);
  });

  test("engine text has no postfix", () => {
    const result = lang.parse("x '", { mode: "engine", sort: "tm" });

    expect(result.ok).toBe(false);
  });
});

describe("printing", () => {
  test("display writes it, with brackets only where they are needed", () => {
    expect(printTerm(lang, read("0'''"))).toBe("0'''");
    expect(printTerm(lang, read("(x + y)'"))).toBe("(x+y)'");
    expect(printTerm(lang, read("x + (y')"))).toBe("x+y'");
    expect(printTerm(lang, read("((x)')'"))).toBe("x''");
  });

  test("engine text writes the term by name", () => {
    expect(printTerm(lang, read("x'"), "engine")).toBe("suc (x)");
    expect(printTerm(lang, read("(x + y)'"), "engine")).toBe("suc (x + y)");
  });

  test("its token is the term's display spelling", () => {
    expect(spellingsOf(lang, "suc")).toEqual(["'"]);
    expect(lang.canonical.get("suc")?.form).toBe("simple");
    expect(lang.engineCanonical.has("suc")).toBe(false);
  });

  test("a postfix outranks an MM0 notation in display, never in engine text", () => {
    const source = `${ARITHMETIC}\n--| @syntax delimiter $ ! $\n--| @syntax postfix $!$ prec 1000\nterm pred (n: tm): tm;\nprefix pred: $P$ prec max;\naxiom pred_ax (a: tm): $ pred a = a $;`;
    const both = new SurfaceLanguage(parseSpec(source).spec);
    const term = both.parse("x!", { sort: "tm" });

    expect(term.ok).toBe(true);

    if (term.ok) {
      expect(printTerm(both, term.term)).toBe("x!");
      expect(printTerm(both, term.term, "engine")).toBe("(P x)");
    }
  });
});

describe("the Aufbau compiler reads the engine text", () => {
  test("a theorem stated through successors compiles and checks", async () => {
    const compiler = await loadCompiler();
    const surface = "x' + 0'' = x' + 0''";
    const term = read(surface, "wff");
    const engine = printTerm(lang, term, "engine");
    const mm0 = [
      stripSyntaxAnnotations(ARITHMETIC),
      `theorem t (x: tm): $ ${engine} $;`,
    ].join("\n");
    const result = compiler.compile(
      mm0,
      `t\n---\nl1: $ ${engine} $ by refl\n`,
    );

    expect(engine).not.toContain("'");
    expect(result.ok).toBe(true);
  });
});
