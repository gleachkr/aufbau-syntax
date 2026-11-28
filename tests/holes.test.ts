import { describe, expect, test } from "bun:test";
import { loadCompiler } from "@aufbau/compiler";
import type { Term } from "../src/index";
import {
  normalTerm,
  parseSpec,
  printTerm,
  SurfaceLanguage,
  termKey,
} from "../src/index";

/**
 * The engine's holes, as Aufbau 0.0.20 reads them in a proof line: a
 * sort's `@hole` token, fresh at each occurrence, and the named unknowns
 * of its `@unknown` prefix (`?a`), one expression across the proof.
 */
const THEORY = `delimiter $ ( ) $;
--| @hole _wff
--| @unknown ?
provable sort wff;
--| @hole _ctx
--| @unknown ?G
sort ctx;
term emp: ctx;
term hyp (a: wff): ctx;
coercion hyp: wff > ctx;
term imp (a b: wff): wff;
infixr imp: $->$ prec 25;
term nd (g: ctx) (a: wff): wff;
infixl nd: $|-$ prec 0;
axiom id (a: wff): $ a $ > $ a $;
axiom mp (a b: wff): $ a $ > $ a -> b $ > $ b $;
theorem t (p q: wff): $ p $ > $ p -> q $ > $ q $;
`;

const lang = new SurfaceLanguage(parseSpec(THEORY).spec);

function read(text: string, holes = true): Term {
  const result = lang.parse(text, { holes, mode: "engine", sort: "wff" });

  if (!result.ok) {
    throw new Error(result.diagnostics.map((d) => d.message).join("; "));
  }

  return result.term;
}

/** The holes in a term, in order, as `name:sort` (named ones starred). */
function holesOf(term: Term): string[] {
  if (term.kind === "hole") {
    return [`${term.name}:${term.sort}${term.named ? "*" : ""}`];
  }

  return term.kind === "app" ? term.args.flatMap(holesOf) : [];
}

function ids(source: string): string[] {
  return parseSpec(source).diagnostics.map((d) => d.id);
}

describe("reading @hole and @unknown", () => {
  test("each sort keeps its hole token and prefix", () => {
    const { spec, diagnostics } = parseSpec(THEORY);

    expect(diagnostics).toEqual([]);
    expect(spec.sorts.get("wff")?.hole).toBe("_wff");
    expect(spec.sorts.get("wff")?.unknownPrefix).toBe("?");
    expect(spec.sorts.get("ctx")?.unknownPrefix).toBe("?G");
    // The engine's lines stay the engine's.
    expect(
      spec.sorts.get("wff")?.foreignAnnotations.map((a) => a.text.trim()),
    ).toEqual(["@hole _wff", "@unknown ?"]);
  });

  test("a sort without them has neither", () => {
    const { spec } = parseSpec("sort s;");

    expect(spec.sorts.get("s")?.hole).toBeNull();
    expect(spec.sorts.get("s")?.unknownPrefix).toBeNull();
  });

  test("an annotation names exactly one token, once per sort", () => {
    expect(ids("--| @hole\nsort s;")).toEqual(["hole_invalid"]);
    expect(ids("--| @unknown ? ?x\nsort s;")).toEqual(["unknown_invalid"]);
    expect(ids("--| @hole _a\n--| @hole _b\nsort s;")).toEqual([
      "hole_duplicate",
    ]);
    expect(ids("--| @unknown ?\n--| @unknown ?x\nsort s;")).toEqual([
      "unknown_duplicate",
    ]);
  });

  test("a prefix belongs to one sort, and so does a hole token", () => {
    expect(ids("--| @unknown ?\nsort s;\n--| @unknown ?\nsort t;")).toEqual([
      "unknown_prefix_shared",
    ]);
    expect(ids("--| @hole _\nsort s;\n--| @hole _\nsort t;")).toEqual([
      "hole_token_shared",
    ]);
  });

  test("no other token may start with a prefix", () => {
    // A term name, a notation token, and a longer `@vars` token all would
    // read as named unknowns.
    expect(ids("--| @unknown u_\nsort s;\nterm u_c: s;")).toEqual([
      "unknown_prefix_collision",
    ]);
    expect(
      ids(
        "--| @unknown ?\nsort s;\nterm neg (a: s): s;\nprefix neg: $?~$ prec 40;",
      ),
    ).toEqual(["unknown_prefix_collision"]);
    expect(ids("--| @unknown ?\n--| @vars ?x\nsort s;")).toEqual([
      "unknown_prefix_collision",
    ]);
    // The engine lets a `@vars` token equal the prefix; it names no unknown.
    expect(ids("--| @unknown v\n--| @vars v\nsort s;")).toEqual([]);
  });

  test("a hole token means nothing else", () => {
    expect(ids("--| @hole x\n--| @vars x\nsort s;")).toEqual([
      "hole_token_taken",
    ]);
    expect(ids("--| @hole c\nsort s;\nterm c: s;")).toEqual([
      "hole_token_taken",
    ]);
    // Inside another sort's prefix is taken too; equal to its own is not.
    expect(ids("--| @hole ?h\nsort s;\n--| @unknown ?\nsort t;")).toEqual([
      "hole_token_taken",
    ]);
    expect(ids("--| @hole ?\n--| @unknown ?\nsort s;")).toEqual([]);
  });

  test("a prefix the delimiters split reads nothing", () => {
    expect(ids("delimiter $ ( ) $;\n--| @unknown (?\nsort s;")).toEqual([
      "unknown_prefix_delimited",
    ]);
    // The engine has no surface delimiters, so only a warning: the theory
    // still compiles, and its unknowns read as engine text.
    const surface = parseSpec(
      "--| @syntax delimiter $ ~ $\n--| @unknown ?~\nsort s;\nterm neg (a: s): s;\nprefix neg: $~$ prec 40;",
    );

    expect(surface.diagnostics.map((d) => [d.id, d.severity])).toContainEqual(
      ["unknown_prefix_surface_delimited", "warning"],
    );
  });
});

describe("parsing holes", () => {
  test("hole tokens and named unknowns read at their sorts", () => {
    const term = read("?a -> _wff -> ?b2");

    expect(holesOf(term)).toEqual(["?a:wff*", "_wff:wff", "?b2:wff*"]);
  });

  test("the longest prefix decides the sort", () => {
    expect(holesOf(read("?Gamma |- ?a"))).toEqual(["?Gamma:ctx*", "?a:wff*"]);
    // A token that is itself a prefix names nothing, though a shorter
    // prefix starts it — as the engine reads `?G` beside `?`.
    expect(lang.parse("?G |- ?a", { holes: true, mode: "engine" }).ok).toBe(
      false,
    );
  });

  test("a hole coerces like any leaf of its sort", () => {
    const term = read("?p |- ?q");

    expect(term.kind === "app" && term.args[0]?.kind).toBe("app");
    expect(holesOf(term)).toEqual(["?p:wff*", "?q:wff*"]);
  });

  test("a prefix on its own names nothing", () => {
    const result = lang.parse("?", { holes: true, mode: "engine" });

    expect(result.ok).toBe(false);
  });

  test("without holes: true a hole is refused by name", () => {
    const result = lang.parse("?a -> p", { mode: "engine" });

    expect(result.ok).toBe(false);
    expect(result.diagnostics.map((d) => d.id)).toEqual(["hole_not_allowed"]);
  });

  test("a hole is never a binder, and never a variable", () => {
    const term = read("?a -> ?a");

    expect(holesOf(term)).toHaveLength(2);
    expect(JSON.stringify(term)).not.toContain('"kind":"variable"');
  });
});

describe("holes through printing and normal forms", () => {
  for (const text of ["?a -> _wff", "?Gx |- (?a -> ?b)", "_ctx |- _wff"]) {
    test(`${text} prints and reads back`, () => {
      const term = read(text);
      const printed = printTerm(lang, term, "engine");

      expect(termKey(lang, read(printed))).toBe(termKey(lang, term));
      expect(printTerm(lang, term)).toBe(printTerm(lang, read(printed)));
    });
  }

  test("a hole normalizes to itself, keyed apart from a variable", () => {
    const term = read("?a -> ?a");

    expect(holesOf(normalTerm(lang, term))).toEqual(["?a:wff*", "?a:wff*"]);

    const variable = lang.parse("a -> a", {
      mode: "engine",
      scope: new Map([["a", "wff"]]),
      sort: "wff",
    });

    expect(variable.ok && termKey(lang, variable.term)).not.toBe(
      termKey(lang, read("_wff -> _wff")),
    );
  });
});

describe("the Aufbau compiler solves the reprinted lines alike", () => {
  test("named unknowns take the same values", async () => {
    const compiler = await loadCompiler();
    const lines = [
      ["l1", "?a -> ?b", "id [#2]"],
      ["l2", "?b", "mp [#1, l1]"],
    ] as const;
    const proof = (spell: (text: string) => string) =>
      [
        "t",
        "---",
        ...lines.map(
          ([label, text, by]) => `${label}: $ ${spell(text)} $ by ${by}`,
        ),
        "",
      ].join("\n");
    const original = compiler.compile(
      THEORY,
      proof((text) => text),
    );
    const reprinted = compiler.compile(
      THEORY,
      proof((text) => printTerm(lang, read(text), "engine")),
    );
    const unknowns = (result: typeof original) =>
      (result as unknown as { unknowns?: unknown[] }).unknowns ?? [];

    expect(original.ok).toBe(true);
    expect(reprinted.ok).toBe(true);
    expect(unknowns(reprinted)).toEqual(unknowns(original));
    expect(unknowns(original)).toEqual([
      { name: "?a", partial: false, theorem: "t", value: "p" },
      { name: "?b", partial: false, theorem: "t", value: "q" },
    ]);
  });
});
