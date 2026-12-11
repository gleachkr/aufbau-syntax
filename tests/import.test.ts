import { describe, expect, test } from "bun:test";
import { loadCompiler } from "@aufbau/compiler";
import { parseSpec, parseStatements } from "../src/index";

function ids(source: string): string[] {
  return parseSpec(source).diagnostics.map((one) => one.id);
}

function paths(source: string): string[] {
  return parseSpec(source).spec.imports.map((one) => one.path);
}

describe("import statements", () => {
  test("are listed in order, as written, repeats included", () => {
    const source = `import "b.mm0";
provable sort wff;
import "/lib/a b.mm0" ;
import "b.mm0";
`;

    expect(ids(source)).toEqual([]);
    expect(paths(source)).toEqual(["b.mm0", "/lib/a b.mm0", "b.mm0"]);
    expect(parseStatements(source).statements.map((one) => one.kind)).toEqual(
      ["import", "sort", "import", "import"],
    );
  });

  test("carry the spans a join and a diagnostic need", () => {
    const source = `provable sort wff;
--| @syntax display drop-outer-parens
import  "base.mm0" ;
sort nat;
`;
    const { spec, diagnostics } = parseSpec(source);
    const at = (span: { start: number; end: number }) =>
      source.slice(span.start, span.end);
    const [found] = spec.imports;

    expect(diagnostics).toEqual([]);
    expect(found && at(found.pathSpan)).toBe('"base.mm0"');
    // The annotation is the importing file's own, so a join leaves it.
    expect(found && at(found.importSpan)).toBe('import  "base.mm0" ;');
    expect(spec.display.dropOuterParens).toBe(true);
  });

  test("a file name may hold what MM0 reads as something else", () => {
    const source = 'import "a--b;$c.mm0"; -- import "no.mm0";\nsort nat;';

    expect(ids(source)).toEqual([]);
    expect(paths(source)).toEqual(["a--b;$c.mm0"]);
  });

  test("a term may still be named import", () => {
    const source = `provable sort wff;
term import: wff;
axiom a: $ import $;
`;

    expect(ids(source)).toEqual([]);
    expect(paths(source)).toEqual([]);
  });

  test("what an import declares is undeclared until the files are joined", () => {
    expect(ids('import "base.mm0";\nterm f: wff;\n')).toEqual([
      "unknown_sort",
    ]);
  });

  test("a malformed one is reported, and the statements after it read", () => {
    for (const bad of ["import base;", "import;", 'import "a" "b";']) {
      const { spec, diagnostics } = parseSpec(`${bad}\nsort nat;\n`);

      expect(
        diagnostics.map((one) => one.id),
        bad,
      ).toContain("expected_token");
      expect(spec.imports, bad).toEqual([]);
      expect([...spec.sorts.keys()], bad).toEqual(["nat"]);
    }

    expect(ids('import "a.mm0;\nsort nat;\n')[0]).toBe(
      "lex_unterminated_string",
    );
  });

  test("a quote anywhere else is one stray character", () => {
    const { spec, diagnostics } = parseSpec(`sort" nat;
sort int;
`);

    expect(diagnostics.map((one) => one.id)).toEqual([
      "lex_unexpected_character",
    ]);
    expect([...spec.sorts.keys()]).toEqual(["nat", "int"]);
  });

  test("a join at these spans is the engine's own", async () => {
    const wasmBytes = await Bun.file(
      new URL(
        "../node_modules/@aufbau/compiler/compiler.wasm",
        import.meta.url,
      ),
    ).arrayBuffer();
    const compiler = await loadCompiler({ wasmBytes });
    const files = new Map([
      ["/base.mm0", "delimiter $ ( ) $;\nprovable sort wff;\n"],
      [
        "/imp.mm0",
        'import "base.mm0";\nterm im (a b: wff): wff;\ninfixr im: $->$ prec 25;\n',
      ],
      [
        "/main.mm0",
        '-- import "no.mm0";\nimport "imp.mm0"; import "base.mm0";\naxiom k (a b: wff): $ a -> b -> a $;\n',
      ],
    ]);
    const joined = new Set<string>();

    const join = (path: string): string => {
      joined.add(path);
      const source = files.get(path) ?? "";
      let out = "";
      let from = 0;

      for (const one of parseStatements(source).statements) {
        if (one.kind !== "import") continue;
        const target = `/${one.path}`;

        out += source.slice(from, one.importSpan.start);
        if (!joined.has(target)) out += join(target);
        from = one.importSpan.end;
      }

      return out + source.slice(from);
    };

    const text = join("/main.mm0");
    const apart = compiler.compileFiles({
      files: [...files].map(([path, text]) => ({ path, text })),
      root: "/main.mm0",
    });

    expect(ids(text)).toEqual([]);
    expect(apart.mmbBytes?.length).toBeGreaterThan(0);
    expect(compiler.compile(text, "").mmbBytes).toEqual(
      apart.mmbBytes as Uint8Array,
    );
  });
});
