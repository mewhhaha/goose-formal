// Assemble bodies whose only exposed closing brace is at the end.
// Truncate them without shortening the backing array to test lookahead.
import assert from "node:assert/strict";

export function skipBody(call, memory) {
  const page = memory.grow(1) * 65536;
  const bytes = Buffer.from(memory.buffer, page, 65536);
  const program = 13, header = 509, data = 991;
  bytes.fill(0xa6);
  bytes.writeUInt32LE(page + header, program);
  bytes.fill(0, header, header + 24);
  bytes.writeUInt32LE(page + data, header);
  let count = 0;
  function load(text) {
    const source = Buffer.from(text, "latin1");
    source.copy(bytes, data);
    bytes.writeUInt32LE(source.length, header + 4);
    return Buffer.from(bytes);
  }
  function expect(start, end, result) {
    const answer = call(page + program, BigInt(start), BigInt(end));
    assert.equal(answer, BigInt(result), `lex_skip_body(${start}, ${end})`);
    ++count;
  }

  const fragments = [
    "", "\x00\xff", "{{}}", "\r\n", "// }\r\n", "// {\n", "/* } */",
    "/* /* { */ } */", "/*\r\n */", "/* /**/ /* // */ */",
    '"}"', "'}'", "'\\'}'", '"\\"}"', '"\\\\}"', '"\\\n}"', '"""a"}\n}""b"""',
  ];
  for (const first of fragments) {
    for (const second of fragments) {
      const prefix = "}{/*";
      const body = first + " " + second;
      const last = prefix.length + body.length;
      const text = prefix + body + "}}!";
      const before = load(text);
      for (let end = prefix.length; end <= text.length; ++end) {
        expect(prefix.length, end, end > last ? last : -1);
      }
      expect(0, text.length, 0);
      assert(bytes.equals(before));
    }
  }

  for (const text of ["{", "/* }", "/* /* */ }", "// }", "\r}", "/*\r*/}", '"a\n"}',
                      "'}", '"\\', '"""a}""', "/*/"]) {
    const before = load(text);
    expect(0, text.length, -1);
    assert(bytes.equals(before));
  }
  for (const n of [1, 7, 64, 1024]) {
    const body = "{".repeat(n) + "/*".repeat(n) + "}" + "*/".repeat(n) + "}".repeat(n);
    const before = load(body + "}");
    expect(0, body.length, -1);
    expect(0, body.length + 1, body.length);
    assert(bytes.equals(before));
  }
  const before = load("abc");
  for (const [i, end] of [[0, 4], [3, 4], [-1, 0]]) {
    assert.throws(() => call(page + program, BigInt(i), BigInt(end)), /unexpected import call abort/);
  }
  assert(bytes.equals(before));
  console.log("Checked", count, "body boundaries and three required aborts");
}
