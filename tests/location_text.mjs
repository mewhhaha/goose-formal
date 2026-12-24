// Write source locations with the compiled function and compare all of memory.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(0);
const [index, start] = [Number(process.argv[2]), Number(process.argv[3])];
const changes = JSON.parse(process.argv[4]);
const min = -(1n << 63n), max = -min - 1n;

function wanted({ text, files, tokens }, token) {
  if (token < 0n || token >= BigInt(tokens.length)) return Buffer.from("<unknown>");
  const [at, file] = tokens[Number(token)];
  if (file >= files.length) return Buffer.from("<source>");
  const [path, length, first] = files[file];
  const lines = text.subarray(first, at).toString("latin1").split("\n");
  return Buffer.concat([text.subarray(path, path + length), Buffer.from(`:${lines.length}:${lines.at(-1).length + 1}`)]);
}

function writer(bytes) {
  const mod = new WebAssembly.Module(
    expose(expose(expose(expose(bytes, index), 0, 3, "s"), 10, 3, "l"), 11, 3, "a"));
  const imports = {};
  for (const {module, name} of WebAssembly.Module.imports(mod)) {
    (imports[module] ??= {})[name] = () => { throw Error("unexpected import " + name); };
  }
  const { x: write, memory, s, l, a } = new WebAssembly.Instance(mod, imports).exports;
  const page = memory.grow(1) * 65536;
  const sp = page + 128, record = page + 256, headers = record + 384, output = headers + 72;
  const tables = output + 24;
  const mem = Buffer.from(memory.buffer), expected = Buffer.alloc(mem.length);
  s.value = sp;
  l.value = sp + 72;
  assert.equal(a.value, 0);

  return (program, token, prefix) => {
    const bytes = wanted(program, token);
    const rows = tables + program.text.length, words = rows + 65 * program.files.length;
    const data = words + 32 * program.tokens.length + 5, dst = data + prefix;
    const pool = dst + program.text.length + 160, end = dst + bytes.length;
    mem.fill(0xa5, page);
    program.text.copy(mem, tables);
    [[0, tables, program.text.length], [8, rows, program.files.length], [12, words, program.tokens.length]]
      .forEach(([field, address, count], i) => {
        const header = headers + 24 * i;
        mem.fill(0, header, header + 24);
        mem.writeUInt32LE(address, header);
        mem.writeUInt32LE(count, header + 4);
        mem.writeUInt32LE(header, record + field);
      });
    program.files.forEach((file, i) => file.forEach((x, j) => mem.writeBigInt64LE(BigInt(x), rows + 65 * i + 8 * j)));
    program.tokens.forEach(([at, file], i) => {
      mem.writeInt32LE(at, words + 32 * i + 8);
      mem.writeUInt16LE(file, words + 32 * i + 28);
    });
    mem.fill(0, output, output + 24);
    mem.writeUInt32LE(data, output);
    mem.writeUInt32LE(prefix, output + 4);
    mem.writeUInt32LE(pool, output + 8);
    mem.writeUInt32LE(dst, pool);
    mem.writeUInt32LE(data, pool + 8);
    for (let i = 0; i < prefix; ++i) mem[data + i] = 17 + 53 * i;
    mem.copy(expected);
    expected.set(bytes, dst);
    expected.writeUInt32LE(end, pool);
    expected.writeUInt32LE(end - data, output + 4);
    assert.equal(write(record, token, output), undefined);
    assert.equal(memory.buffer, mem.buffer);
    assert.equal(s.value, sp);
    // The contents of the released frame are outside this output check.
    assert(mem.subarray(0, sp - 128).equals(expected.subarray(0, sp - 128)));
    assert(mem.subarray(sp + 72).equals(expected.subarray(sp + 72)));
  };
}

const text = Buffer.from("a.goose" + "one\n\n  two\nx\xff\n" + "dir/b" + "\n" + "z".repeat(120), "latin1");
const first = 7, second = text.indexOf("\nzz");
const files = [[0, 7, first], [text.indexOf("dir"), 5, second], [0, 0, 0], [0, text.length, text.length]];
const tokens = [];
for (let at = first; at < second; ++at) tokens.push([at, 0]);
tokens.push([second, 1], [second + 1, 1], [second + 100, 1], [text.length, 1], [text.length, 2], [text.length, 3], [0, 4], [-1, 65535]);
const programs = [{ text, files, tokens }, { text: Buffer.alloc(0), files: [], tokens: [[0, 0]] }];
const cases = [];
for (const program of programs) {
  const count = BigInt(program.tokens.length);
  for (const token of [min, -1n, ...program.tokens.keys(), count, max].map(BigInt)) {
    for (const prefix of [0, 17]) cases.push([program, token, prefix]);
  }
}
const run = writer(raw);
for (const item of cases) run(...item);
console.log("format_token_location matched", cases.length, "locations");

for (const [label, offset, bytes] of changes) {
  const alternate = Buffer.from(raw);
  alternate.set(Buffer.from(bytes, "hex"), start + offset);
  const other = writer(alternate);
  assert(cases.some((item) => { try { other(...item); return false; } catch { return true; } }), label);
}
console.log("Observed", changes.length, "changed bodies");
