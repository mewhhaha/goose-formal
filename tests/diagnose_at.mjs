// Run the real diagnose -> diagnose_at -> record_diagnostic chain. Export
// the two entry points and the runtime pointers without rewriting code.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const [file, index, caller] = process.argv.slice(2);
let body = expose(expose(readFileSync(file), Number(index)), Number(caller), 0, "y");
for (const [global, name] of [[0, "s"], [3, "n"], [9, "e"], [11, "a"]]) body = expose(body, global, 3, name);
const module = new WebAssembly.Module(body), imports = {};
for (const { module: host, name } of WebAssembly.Module.imports(module)) {
  (imports[host] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
const { x, y, memory, s, n, e, a } = new WebAssembly.Instance(module, imports).exports;
const frame = s.value, channel = n.value;
const edge = i => new DataView(memory.buffer).getUint32(e.value + 4 * i, true);
const low = edge(channel), high = edge(channel + 1);
assert(frame + 232 <= low && high - low > 8192);
memory.grow(Math.max(0, Math.ceil(high / 65536) - memory.buffer.byteLength / 65536));
const base = memory.grow(1) * 65536, bytes = Buffer.from(memory.buffer);
const p = base + 13, text = Buffer.from("abc\ndef\n"), initial = Buffer.from([8, 29, 0, 7]);
const slice = (ptr, length) => BigInt(length) << 32n | BigInt(ptr);
const argument = base + 55000;
function setup(at, field, contents, count, spare = 0) {
  const header = p + 512 + at * 32, data = base + 4096 + at * 8192;
  const end = data + contents.length + spare;
  bytes.writeUInt32LE(header, p + field);
  bytes.fill(0, header, header + 24);
  [data, count, end].forEach((value, i) => bytes.writeUInt32LE(value, header + i * 4));
  contents.copy(bytes, data);
  [data + contents.length, 0, data].forEach((value, i) => bytes.writeUInt32LE(value, end + i * 4));
  return { header, data, end };
}
let runs = 0;
function run(depth, message, token, frames = [], notes = 0, located = false, decl = -1n) {
  bytes.fill(0x56, base);
  setup(0, 0, text, text.length);
  const buffer = setup(1, 4, initial, initial.length, 6144);
  const file = Buffer.alloc(65);
  if (located) file.writeBigInt64LE(3n, 8);  // path is text[0..3]
  setup(2, 8, file, 1);
  const tokens = Buffer.alloc(3 * 32);
  for (const [i, source, start, end] of [[0, 0, 5, 7], [1, 255, 13, 14], [2, 0xffff, -0x80000000, -7]]) {
    tokens.writeUInt16LE(source, 32 * i + 28);
    tokens.writeInt32LE(start, 32 * i + 8);
    tokens.writeInt32LE(end, 32 * i + 12);
  }
  if (located) {
    tokens.writeUInt16LE(0, 32 + 28);
    tokens.writeInt32LE(7, 32 + 8);
    tokens.writeInt32LE(8, 32 + 12);
  }
  setup(3, 12, tokens, 3);
  const dest = setup(4, 52, Buffer.alloc(0), 0, 64);
  const stack = Buffer.alloc(frames.length * 16);
  frames.forEach((value, i) => {
    stack.writeBigInt64LE(decl, i * 16);
    stack.writeBigInt64LE(BigInt(value), i * 16 + 8);
  });
  setup(5, 217, stack, frames.length);
  bytes.writeBigInt64LE(depth, p + 221);
  message.copy(bytes, argument);
  const note = "\n  note: while instantiating declaration called from " + (located ? "abc:2:4" : "<source>");
  const full = Buffer.concat([message, Buffer.from(note.repeat(notes))]);
  // Row 2 reaches the recorder with an unsigned u16 and two signed
  // i32 fields. Its source is outside the file table, so no scan runs.
  const position = token === undefined || token === 0n ? [0n, 5n, 7n, 2n, 2n]
    : token === 2n ? [65535n, -2147483648n, -7n, 1n, 1n] : [0n, 0n, 0n, 1n, 1n];
  const row = [...position, BigInt(initial.length), BigInt(full.length), 1n];
  const expected = Buffer.from(bytes);
  const next = initial.length + full.length;
  full.copy(expected, buffer.data + initial.length);
  row.forEach((v, i) => expected.writeBigInt64LE(v, dest.data + i * 8));
  for (const [table, size, count] of [[buffer, next, next], [dest, 64, 1]]) {
    expected.writeUInt32LE(table.data + size, table.end);
    expected.writeUInt32LE(count, table.header + 4);
  }
  // With no more room for rows, the duplicate must return early.
  for (let i = 0; i < 2; i++) {
    const view = slice(argument, message.length);
    if (token === undefined) x(p, 0n, 5n, 7n, view);
    else y(p, token, view);
    assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
    assert.equal(bytes.readUInt32LE(high - 16), low + full.length);
    assert(bytes.subarray(low, low + full.length).equals(full));
    for (const [begin, end] of [[0, frame], [frame + 232, low], [low + full.length, high - 16], [high, bytes.length]]) {
      assert(bytes.subarray(begin, end).equals(expected.subarray(begin, end)), "changed memory");
    }
    runs++;
  }
}
const binary = Buffer.from([0, 255, 73, 21, 0]);
for (const depth of [0n, -1n, -(1n << 63n)]) {
  for (const message of [binary, Buffer.alloc(0), Buffer.alloc(4097, 0x7f)]) {
    for (const token of [undefined, 0n, 2n, -1n, 3n]) run(depth, message, token);
  }
}
// A positive depth need not emit a note. Leave an observable site
// outside the active prefix and check signed token boundaries.
for (const token of [undefined, 0n]) {
  run(1n, binary, token, [0, 1]);
  run(6n, Buffer.alloc(0), token, [0, 3, -(1n << 63n), -1, (1n << 63n) - 1n, 0, 2]);
  run(10n, Buffer.alloc(4097, 0x7f), token, [0, -2, 0, 0, -1, 3, 5, 0, 0, 0]);
}
// One emitted note, using the negative-declaration fallback. The
// second case differs from the main diagnostic in the start alone.
run(1n, binary, undefined, [1], 1);
run(1n, binary, undefined, [1], 1, true);
run(1n, Buffer.alloc(0), undefined, [1], 1, true, -(1n << 63n));
run(1n, Buffer.alloc(4097, 0x7f), 0n, [1], 1, false, -2n);
// Repetition, multiple active frames and the eight-note limit remain
// runtime controls outside the single-note theorem.
run(2n, binary, 0n, [1, 1], 1, true);
run(6n, binary, 0n, [2, 1, 1, -1, 4, 0], 2);
run(10n, binary, 0n, [1, 2, 1, 2, 1, 2, 1, 2, 1, 2], 8);
console.log("diagnose_at matched", runs, "calls, including positive-depth controls");
