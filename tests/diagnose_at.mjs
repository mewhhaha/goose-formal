// Run the real diagnose -> diagnose_at -> record_diagnostic chain. Export
// the entry points and the runtime pointers without rewriting code.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const [file, index, caller, cg, cc, reporter] = process.argv.slice(2);
let body = expose(expose(readFileSync(file), Number(index)), Number(caller), 0, "y");
body = expose(expose(body, Number(cg), 0, "g"), Number(cc), 0, "c");
body = expose(body, Number(reporter), 0, "r");
for (const [global, name] of [[0, "s"], [3, "n"], [9, "e"], [11, "a"]]) body = expose(body, global, 3, name);
const module = new WebAssembly.Module(body), imports = {};
for (const { module: host, name } of WebAssembly.Module.imports(module)) {
  (imports[host] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
const { x, y, g, c, r, memory, s, n, e, a } = new WebAssembly.Instance(module, imports).exports;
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
function run(depth, message, token, frames = [], notes = 0, located = false, decl = -1n, failure = null) {
  bytes.fill(0x56, base);
  setup(0, 0, text, text.length);
  const buffer = setup(1, 4, initial, initial.length, 6144);
  const files = Buffer.alloc(located ? 130 : 65);
  if (located) {
    // The main diagnostic still uses file zero. The call site's
    // path and first byte belong to a separate file.
    const { path = 0, size = 3, from = 0 } = located;
    [path, size, from].forEach((value, i) => files.writeBigInt64LE(BigInt(value), 65 + 8 * i));
  }
  setup(2, 8, files, files.length / 65);
  const tokens = Buffer.alloc(3 * 32);
  for (const [i, source, start, end] of [[0, 0, 5, 7], [1, 255, 13, 14], [2, 0xffff, -0x80000000, -7]]) {
    tokens.writeUInt16LE(source, 32 * i + 28);
    tokens.writeInt32LE(start, 32 * i + 8);
    tokens.writeInt32LE(end, 32 * i + 12);
  }
  if (located) {
    tokens.writeUInt16LE(1, 32 + 28);
    tokens.writeInt32LE(located.start ?? 7, 32 + 8);
    tokens.writeInt32LE(8, 32 + 12);
  }
  if (failure?.ident) {
    tokens[30] = failure.kind ?? 1;
    if (failure.span) {
      tokens.writeInt32LE(failure.span[0], 8);
      tokens.writeInt32LE(failure.span[1], 12);
    }
  }
  setup(3, 12, tokens, 3);
  if (failure) {
    const nodes = Buffer.alloc(3 * 64, 0x7f);
    [0, 2, failure.last].forEach((value, i) => nodes.writeInt32LE(value, 64 * i + 20));
    if (failure.ident) nodes.writeInt32LE(failure.ident, 64 * Number(decl) + 16);
    if (failure.value) nodes.writeInt32LE(43, 64 * Number(decl) + 16);
    setup(6, 16, nodes, 3);
  }
  const dest = setup(4, 52, Buffer.alloc(0), 0, 64);
  const stack = Buffer.alloc(frames.length * 16);
  frames.forEach((value, i) => {
    const older = BigInt(i + 1) < depth;
    stack.writeBigInt64LE(older ? failure?.earlier ?? decl : decl, i * 16);
    stack.writeBigInt64LE(BigInt(value), i * 16 + 8);
  });
  setup(5, 217, stack, frames.length);
  bytes.writeBigInt64LE(depth, p + 221);
  message.copy(bytes, argument);
  const known = failure?.ident && (failure.kind ?? 1) === 1 && failure.last === 0;
  const [beginName, endName] = failure?.span ?? [5, 7];
  const label = known ? "`" + text.subarray(beginName, endName).toString() + "`" : failure?.value ? "function value" : "declaration";
  const relation = [5, 7].includes(failure?.ident) ? " referenced at " : " called from ";
  const note = "\n  note: while instantiating " + label + relation + (located ? located.expect ?? "abc:2:4" : "<source>");
  const full = Buffer.concat([message, Buffer.from(note.repeat(notes))]);
  // Row 2 reaches the recorder with an unsigned u16 and two signed
  // i32 fields. Its source is outside the file table, so no scan runs.
  const position = token === undefined || token === 0n ? [0n, 5n, 7n, 2n, 2n]
    : token === 2n ? [65535n, -2147483648n, -7n, 1n, 1n] : [0n, 0n, 0n, 1n, 1n];
  const row = [...position, BigInt(initial.length), BigInt(full.length), 1n];
  const receiver = base + 61000;
  if (failure?.fn === r) {
    // All the unmentioned bytes in this caller-owned record must survive.
    assert(argument + message.length < receiver);
    bytes[receiver + 97] = Number(!!failure.parallel);
    bytes[receiver + 98] = Number(failure.wasFailed);
  }
  const expected = Buffer.from(bytes);
  if (failure?.parallel) {
    expected[receiver + 98] = 1;
    r(p, receiver, failure.node, slice(argument, message.length));
    assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
    assert(bytes.equals(expected), "parallel branch changed memory outside failed");
    runs++;
    return;
  }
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
    if (failure?.fn === r) r(p, receiver, failure.node, view);
    else if (failure) failure.fn(p, failure.node, view);
    else if (token === undefined) x(p, 0n, 5n, 7n, view);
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
// The position selected by diagnose drives both positive-depth branches.
// Check the signed end survives a copy and that both failed bounds
// supply zeros even while the note formatter reads another token.
run(1n, binary, 2n, [2]);
run(1n, binary, 2n, [1], 1);
for (const token of [-1n, 3n]) {
  run(1n, binary, token, [-1]);
  run(1n, binary, token, [1], 1, true);
}
// Skip newer sites before recording the note from frame zero.
// The last active frame is read first. Skips do not consume the limit.
run(2n, binary, undefined, [1, 0], 1, true);
run(5n, binary, -1n, [1, -2, 4, -1, 3], 1, true);
run(10n, Buffer.alloc(4097, 0x7f), 0n, [1, -1, 0, 3, 0, 4, 0, 0, 0, 0, 2], 1);
run(12n, Buffer.alloc(0), 2n, [1, 2, -1, 3, 2, 2, 2, 2, 2, 2, 2, 2], 1);
// The line walk starts at the file's first byte and stops before the
// token. A final newline advances to the first column of the next line.
run(1n, binary, undefined, [1], 1, { path: 4, from: 4, start: 8, expect: "def:2:1" });
run(3n, binary, 0n, [1, -1, 0], 1, { path: 4, from: 4, start: 7, expect: "def:1:4" });
run(2n, binary, 3n, [1, -1], 1, { path: 8, size: 0, from: 3, start: 3, expect: ":1:1" });
// Every older frame has the most recent call token. One note consumes
// a single slot of the budget no matter how long the duplicate run.
run(2n, binary, 0n, [1, 1], 1, true);
run(10n, binary, 0n, Array(10).fill(1), 1);
// Multiple emissions and the eight-note limit are runtime controls.
run(6n, binary, 0n, [2, 1, 1, -1, 4, 0], 2);
run(10n, binary, 0n, [1, 2, 1, 2, 1, 2, 1, 2, 1, 2], 8);
// cg_fail and cc_fail first select a signed token from p.nodes.
// The two signed checks on the node and token are independent.
for (const fn of [g, c]) {
  for (const [node, last, token] of [
    [0n, -1, 0n], [1n, 123, 2n], [2n, -2147483648, -2147483648n],
    [2n, 3, 3n], [2n, 2147483647, 2147483647n], [2n, -1, -1n],
    [3n, 0, -1n], [-1n, 0, -1n], [1n << 32n, 0, -1n], [-(1n << 63n), 0, -1n],
  ]) {
    const failure = { fn, node, last };
    run(0n, binary, token, [], 0, false, -1n, failure);
    run(-1n, Buffer.alloc(0), token, [], 0, false, -1n, failure);
    run(3n, binary, token, [token, -1, 3], 0, false, -1n, failure);
    run(2n, binary, token, [1, -1], 1, true, -1n, failure);
    // A function value has a fixed spelling, even if the token
    // stored beside its kind is invalid or names the main diagnostic.
    run(3n, binary, token, [1, -1, 3], 1, true, 2n, { ...failure, value: true });
    run(1n, binary, token, [1], 1, false, 0n, { ...failure, value: true });
    // Capacity equals three. Equality and a large positive declaration
    // must use the unnamed fallback on the very same node table.
    run(2n, binary, token, [1, -1], 1, true, 3n, failure);
    run(1n, binary, token, [1], 1, false, (1n << 63n) - 1n, failure);
  }
}
// cg_body_fail tests f.parallel before looking at the node number.
// A stale failure flag must not skip the call in the serial branch.
for (const wasFailed of [false, true]) {
  for (const [node, token] of [[0n, 0n], [1n, 2n], [-1n, -1n], [3n, -1n]]) {
    const failure = { fn: r, node, last: 0, wasFailed };
    run(0n, binary, token, [], 0, false, -1n, failure);
    run(3n, binary, token, [1, -1, 3], 1, true, 3n, failure);
    run(1n, binary, token, [1], 0, true, -1n, { ...failure, parallel: true });
    run(1n, binary, token, [1], 1, true, 1n, { ...failure, value: true });
  }
}
// Token zero is an identifier with a nonzero starting byte. Its spelling
// is unrelated to the position of the call site in the second file.
for (const fn of [g, c, r]) {
  for (const ident of [3, 5, 7]) {
    const failure = { fn, ident, node: 1n, last: 0, wasFailed: false };
    run(1n, binary, 2n, [1], 1, true, 0n, failure);
    run(3n, Buffer.alloc(0), 2n, [1, -1, 3], 1, false, 0n, failure);
    for (const span of [[0, 0], [8, 8], [0, 8], [2, 5], [1, 2]]) {
      run(1n, binary, 2n, [1], 1, true, 0n, { ...failure, span });
    }
    // A lower frame with a different declaration must not produce a
    // second label on any serial entry. An extra frame is inactive.
    for (const n of [2, 3, 8, 17]) {
      const frames = [...Array(n).fill(1), 0];
      run(BigInt(n), binary, 2n, frames, 1, true, 0n, { ...failure, earlier: -1n });
      run(BigInt(n), binary, 2n, frames, 1, false, 0n, { ...failure, earlier: 2n, kind: 2 });
    }
    // A non-identifier skips token_text, even if its byte span is unusable.
    run(1n, binary, 2n, [1], 1, true, 0n, { ...failure, kind: 2, span: [-1, 0x7fffffff] });
    // Replacing an identifier by a different kind (or an out-of-range
    // token) leaves the type-specific connector in place.
    for (const [last, kind] of [[-1, 1], [-0x80000000, 1], [3, 1], [0x7fffffff, 1], [0, 0], [0, 2], [0, 255]]) {
      run(1n, binary, 2n, [1], 1, true, 2n, { ...failure, last, kind });
    }
  }
}
console.log("diagnose_at matched", runs, "calls, including positive-depth controls");
