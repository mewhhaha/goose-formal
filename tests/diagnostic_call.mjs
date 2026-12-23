// Run the optimized body of diagnose with a recorder in place of
// diagnose_at. The body keeps its own instructions. Only the fixed-width
// indices of its direct calls are renumbered for this small module.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const [callee, resolver] = process.argv.slice(2).map(Number);
const cases = JSON.parse(readFileSync(0));
const i32 = 0x7f, i64 = 0x7e;
const word = index => [index & 127 | 128, index >> 7];
const section = (id, bytes) => {
  const size = [];
  for (let n = bytes.length; ; n >>= 7) {
    size.push(n > 127 ? n & 127 | 128 : n);
    if (n < 128) break;
  }
  return [id, ...size, ...bytes];
};

// Imports: 0 the callee, 1 the resolver, 2 the segmented lookup, 3 an abort.
function relink(body) {
  const code = [...body];
  for (let i = 0; i + 2 < code.length; i++) {
    if (code[i] !== 0x10 || !(code[i + 1] & 128) || code[i + 2] & 128) continue;
    const index = code[i + 1] & 127 | code[i + 2] << 7;
    const target = { [callee]: 0, [callee - 1]: 3, [resolver]: 1, [resolver + 2]: 2 }[index] ?? 3;
    // The other callees take one i32. A changed diagnose_at index is not run.
    code.splice(i + 1, 2, ...word(target));
    i += 2;
  }
  return code;
}

function build(body) {
  const code = [2, 4, i32, 2, i64, ...relink(body)];
  const size = [code.length & 127 | 128, code.length >> 7];
  const type = (params, results) => [0x60, params.length, ...params, results.length, ...results];
  const names = ["d", "r", "v", "a"];
  const global = value => [i32, 1, 0x41, ...value, 0x0b];
  // Global 0 starts at 1024 and global 10 at 65536.
  const globals = Array.from({ length: 11 }, (_, i) =>
    global(i === 0 ? [0x80, 8] : i === 10 ? [0x80, 0x80, 4] : [0]));
  return Uint8Array.from([
    0, 97, 115, 109, 1, 0, 0, 0,
    ...section(1, [5, ...type([i32, i64, i64, i64, i64], []), ...type([i32, i32], [i32]),
                   ...type([i32, i32], [i64]), ...type([i32], []), ...type([i32, i64, i64], [])]),
    ...section(2, [4, ...names.flatMap((name, i) => [1, 109, 1, name.charCodeAt(0), 0, i])]),
    ...section(3, [1, 4]),
    ...section(5, [1, 0, 1]),
    ...section(6, [11, ...globals.flat()]),
    ...section(7, [3, 1, 120, 0, 4, 1, 115, 3, 0, 1, 109, 2, 0]),
    ...section(10, [1, ...size, ...code]),
  ]);
}

const program = 2048, header = 4096, data = 8192, message = 0x1234500000678n;
const rows = [[3, 5, 0], [-1, -2147483648, 65535], [2147483647, 9, 32768], [77, 78, 258]];

function run(body, token, count) {
  const calls = [];
  let stack;
  const instance = new WebAssembly.Instance(new WebAssembly.Module(build(body)), { m: {
    d: (...args) => { calls.push(args); stack = instance.exports.s.value; },
    r: address => address,
    v: () => { throw Error("segmented table"); },
    a: () => { throw Error("abort"); },
  } });
  const { x, s, m } = instance.exports;
  const bytes = new DataView(m.buffer);
  new Uint8Array(m.buffer).fill(0x56, 1024);
  bytes.setUint32(program + 12, header, true);
  bytes.setUint32(header, data, true);
  bytes.setUint32(header + 4, count, true);
  bytes.setUint32(header + 20, 0, true);
  rows.forEach(([start, end, source], i) => {
    bytes.setInt32(data + 32 * i + 8, start, true);
    bytes.setInt32(data + 32 * i + 12, end, true);
    bytes.setUint16(data + 32 * i + 28, source, true);
  });
  const before = Buffer.from(m.buffer.slice(1056));
  x(program, token, message);
  assert.equal(s.value, 1024, "stack pointer");
  assert.equal(stack, 1056, "frame during the call");
  assert(before.equals(Buffer.from(m.buffer, 1056)), "memory outside the frame");
  assert.equal(calls.length, 1, "one call");
  return calls[0];
}

function checkAll(body) {
  let count = 0;
  const min = -(1n << 63n), max = (1n << 63n) - 1n;
  for (const n of [0, 1, rows.length]) {
    for (const token of [min, -(1n << 32n), -1n, 0n, 1n, 2n, 3n, 4n, -(1n << 31n), (1n << 31n) - 1n, 1n << 31n, 1n << 32n, (1n << 32n) + 1n, max]) {
      const hit = token >= 0n && token < BigInt(n);
      const [start, end, source] = hit ? rows[Number(token)].map(BigInt) : [0n, 0n, 0n];
      assert.deepEqual(run(body, token, n), [program, source, start, end, message], `token ${token} of ${n}`);
      count++;
    }
  }
  return count;
}

const [[, original], ...changed] = cases;
console.log("diagnose runtime:", checkAll(original), "calls with the expected arguments");
for (const [label, body] of changed) {
  // Every changed body is valid Wasm and passes some other arguments,
  // calls another function or loses the stack pointer.
  assert(WebAssembly.validate(build(body)) || label.startsWith("callee"), label);
  if (!label.startsWith("callee")) assert.throws(() => checkAll(body), undefined, label);
}
console.log("diagnose runtime: observed", changed.filter(([label]) => !label.startsWith("callee")).length, "changed bodies");
