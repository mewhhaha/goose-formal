// Confirm the complete node payload, saved index and memory outside the
// writes for each wrapper in the pinned compiler. All offsets are bytes.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const indices = JSON.parse(process.argv[3]);
let code = expose(readFileSync(process.argv[2]), 0, 3, "s");
code = expose(code, 10, 3, "l");
const exports = new Map();
for (const [name, id] of Object.entries(indices)) {
  const key = String.fromCharCode(65 + exports.size);
  code = expose(code, id, 0, key);
  exports.set(name, key);
}
const module = new WebAssembly.Module(code);
const imports = {};
for (const {module: namespace, name} of WebAssembly.Module.imports(module)) {
  (imports[namespace] ??= {})[name] = () => { throw Error(name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
const start = api.memory.grow(1) * 65536;
const frame = 60000, header = 8192, data = 9216;
api.l.value = start + 65536;

function node(kind, token, {integer = 0n, flags = 0n, left = -1, right = -1,
                            type = -1, symbol = -1, aux = -1} = {}) {
  const bytes = Buffer.alloc(64, 255);
  bytes.writeBigInt64LE(integer, 0);
  bytes.writeBigInt64LE(flags, 8);
  for (const [offset, value] of [[16, kind], [20, token], [36, left], [40, right],
                                 [48, type], [52, symbol], [60, aux]]) {
    bytes.writeInt32LE(value, offset);
  }
  return bytes;
}

let count = 0;
for (const i of [0, 3]) {
  function check(name, args, nodes, result = i) {
    const page = Buffer.from(api.memory.buffer, start, frame);
    page.fill(0);
    api.s.value = start + frame;
    const cursor = data + 64 * i, pool = cursor + 64 * nodes.length;
    page.writeUInt32LE(start + header, 16);
    page.writeUInt32LE(start + data, header);
    page.writeUInt32LE(i, header + 4);
    page.writeUInt32LE(start + pool, header + 8);
    page.writeUInt32LE(start + cursor, pool);
    page.writeUInt32LE(start + data, pool + 8);
    for (let j = data; j < pool; ++j) page[j] = (j * 13 + 19) & 255;
    // coro_frame_field reads the name token from symbols[0].
    page.writeUInt32LE(start + 4096, 48);
    page.writeUInt32LE(start + 5120, 4096);
    page.writeUInt32LE(1, 4100);
    page.writeBigInt64LE(47n, 5120);

    const expected = Buffer.from(page);
    expected.writeUInt32LE(i + nodes.length, header + 4);
    expected.writeUInt32LE(start + pool, pool);
    expected.set(Buffer.concat(nodes), cursor);
    assert.equal(api[exports.get(name)](start, ...args), BigInt(result), name);
    assert.equal(api.s.value, start + frame, name);
    assert.ok(page.equals(expected), name + " changed unexpected bytes");
    count++;
  }

  const flags = 1n << 34n;
  const binary = node(19, 51, {integer: 22n, left: 3, right: 4});
  check("operation_ident", [51n], [node(17, 51)]);
  check("operation_type", [3n, 51n], [node(38, 51, {type: 3})]);
  check("operation_integer", [-7n, 51n], [node(12, 51, {integer: -7n})]);
  for (const b of [0, 1]) check("operation_bool", [b, 51n], [node(15, 51, {integer: BigInt(b)})]);
  check("operation_binary", [22n, 3n, 4n, 51n], [binary]);
  check("operation_leaf_binary", [22n, 3n, 4n, 0n, 51n], [binary]);
  check("operation_leaf_binary", [22n, 3n, -1n, 0n, 51n], [node(18, 51, {integer: 22n, left: 3})]);
  check("operation_member", [50n, 51n], [node(21, 51, {left: i + 1}), node(17, 50)]);
  check("operation_index", [50n, 51n], [
    node(22, 50, {flags, left: i + 1, right: i + 2}), node(17, 50), node(17, 51)]);
  check("check_expansion_fixed", [3n, 4n, 51n], [
    node(45, 51, {flags, left: 3, right: i + 1}), node(38, 51, {type: 4})]);
  check("coro_ident", [51n, 3n], [node(17, 51, {integer: 51n, symbol: 3, aux: 1})]);
  check("coro_frame_field", [50n, 0n, 51n], [
    node(17, 47, {integer: 47n, symbol: 0, aux: 1}), node(21, 51, {left: i})], i + 1);
  check("parse_coro_state_field", [48n, 49n, 50n, 51n], [
    node(17, 49, {integer: 49n, aux: 1}), node(21, 50, {left: i}), node(21, 51, {left: i + 1})], i + 2);
}
console.log("Passed " + count + " optimized Wasm caller cases.");
