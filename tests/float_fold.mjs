import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(process.argv[2]);
const mod = new WebAssembly.Module(expose(raw, Number(process.argv[3])));
const imports = {};
for (const { module, name } of WebAssembly.Module.imports(mod)) {
  (imports[module] ??= {})[name] = () => { throw Error("unexpected import " + module + "." + name); };
}
const { x: fold, memory } = new WebAssembly.Instance(mod, imports).exports;

// Independent target expressions (f64,f64)->f64. For binary32 use
// demote(left), demote(right), f32.div, promote. No host division.
function quotient(ops) {
  const wasm = new Uint8Array([
    0,97,115,109,1,0,0,0, 1,7,1,96,2,124,124,1,124, 3,2,1,0, 7,5,1,1,120,0,0,
    10,ops.length+4,1,ops.length+2,0,...ops,11,
  ]);
  return new WebAssembly.Instance(new WebAssembly.Module(wasm)).exports.x;
}
const wide = quotient([32,0,32,1,0xa3]);
const narrow = quotient([32,0,0xb6,32,1,0xb6,0x95,0xbb]);
const scratch = Buffer.alloc(8);
function double(bits) {
  scratch.writeBigUInt64LE(BigInt(bits));
  return scratch.readDoubleLE();
}
function encoding(x) {
  scratch.writeDoubleLE(x);
  return scratch.readBigUInt64LE();
}

// The private entry takes Program&, Optimizer&, node id, const Node&.
// Install two N_FLOAT leaves and their division, with empty watch lists.
let bytes = Buffer.from(memory.buffer);
const p = bytes.length - 4096, o = p + 400, dep = p + 600, heads = p + 640;
const tab = p + 700, rows = p + 800, n = rows + 128;
bytes.writeUInt32LE(tab, p + 16);
bytes.writeUInt32LE(rows, tab);
bytes.writeUInt32LE(3, tab + 4);
bytes.writeUInt32LE(dep, o + 46);
bytes.writeUInt32LE(heads, dep + 12);
let kept = 0, stored = 0;
for (const [t, left, right, expected] of JSON.parse(readFileSync(0))) {
  bytes.fill(255, rows, n + 64);
  for (const [k, bits] of [[rows, left], [rows+64, right]]) {
    bytes.writeBigUInt64LE(BigInt(bits), k);
    bytes.writeBigInt64LE(8448n, k+8);
    bytes.writeInt32LE(13, k+16);
    bytes.writeInt32LE(t, k+48);
  }
  bytes.writeBigInt64LE(24n, n);
  bytes.writeBigInt64LE(8448n, n+8);
  bytes.writeInt32LE(19, n+16);
  bytes.writeInt32LE(0, n+36);
  bytes.writeInt32LE(1, n+40);
  bytes.writeInt32LE(t, n+48);
  bytes.writeInt32LE(t, n+60);
  const old = Buffer.from(bytes.subarray(rows, n+64));
  fold(p, o, 2n, n);
  if (bytes.buffer !== memory.buffer) bytes = Buffer.from(memory.buffer);
  const msg = [t,left,right].join(" ");
  if (expected === null) {
    assert.deepEqual(bytes.subarray(rows, n+64), old, msg);
    kept++;
  } else {
    assert.deepEqual(bytes.subarray(rows, n), old.subarray(0,128), msg);
    assert.equal(bytes.readInt32LE(n+16), 13, msg);
    assert.equal(bytes.readInt32LE(n+48), t, msg);
    const target = t === 10 ? narrow : wide;
    assert.equal(encoding(target(double(left),double(right))), BigInt(expected), msg);
    assert.equal(bytes.readBigUInt64LE(n), BigInt(expected), msg);
    stored++;
  }
}
assert(kept && stored);
console.log(`Optimizer matched ${stored} target divisions and preserved ${kept} unfolded nodes.`);
