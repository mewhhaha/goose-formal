// Exercise the compiler's actual cc_text, including the bytes observable
// by the abort import. Raw overlapping slices test memory.copy semantics.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { expose } from "./expose.mjs";

const proof = JSON.parse(readFileSync(process.argv[2]));
const code = readFileSync(process.argv[3]);
assert.equal(createHash("sha256").update(code).digest("hex"), proof.wasm_sha256);
const module = new WebAssembly.Module(expose(expose(code,proof.body.function_index),11,3,"a"));
const imports = {};
for (const dep of WebAssembly.Module.imports(module)) {
  (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
}
const stop = new Error("abort");
const failure = proof.body.exhaustion;
imports.goose.abort = (...args) => {
  assert.deepEqual(args,[failure.message.address,21,failure.line]);
  throw stop;
};

let successes = 0, failures = 0;
for (const n of [0,1,7,128,8193]) for (const spare of [0,7]) {
  for (const delta of [null,-8,-1,0,1]) {
    const api = new WebAssembly.Instance(module, imports).exports;
    const p = api.memory.grow(1)*65536;
    const m = Buffer.from(api.memory.buffer,p,65536);
    assert.equal(api.a.value,0);
    const header = 3, base = 257, len = 19, cursor = base + len;
    const pool = cursor + n + spare;
    const src = delta === null ? 34000 : cursor + delta;
    for (let j = 0; j < m.length; j++) m[j] = (j*23 ^ j>>3) & 255;
    m.fill(0,header,header+24);
    m.writeUInt32LE(p+base,header);
    m.writeUInt32LE(len,header+4);
    m.writeUInt32LE(p+pool,header+8);
    m.writeUInt32LE(p+cursor,pool);
    m.writeUInt32LE(p+base,pool+8);
    const expected = Buffer.from(m);
    expected.set(m.subarray(src,src+n),cursor);
    expected.writeUInt32LE(p+cursor+n,pool);
    expected.writeUInt32LE(len+n,header+4);
    api.x(p+header,BigInt(p+src) | BigInt(n)<<32n);
    assert.deepEqual(m,expected);
    successes++;
  }
}

// Fail before the copy. Never reuse an instance after the host stops.
for (const n of [1,4,19,256,8193]) for (const space of new Set([0,n-1])) {
  const api = new WebAssembly.Instance(module, imports).exports;
  const p = api.memory.grow(1)*65536;
  const m = Buffer.from(api.memory.buffer,p,65536);
  const pool = 513 + space;
  m.fill(0xf1,24);
  m.writeUInt32LE(p+257,0);
  m.writeUInt32LE(256,4);
  m.writeUInt32LE(p+pool,8);
  m.writeUInt32LE(p+513,pool);
  m.writeUInt32LE(p+257,pool+8);
  const expected = Buffer.from(m);
  assert.throws(() => api.x(p,BigInt(p+42000) | BigInt(n)<<32n), err => err === stop);
  assert.deepEqual(m,expected);
  failures++;
}
console.log("Passed " + successes + " cc_text copies and " + failures + " pool failures.");
