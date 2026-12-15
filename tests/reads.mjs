// Exercise the compiler's own type declarations in a Wasm library.
// Offsets in this oracle are independent of the generated Access paths.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { expose } from "./expose.mjs";

const report = JSON.parse(readFileSync(process.argv[2]));
const { paths, shapes } = JSON.parse(readFileSync(report.reads));
let code = readFileSync(process.argv[3]);
assert.equal(createHash("sha256").update(code).digest("hex"), report.wasm_sha256);
const aliases = {read_batch:"b", read_state:"s", read_kind:"k", read_hash:"h", read_pair:"p"};
const actual = {};
for (const fn of Object.values(report.wasm.functions)) {
  code = expose(code, fn.index, 0, aliases[fn.name]);
  actual[fn.name] = paths.filter(x => x.uses.some(([owner]) => owner === fn.root)).map(x => shapes[x.proof]);
}
const batch = [["Member",0], ["Member",30], ["Inline",4,8], ["Scalar",4]];
const kind = [["Member",16], ["Follow"], ["Growing",64,-1], ["Member",16], ["Scalar",4]];
assert.deepEqual(actual.read_batch, [batch]);
assert.deepEqual(actual.read_kind, [kind]);
assert.deepEqual(actual.read_state, [[["Member",92], ["Growing",131,-1], ["Member",94], ["Scalar",1]]]);
assert.deepEqual(actual.read_hash, [[["Member",68], ["Growing",120,-1], ["Member",78], ["Inline",4,4], ["Scalar",4]]]);
assert.deepEqual(actual.read_pair, [batch, kind]);

const module = new WebAssembly.Module(code);
const imports = {};
for (const {module: mod, name} of WebAssembly.Module.imports(module)) {
  (imports[mod] ??= {})[name] = () => { throw Error(name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
const base = api.memory.grow(1) * 65536;
const mem = Buffer.from(api.memory.buffer);
const prog = base + 3, nodes = base + 1001, header = base + 401;
const checker = base + 3003, variables = base + 6101, scopes = base + 9005, cg = base + 12001;
mem.fill(0x75, base);
mem.writeUInt32LE(header, prog + 16);
for (const [at, ptr] of [[header,nodes], [checker+92,variables], [checker+68,scopes]]) {
  mem.fill(0, at, at+24);
  mem.writeUInt32LE(ptr, at);
  mem.writeUInt32LE(16, at+4);
}
const signed = i => (0x80000000 + i * 0x1234567) | 0;
for (let i=0; i<16; i++) {
  mem.writeInt32LE(signed(i), nodes + 64*i + 16);
  mem.writeInt8(16*i-128, variables + 131*i + 94);
  if (i<8) mem.writeInt32LE(signed(i), cg + 30 + 4*i);
  for (let j=0; j<4; j++) mem.writeInt32LE(signed(i*4+j), scopes + 120*i + 78 + 4*j);
}
const prior = Buffer.from(mem.subarray(base));
let calls = 0;
for (let i=0; i<16; i++) {
  assert.equal(api.s(checker,BigInt(i)), 16*i-128);
  assert.equal(api.k(prog,BigInt(i)), signed(i));
  calls += 2;
  for (let j=0; j<4; j++) {
    assert.equal(api.h(checker,BigInt(i),BigInt(j)), signed(4*i+j));
    calls++;
  }
  for (let j=0; j<8; j++) {
    assert.equal(api.b(cg,BigInt(j)), signed(j));
    assert.equal(api.p(prog,cg,BigInt(i),BigInt(j)), Number(i===j));
    calls += 2;
  }
}
assert.deepEqual(mem.subarray(base),prior);
console.log("Passed " + calls + " Wasm calls on Program, Checker and CgModule.");
