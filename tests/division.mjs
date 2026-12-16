import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

const receipt = JSON.parse(readFileSync(process.argv[2]));
const bytes = readFileSync(process.argv[3]);
assert.equal(createHash("sha256").update(bytes).digest("hex"),receipt.wasm_sha256);
const module = new WebAssembly.Module(bytes);
const imports = {};
for (const dep of WebAssembly.Module.imports(module)) {
  (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
}
const stop = new Error("abort");
let diagnostic;
imports.goose.abort = (ptr, len, line) => {
  diagnostic = [Buffer.from(api.memory.buffer,ptr,len).toString(),line];
  throw stop;
};
const fresh = () => new WebAssembly.Instance(module, imports).exports;
let api = fresh();
const limit = 1n << 63n;
const bits = n => BigInt.asIntN(64,n);
const values = [-limit,-limit+1n,-4294967296n,-257n,-7n,-3n,-2n,-1n,0n,1n,2n,3n,7n,257n,
                4294967296n,limit-2n,limit-1n];
let passed = 0, rejected = 0;
const entries = Object.values(receipt.bodies);
assert.equal(entries.length,4);
for (const {name,info} of entries) {
  const unsigned = name.startsWith("u");
  const mod = name.endsWith("residue");
  const value = n => unsigned ? BigInt.asUintN(64,n) : n;
  for (const a of values) for (const b of values) {
    const x = value(a), y = value(b);
    if (!y || (!mod && x === -limit && y === -1n)) {
      diagnostic = null;
      assert.throws(() => api[name](a,b),err => err === stop);
      assert.deepEqual(diagnostic,y ? ["signed integer overflow",info.overflow.line] :
                                         ["division by zero",info.zero.line]);
      rejected++;
      api = fresh();
      continue;
    }
    const magnitude = y < 0n ? -y : y;
    const expected = mod ? ((x % magnitude) + magnitude) % magnitude : x / y;
    assert.equal(api[name](a,b),bits(expected));
    passed++;
  }
}
console.log("Passed " + passed + " division results and " + rejected + " aborts.");
