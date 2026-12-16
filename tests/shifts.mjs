// Compile each typed pair from the compiler itself. Use mathematical
// signed shifts and BigInt truncation for the finite-width oracle.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { execFileSync } from "node:child_process";

const [compiler, folder, receipt] = process.argv.slice(2);
const { shapes } = JSON.parse(readFileSync(receipt));
const types = [null, "bool", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"];
const source = join(folder,"shifts.goose");
writeFileSync(source,shapes.map(([ty,c,left],i) =>
  `export fn probe${i}(x: ${types[ty]}, n: ${types[c]}) -> ${types[ty]} { return x ${left ? "<<" : ">>"} n; }\n`
).join(""));
const width = id => Number(types[id].slice(1));
const fit = (id,x) => (id >= 6 ? BigInt.asUintN : BigInt.asIntN)(width(id),x);
const slot = (id,x) => width(id) === 64 ? BigInt.asIntN(64,x) : Number(BigInt.asIntN(32,x));
for (const level of ["-O0","-O2"]) {
  const wasm = join(folder,"shifts.wasm");
  execFileSync(compiler,[source,"--library",level,"-o",wasm]);
  const module = new WebAssembly.Module(readFileSync(wasm));
  const imports = {};
  for (const dep of WebAssembly.Module.imports(module)) {
    (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
  }
  const api = new WebAssembly.Instance(module, imports).exports;
  let passed = 0;
  for (const [i,[ty,c,left]] of shapes.entries()) {
    const w = BigInt(width(ty)), top = 1n << (w-1n);
    const xs = new Set([0n,1n,7n,-7n,-1n,top,top-1n,top+1n].map(n => fit(ty,n)));
    const ns = new Set([-w-1n,-w,-1n,0n,1n,w-1n,w,w+1n,2n*w+3n,1n<<62n].map(n => fit(c,n)));
    for (const x of xs) for (const n of ns) {
      const k = n & (w-1n);
      const expected = fit(ty,left ? x<<k : x>>k);
      const actual = api["probe"+i](slot(ty,x),slot(c,n));
      assert.equal(actual,slot(ty,expected),`probe${i}(${x},${n})`);
      passed++;
    }
  }
  console.log(level + " passed " + passed + " shifts for " + shapes.length + " typed operators.");
}
