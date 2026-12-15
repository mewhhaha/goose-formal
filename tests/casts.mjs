// Exercise each projected conversion with the pinned compiler. The integer
// oracle uses mathematical BigInts and the Wasm ABI uses signed host slots.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { execFileSync } from "node:child_process";

const [compiler, folder, receipt] = process.argv.slice(2);
const { shapes } = JSON.parse(readFileSync(receipt));
const types = [null, "bool", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"];
const source = join(folder, "casts.goose");
writeFileSync(source, shapes.map(([a, b, wrap], i) =>
  `export fn probe${i}(x: ${types[a]}) -> ${types[b]} { return x as${wrap ? "!" : ""} ${types[b]}; }\n`
).join(""));

function limits(type) {
  const bits = Number(type.slice(1));
  const signed = type.startsWith("i");
  const high = 1n << BigInt(bits - Number(signed));
  return { bits, min: signed ? -high : 0n, max: high - 1n };
}

for (const level of ["-O0", "-O2"]) {
  for (const debug of [false, true]) {
    const binary = join(folder, "casts.wasm");
    execFileSync(compiler, [source, "--library", level, ...(debug ? ["--debug"] : []), "-o", binary]);
    const module = new WebAssembly.Module(readFileSync(binary));
    const imports = {};
    for (const dep of WebAssembly.Module.imports(module)) {
      (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
    }
    const stop = new Error("cast rejected");
    let args;
    (imports.goose ??= {}).abort = (...values) => { args = values; throw stop; };
    const fresh = () => new WebAssembly.Instance(module, imports).exports;
    let api = fresh();
    let passed = 0, rejected = 0;
    for (const [i, [a, b, wrap]] of shapes.entries()) {
      const src = limits(types[a]), dst = limits(types[b]);
      const cases = new Set([-1n, 0n, 1n]);
      for (const limit of [src.min, src.max, dst.min, dst.max]) {
        for (const delta of [-1n, 0n, 1n]) cases.add(limit + delta);
      }
      for (const x of cases) {
        if (x < src.min || x > src.max) continue;
        const overflow = !wrap && (x < dst.min || x > dst.max);
        if (!debug && overflow) continue;
        const input = src.bits === 64 ? BigInt.asIntN(64, x) : Number(x);
        const run = () => api["probe" + i](input);
        if (overflow) {
          assert.throws(run, err => err === stop);
          const [ptr, len] = args;
          assert.equal(Buffer.from(api.memory.buffer, ptr, len).toString(), "integer cast out of range");
          api = fresh();
          rejected++;
        } else {
          const value = types[b].startsWith("u") ? BigInt.asUintN(dst.bits, x) : BigInt.asIntN(dst.bits, x);
          const expected = dst.bits === 64 ? BigInt.asIntN(64, value) : Number(BigInt.asIntN(32, value));
          assert.equal(run(), expected, `${types[a]} to ${types[b]} at ${x}`);
          passed++;
        }
      }
    }
    console.log(`${level} debug=${debug} checked ${shapes.length} casts, ${passed} results and ${rejected} aborts.`);
  }
}
