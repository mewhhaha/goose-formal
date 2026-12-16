// Probe the actual keyword helper directly, including collisions that
// the hash filter would rarely pass on a real source tree.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { expose } from "./expose.mjs";

const [reportPath, lexerPath] = process.argv.slice(2);
const report = JSON.parse(readFileSync(reportPath));
const lexer = JSON.parse(readFileSync(lexerPath));
assert.equal(report.ir_sha256, lexer.ir_sha256);
let code = readFileSync(join(dirname(reportPath), "Module.wasm"));
assert.equal(createHash("sha256").update(code).digest("hex"), report.wasm_sha256);
const functions = Object.values(report.wasm.functions);
// The keyword globals start empty. Execute the real initializers in
// _start, skipping only the final call into the command-line driver.
const mains = functions.filter(f => f.name === "main");
assert.equal(mains.length, 1);
assert.ok(mains[0].index < 128);
const tail = Buffer.from([0x10, mains[0].index, 0x0b, 0x20, 0, 0x24, 0, 0x0b]);
const call = code.indexOf(tail);
assert.ok(call > 0 && code.lastIndexOf(tail) === call);
code.fill(0x01, call, call + 2);
const funcs = functions.filter(f => f.name === "lex_keyword");
assert.ok(funcs.length);
for (const [i, fn] of funcs.entries()) {
  assert.equal(fn.parameters, "7e7e");
  assert.equal(fn.results, "7e");
  code = expose(code, fn.index, 0, String.fromCharCode(65 + i));
}
const module = new WebAssembly.Module(code);
const imports = {};
for (const dep of WebAssembly.Module.imports(module)) {
  (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
api._start();
const base = api.memory.grow(1) * 65536 + 13;
const memory = Buffer.from(api.memory.buffer);
let checks = 0;
assert.equal(lexer.shapes.length, 46);
for (const i of funcs.keys()) {
  const match = api[String.fromCharCode(65 + i)];
  for (const [slot, word, kind] of lexer.shapes) {
    // All nonempty words, including same-length alternatives, in all
    // 128 candidate slots. A prefix cannot match via adjacent memory.
    memory.write(word, base);
    const input = BigInt(base) | (BigInt(word.length) << 32n);
    for (let at = 0; at < 128; at++) {
      assert.equal(match(input, BigInt(at)), at === slot ? BigInt(kind) : 1n);
      checks++;
    }
    assert.equal(match(input - (1n << 32n), BigInt(slot)), 1n);
    memory[base + word.length - 1] = 90;
    assert.equal(match(input, BigInt(slot)), 1n);
    checks += 2;
  }
}
console.log("Passed " + checks + " keyword probes across " + funcs.length + " Wasm functions.");
