// Call the proven body with the Wasm ABI. For a private function we
// expose an alias in a copy of the export section. Code bytes never change.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";

function expose(module, index) {
  let i = 8;
  function uleb() {
    let n = 0, bit = 0, v;
    do {
      v = module[i++];
      n |= (v & 127) << bit;
      bit += 7;
    } while (v & 128);
    return n;
  }
  while (i < module.length) {
    const start = i;
    const id = module[i++];
    const size = uleb();
    if (id === 7) {
      // The pinned library has a small export list and function index.
      const count = uleb();
      assert(size + 4 < 128 && count + 1 < 128 && index < 128);
      return Buffer.concat([module.subarray(0, start),
        Buffer.from([7, size + 4, count + 1, 1, 120, 0, index]), module.subarray(i)]);
    }
    i += size;
  }
  throw Error("missing Wasm export table");
}

const dir = process.argv[2];
const { wasm, function: name } = JSON.parse(readFileSync(join(dir, "receipt.json")));
const original = readFileSync(join(dir, "Module.wasm"));
const exported = wasm.exports.includes(name);
const module = new WebAssembly.Module(exported ? original : expose(original, wasm.function_index));
const imports = {};
for (const dependency of WebAssembly.Module.imports(module)) {
  (imports[dependency.module] ??= {})[dependency.name] = () => {
    throw Error("unexpected import call " + dependency.name);
  };
}
const instance = new WebAssembly.Instance(module, imports);
const call = instance.exports[exported ? name : "x"];
if (name === "select") {
  assert(exported);
  for (const c of [0, 1]) for (const a of [0, 1]) for (const b of [0, 1]) {
    assert.equal(call(c, a, b), c ? a : b);
  }
} else if (["lex_digit", "cc_split_word", "is_space"].includes(name)) {
  const oracle = {lex_digit: /[0-9]/, cc_split_word: /[A-Za-z0-9_]/, is_space: /[\t-\r ]/}[name];
  for (let c = 0; c < 256; c++) {
    assert.equal(call(c), Number(oracle.test(String.fromCharCode(c))), name + "(" + c + ")");
  }
} else {
  assert.equal(name, "range_ok");
  const values = JSON.parse(readFileSync(0, "utf8")).map(BigInt);
  let result = "";
  for (let n = 0n; n <= 16n; ++n) {
    for (const a of values) for (const b of values) {
      const first = call(n << 32n, a, b);
      assert.equal(first, call((n << 32n) | 1024n, a, b));
      result += first;
    }
  }
  process.stdout.write(result);
}
