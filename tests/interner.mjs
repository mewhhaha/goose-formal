// Call the pinned compiler's producer directly. Constrain its temporary
// and table pools independently to test both sides of ident_table.clear().
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { expose } from "./expose.mjs";

const path = process.argv[2];
const report = JSON.parse(readFileSync(path));
let code = readFileSync(join(dirname(path), "Module.wasm"));
assert.equal(createHash("sha256").update(code).digest("hex"), report.wasm_sha256);
const funcs = Object.values(report.wasm.functions).filter(f => f.name === "intern_ident");
assert.equal(funcs.length, 1);
code = expose(code, funcs[0].index);
for (const [i, name] of [[0, "s"], [3, "d"], [8, "l"], [9, "b"], [10, "f"], [11, "a"]])
  code = expose(code, i, 3, name);
const module = new WebAssembly.Module(code);
const imports = {};
for (const dep of WebAssembly.Module.imports(module)) {
  (imports[dep.module] ??= {})[dep.name] = (...args) => { throw Error(dep.name + " " + args); };
}

const h = 397100206;
const first = "x063938";
const other = "x0288eb";
function check(temporary, reserved, spelling) {
  const api = new WebAssembly.Instance(module, imports).exports;
  const p = api.memory.grow(1) * 65536;
  const mem = Buffer.from(api.memory.buffer);
  const stack = p + 8192;
  const bounds = p + 1024;
  const scratch = p + 4096;
  api.s.value = stack;
  api.f.value = stack + 4096;
  api.d.value = 0;
  api.l.value = 1;
  api.b.value = bounds;
  assert.equal(api.a.value, 0);
  const put = (at, x) => mem.writeUInt32LE(x, at);
  put(bounds, scratch);
  put(bounds + 4, scratch + temporary + 16);
  // Program contains references to 24-byte array headers.
  const table = p + 2048;
  const pool = table + reserved;
  const tokens = p + 1536;
  const text = p + 1280;
  function array(field, header, base, n) {
    put(p + field, header);
    put(header, base);
    put(header + 4, n);
  }
  array(0, p + 512, text, 14);
  array(12, p + 544, tokens, 2);
  const header = p + 576;
  array(236, header, table, 2);
  put(header + 8, pool);
  put(pool, table + 8);
  put(pool + 8, table);
  put(table, 1);
  put(p + 240, 1);
  mem.write(first + spelling, text);
  put(tokens, h);
  put(tokens + 12, 7);
  put(tokens + 16, 1);
  put(tokens + 40, 7);
  put(tokens + 44, 14);
  mem.fill(0xa5, table + 8, pool);
  const original = Buffer.from(mem.subarray(p, scratch));
  const invoke = () => api.x(p, 1n, h);
  if (temporary < 4 || reserved < 16) {
    assert.throws(invoke, temporary < 4 ? /^Error: abort \d+,21,658$/ : /^Error: abort \d+,21,660$/);
    if (temporary >= 4) {
      // The table is already cleared when the new allocation fails.
      original.writeUInt32LE(0, header + 4 - p);
      original.writeUInt32LE(table, pool - p);
    }
  } else {
    assert.equal(invoke(), undefined);
    const duplicate = first === spelling;
    original.writeUInt32LE(4, header + 4 - p);
    original.writeUInt32LE(table + 16, pool - p);
    original.writeUInt32LE(duplicate ? 1 : 2, 240);
    original.writeUInt32LE(h, tokens + 32 - p);
    original.writeUInt32LE(duplicate ? 1 : 2, tokens + 48 - p);
    // h & 3 == 2, and colliding bytes probe the adjacent bucket.
    original.writeUInt32LE(0, table - p);
    original.writeUInt32LE(1, table + 8 - p);
    original.writeUInt32LE(duplicate ? 0 : 2, table + 12 - p);
    assert.equal(api.s.value, stack);
    assert.equal(api.d.value, 0);
  }
  assert.deepEqual(mem.subarray(p, scratch), original);
}

for (const spelling of [first, other])
  for (const temporary of [0, 3, 4])
    for (const reserved of [8, 15, 16]) check(temporary, reserved, spelling);
console.log("Passed 18 interner calls across both allocation boundaries.");
