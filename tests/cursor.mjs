import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const report = JSON.parse(readFileSync(process.argv[2]));
let code = readFileSync(process.argv[3]);
assert.equal(createHash("sha256").update(code).digest("hex"), report.wasm_sha256);
for (const [name, label] of Object.entries({parse_kind:"K", parse_accept:"A", parse_next:"N", parse_refresh:"R"}))
  code = expose(code, report.bodies[name].function_index, 0, label);
code = expose(code, 1, 3, "g");
code = expose(code, 11, 3, "a");
const module = new WebAssembly.Module(code);
const imports = {};
for (const dep of WebAssembly.Module.imports(module)) {
  (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
assert.equal(api.a.value, 0);
const global = api.g.value;
const page = api.memory.grow(1) * 65536;
const mem = Buffer.from(api.memory.buffer);
const cases = [[], [0], [255], [6], [6, 0], [0, 7], [5, 255], [255, 255],
  [255, 40, 0], [2, 255, 255, 3, 0], [2, 255, 255, 255], [7, ...Array(257).fill(255), 53, 0]];
let comparisons = 0;
for (const rows of cases) for (const half of [0, 1]) for (const at of [0, 3]) {
  const end = at + rows.length;
  const ptr = page + (at ? 7 : 65536 - 86);
  const tokens = page + 147;
  const kind = rows[0] ?? 0;
  const observed = half ? 40 : kind;
  for (const want of new Set([BigInt(observed), BigInt(kind), 0n, 40n, 255n, -1n, -(1n << 63n),
                              (1n << 32n) + BigInt(observed), "next", "refresh", "kind"])) {
    mem.fill(0xa5, page);
    mem.writeBigUInt64LE(BigInt(at), ptr + 8);
    mem.writeBigUInt64LE(BigInt(end), ptr + 16);
    mem.writeUInt32LE(tokens, ptr + 24);
    mem.writeUInt32LE(end + 1, ptr + 28);
    mem[ptr + 32] = kind;
    mem[ptr + 37] = half;
    for (const [i, k] of rows.entries()) mem[tokens + (at + i) * 32 + 30] = k;
    const expected = Buffer.from(mem.subarray(page));
    const consume = want === BigInt(observed) || want === "next";
    if (consume || want === "refresh") {
      let i = consume && rows.length > 1 ? 1 : 0;
      while (i + 1 < rows.length && rows[i] === 255) i++;
      expected.writeBigUInt64LE(BigInt(at + i), ptr - page + 8);
      expected[ptr - page + 32] = rows[i] ?? 0;
      if (consume) expected[ptr - page + 37] = 0;
    }
    if (want === "next") assert.equal(api.N(ptr), BigInt(at));
    else if (want === "refresh") assert.equal(api.R(ptr), undefined);
    else if (want === "kind") assert.equal(api.K(ptr), BigInt(observed));
    else assert.equal(api.A(ptr, want), Number(consume));
    assert.equal(api.g.value, global);
    assert.equal(api.a.value, 0);
    assert.equal(api.memory.buffer, mem.buffer);
    assert.ok(mem.subarray(page).equals(expected), "unexpected cursor writes on " + want);
    comparisons++;
  }
}
console.log("Passed " + comparisons + " whole-page cursor checks with " +
            (report.inline ? "inlined updates." : "linked calls."));
