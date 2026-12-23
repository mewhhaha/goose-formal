// Follow links through two tables of different lengths and compare the
// optimized caller with checked reads of the same bytes.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

const folder = process.argv[2];
const {wasm, signature} = JSON.parse(readFileSync(join(folder, "receipt.json")));
const module = new WebAssembly.Module(expose(readFileSync(join(folder, "Module.wasm")), wasm.function_index));
const imports = {};
for (const {module: ns, name} of WebAssembly.Module.imports(module)) {
  (imports[ns] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
const start = api.memory.grow(1) * 65536;
const page = Buffer.from(api.memory.buffer, start, 65536);
const {offset, table} = signature.projected.observed[0];
const [kind, link] = table.columns;
const first = 64, second = 192, slots = [1024, 8192];

function seed(record, at, rows) {
  const header = record + offset;
  page.writeUInt32LE(start + at, header);
  page.writeUInt32LE(rows.length, header + 4);
  page.writeUInt32LE(0, header + 20);
  rows.forEach(([tag, next], i) => {
    page.writeBigInt64LE(BigInt(tag), at + i * table.stride + kind.offset);
    page.writeInt32LE(next, at + i * table.stride + link.offset);
  });
}

function endpoint(rows, at) {
  let visits = 0;
  while (at >= 0) {
    if (at >= rows.length) throw new RangeError("missing row");
    if (rows[at][0] !== 18) break;
    at = rows[at][1];
    assert(visits++ < rows.length, "the test table has a cycle");
  }
  return [at, visits];
}

const totals = {first: 0, second: 0, negative: 0, fault: 0};
function check(a, b, at) {
  page.fill(0x5b);
  seed(first, slots[0], a);
  seed(second, slots[1], b);
  const before = Buffer.from(page);
  const run = () => api.x(start + first, start + second, BigInt(at));
  try {
    const [middle] = endpoint(a, at);
    const [last, visits] = middle < 0 ? [-1, 0] : endpoint(b, middle);
    assert.equal(run(), BigInt(last), `start=${at}, lengths=${a.length}, ${b.length}`);
    totals[middle < 0 ? "negative" : visits > a.length ? "second" : "first"]++;
  } catch (e) {
    if (!(e instanceof RangeError)) throw e;
    assert.throws(run, /unreachable|unexpected import/);
    totals.fault++;
  }
  assert(page.equals(before), "a search changed memory");
}

// Links go down, up, or out of the table, never back to a visited row.
const down = (n, last) => Array.from({length: n}, (_, i) => i === 0 ? last : [18, i - 1]);
const up = (n, last) => Array.from({length: n}, (_, i) => i === n - 1 ? last : [18, i + 1]);
const stops = [[17, 0], [18, -1], [18, -2147483648], [18, 99], [18n + (1n << 32n), 0]];
for (const n of [0, 1, 2, 7, 40]) for (const m of [0, 1, 2, 7, 40]) for (const x of stops) for (const y of stops) {
  for (const a of [down, up]) for (const b of [down, up]) {
    for (const at of new Set([-1, 0, n - 1, n, 1])) check(n ? a(n, x) : [], m ? b(m, y) : [], at);
  }
}
for (const [name, count] of Object.entries(totals)) assert(count > 0, `no case for ${name}`);
console.log(Object.values(totals).reduce((a, b) => a + b), "calls matched:", JSON.stringify(totals));
