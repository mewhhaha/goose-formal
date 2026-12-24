// Compare two optimized writers with an independent model of their page.
// Export the original function for this instance. No instruction is replaced.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

const folder = process.argv[2];
const {wasm, signature, function: name} = JSON.parse(readFileSync(join(folder, "receipt.json")));
const {observed} = signature.projected;
const field = Object.fromEntries(observed.map(f => [f.name, f]));
const table = observed.find(f => f.table), {stride, columns} = table.table;
const module = new WebAssembly.Module(expose(readFileSync(join(folder, "Module.wasm")), wasm.function_index));
const imports = {};
for (const {module: ns, name} of WebAssembly.Module.imports(module)) {
  (imports[ns] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
let api, start, page;
function open() {
  api = new WebAssembly.Instance(module, imports).exports;
  start = api.memory.grow(1) * 65536;
  page = Buffer.from(api.memory.buffer, start, 65536);
}
open();
const record = 64, outside = 6144, rows = 6272, arena = 8192;
// The rows of an arena lie below its control block.
// One record points to its table header, the other one contains it.
const header = table.table.mode === "dynamic" ? outside : record + table.offset;

// The order of the row's fields is the order of its declaration.
const life = name === "life_push_future";
const names = life ? ["node", "frame", "scope", "loop_scope", "last", "seq_id", "step"] : ["decl_node", "call_token"];
assert.deepEqual(columns.map(c => c.name), names);
const counter = life ? "future_count" : "instantiation_depth";

function put(at, type, x) {
  if (type === 4) page.writeInt32LE(Number(BigInt.asIntN(32, x)), at);
  else page.writeBigInt64LE(BigInt.asIntN(64, x), at);
}

function row(at, cells) {
  columns.forEach((c, i) => put(at + c.offset, c.type, cells[i]));
}

function seed(length, count, state) {
  page.fill(0x5b);
  put(record + field[counter].offset, 5, count);
  if (life) {
    put(record + field.frame.offset, 5, state.frame);
    put(record + field.scope.offset, 5, state.scope);
    page[record + field.discovery.offset] = state.discovery;
  }
  if (header === outside) page.writeUInt32LE(start + outside, record + table.offset);
  page.writeUInt32LE(start + rows, header);
  page.writeUInt32LE(length, header + 4);
  page.writeUInt32LE(start + arena, header + 8);
  page.writeUInt32LE(0, header + 20);
  page.writeUInt32LE(start + rows + length * stride, arena);
  page.writeUInt32LE(start + rows, arena + 8);
  for (let i = 0; i < length; i++) row(rows + i * stride, columns.map((_, j) => BigInt(1000 * i + j)));
}

const totals = {reuse: 0, append: 0, skip: 0, trap: 0};
function run(length, count, args, state = {frame: 5n, scope: 6n, discovery: 0}) {
  seed(length, count, state);
  const before = Buffer.from(page);
  const call = () => api.x(start + record, ...args);
  const skip = life && (state.discovery || args[0] < 0n);
  // A bad count is outside the entry condition. The code traps there or, for
  // the reader of `<`, appends one more row. Only the trap is checked here.
  if (!skip && (count < 0n || count > BigInt(length))) {
    if (!life) return;
    assert.throws(call, /unexpected import abort/);
    totals.trap++;
    // A trap leaves the frame pointer where it was.
    open();
    return;
  }
  assert.equal(call(), undefined);
  const after = Buffer.from(page);
  before.copy(page);
  if (!skip) {
    const at = Number(count);
    const [node, loop, last, seq, step] = args;
    row(rows + at * stride, life ? [node, state.frame, state.scope, loop, last, seq, BigInt(step)] : args);
    if (at === length) {
      page.writeUInt32LE(at + 1, header + 4);
      page.writeUInt32LE(start + rows + (at + 1) * stride, arena);
    }
    put(record + field[counter].offset, 5, count + 1n);
  }
  assert(page.equals(after), `unexpected effect at count=${count}, length=${length}, args=${args}`);
  totals[skip ? "skip" : Number(count) === length ? "append" : "reuse"]++;
}

const top = (1n << 63n) - 1n, low = -(1n << 63n);
const words = [0n, 1n, 9n, -1n, 1n << 32n, top, low];
for (let length = 0; length <= 6; length++) {
  for (let count = 0; count <= length; count++) {
    for (const x of words) for (const y of words) {
      if (!life) { run(length, BigInt(count), [x, y]); continue; }
      for (const step of [0, 7, -1, -2147483648]) run(length, BigInt(count), [x, y, x ^ 5n, y ^ 3n, step]);
      run(length, BigInt(count), [x, y, 3n, 4n, 5], {frame: y, scope: x, discovery: 1});
      run(length, BigInt(count), [x, y, 3n, 4n, 5], {frame: y, scope: x, discovery: 0});
    }
  }
}
for (const count of [4n, 5n, 1n << 32n, top, low, -1n]) run(3, count, life ? [1n, 2n, 3n, 4n, 5] : [1n, 2n]);
assert(totals.reuse > 500 && totals.append > 300, JSON.stringify(totals));
assert(!life || totals.skip > 500 && totals.trap === 6, JSON.stringify(totals));
console.log(`${name} matched its page model:`, JSON.stringify(totals));
