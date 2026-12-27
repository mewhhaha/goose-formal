// Each function appends at most one element to a growing array passed by
// reference. Compare the whole page with the expected bytes.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const [file, index, name] = process.argv.slice(2);
let code = expose(readFileSync(file), Number(index));
for (const [slot, name] of [[0, "s"], [1, "g"], [10, "l"], [11, "a"]]) code = expose(code, slot, 3, name);
const module = new WebAssembly.Module(code), imports = {}, stop = new Error("region exhausted");
for (const dep of WebAssembly.Module.imports(module)) {
  (imports[dep.module] ??= {})[dep.name] = () => { throw Error("unexpected host call " + dep.name); };
}
let reason;
imports.goose.abort = (address, length) => {
  reason = Buffer.from(memory.buffer, address, length).toString();
  throw stop;
};
const {x, memory, s, g, l, a} = new WebAssembly.Instance(module, imports).exports;
const page = memory.grow(1) * 65536, bytes = Buffer.from(memory.buffer);
const frame = page + 60000;
s.value = frame;
l.value = frame + 4096;
const globals = [s, g, l, a].map(v => v.value);
const min = -(1n << 63n), max = (1n << 63n) - 1n;
const header = page + 64, program = page + 512, table = page + 1024, nodes = page + 1100, data = page + 9000;
const NODE = 64, KIND = 16;
let runs = 0;

const wide = n => { const b = Buffer.alloc(8); b.writeBigInt64LE(n); return b; };
const narrow = n => { const b = Buffer.alloc(4); b.writeInt32LE(n); return b; };
const binding = (token, id, accessor, type) => Buffer.concat([wide(token), wide(id), Buffer.from([accessor, type])]);

function run(rows, stride, args, added, room = added ? stride : 0, kinds = []) {
  // Surround the live bytes with nonzero data.
  bytes.fill(0xa5, page);
  const old = Buffer.concat(rows), end = data + old.length, pool = end + room;
  old.copy(bytes, data);
  bytes.fill(0, header, header + 24);
  bytes.writeUInt32LE(data, header);
  bytes.writeUInt32LE(rows.length, header + 4);
  bytes.writeUInt32LE(pool, header + 8);
  bytes.writeUInt32LE(end, pool);
  bytes.writeUInt32LE(data, pool + 8);
  bytes.writeUInt32LE(table, program + 16);
  bytes.fill(0, table, table + 24);
  bytes.writeUInt32LE(nodes, table);
  bytes.writeUInt32LE(kinds.length, table + 4);
  kinds.forEach((kind, i) => bytes.writeInt32LE(kind, nodes + NODE * i + KIND));
  const wanted = Buffer.from(bytes);
  const label = `${name}(${rows.length} rows, ${args.join(", ")}) with room for ${room} bytes`;
  if (added && room < stride) {
    assert.throws(() => x(...args), error => error === stop, label);
    assert.equal(reason, "data region exhausted");
    s.value = frame;
  } else {
    assert.equal(x(...args), undefined);
    assert.deepEqual([s, g, l, a].map(v => v.value), globals);
    if (added) {
      added.copy(wanted, end);
      wanted.writeUInt32LE(end + stride, pool);
      wanted.writeUInt32LE(rows.length + 1, header + 4);
    }
  }
  assert.equal(memory.buffer, bytes.buffer);
  // The stack below the frame is scratch.
  assert(bytes.subarray(0, frame).equals(wanted.subarray(0, frame)), label);
  const scratch = name === "wchk_add_mdep" ? 16 : 48;
  assert(bytes.subarray(frame + scratch).equals(wanted.subarray(frame + scratch)), label);
  runs++;
}

const numbers = [min, -(1n << 32n), -1n, 0n, 1n, 1n << 32n, max];
if (name === "expansion_hide") {
  for (const count of [0, 1, 7]) {
    const rows = Array.from({length: count}, (_, i) => binding(BigInt(i), -BigInt(i), i & 1, 1));
    for (const token of numbers) for (const type of [0, 1]) {
      const added = binding(token, -1n, 0, type);
      for (const room of [added.length, added.length + 5, added.length - 1, 0]) run(rows, 18, [header, token, type], added, room);
    }
  }
} else if (name === "life_named_result_push") {
  // Literals, names, declarations and a few other kinds hold no return.
  const skipped = [1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 17, 35, 47, 52];
  const kinds = [...Array(64).keys(), -1, -(2 ** 31), 2 ** 31 - 1, 256 + 17];
  for (const rows of [[], [wide(-3n), wide(5n)]]) {
    for (const id of kinds.keys()) {
      const pushes = !skipped.includes(kinds[id]);
      run(rows, 8, [program, header, BigInt(id)], pushes ? wide(BigInt(id)) : null, 8, kinds);
      if (pushes) run(rows, 8, [program, header, BigInt(id)], wide(BigInt(id)), 0, kinds);
    }
  }
} else if (name === "wchk_add_mdep") {
  const values = [-(2 ** 31), -1, 0, 1, 2, 2 ** 31 - 1];
  const pairs = [[1, 2], [2, 1], [1, 2], [-1, 0], [0, 1], [2 ** 31 - 1, 1]];
  const pair = (src, mod) => Buffer.concat([narrow(src), narrow(mod)]);
  for (const held of [[], [[0, 0]], [[1, 1], [2, 2]], pairs, Array.from({length: 300}, (_, i) => [i, 300 - i])]) {
    const rows = held.map(([src, mod]) => pair(src, mod));
    for (const src of values) for (const mod of values) {
      const skip = src < 0 || mod < 0 || held.some(([x, y]) => x === src && y === mod);
      for (const room of [0, 7, 8, 11]) run(rows, 8, [header, src, mod], skip ? null : pair(src, mod), room);
    }
  }
} else if (name === "ws_push_unique_i32") {
  const values = [-(2 ** 31), -1, 0, 1, 256, 2 ** 31 - 1];
  for (const held of [[], [1], [0, -1, 256], values, Array.from({length: 300}, (_, i) => 7 * i)]) {
    for (const value of values) {
      const added = held.includes(value) ? null : narrow(value);
      for (const room of [4, 0]) run(held.map(narrow), 4, [header, value], added, room);
    }
  }
} else {
  assert.equal(name, "cg_ws_push_unique_res");
  for (const held of [[], [1n], [0n, -1n, 0n, 1n << 32n], numbers]) {
    // A start past the end finds nothing, so the value is appended.
    for (const start of [0n, 1n, 2n, BigInt(held.length), BigInt(held.length) + 1n, 1n << 32n, max]) {
      for (const value of numbers) {
        const added = held.some((v, i) => BigInt(i) >= start && v === value) ? null : wide(value);
        for (const room of [8, 0]) run(held.map(wide), 8, [header, start, value], added, room);
      }
    }
  }
}
console.log(name, runs, "comparisons of the whole page");
