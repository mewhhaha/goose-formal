// Run the compiled cg_mark_publications. The expected instructions, events and local
// types are written here by hand, independently of the captured source and of the
// interpreter. The module record beside the written one has to stay as it is.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

const folder = process.argv[2];
const {function: name, signature, wasm} = JSON.parse(readFileSync(join(folder, "receipt.json")));
assert.equal(name, "cg_mark_publications");
let bytes = readFileSync(join(folder, "Module.wasm"));
for (const [index, kind, key] of [[wasm.function_index, 0, "x"], [0, 3, "s"], [10, 3, "l"], [11, 3, "a"]]) {
  bytes = expose(bytes, index, kind, key);
}
const module = new WebAssembly.Module(bytes), imports = {};
for (const {module: namespace, name} of WebAssembly.Module.imports(module)) {
  (imports[namespace] ??= {})[name] = () => { throw Error(name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
const base = api.memory.grow(1) * 65536;
const memory = Buffer.from(api.memory.buffer).subarray(base, base + 65536);
const beside = 40001, owner = 31, frame = 60000, {stack, room, rows} = wasm.procedure;
const [flag] = signature.globals, wide = Buffer.from(api.memory.buffer, flag.address, 1);
assert.equal(flag.name, "cg_wide");
api.l.value = base + 65536;

function array(field, header, data, payload, stride, spare) {
  const end = data + payload.length, pool = end + spare;
  payload.copy(memory, data);
  memory.writeUInt32LE(base + header, owner + field);
  memory.fill(0, header, header + 24);
  memory.writeUInt32LE(base + data, header);
  memory.writeUInt32LE(payload.length / stride, header + 4);
  memory.writeUInt32LE(base + pool, header + 8);
  memory.fill(0, pool, pool + 16);
  memory.writeUInt32LE(base + end, pool);
  memory.writeUInt32LE(base + data, pool + 8);
  return (expected, added) => {
    expected.set(added, end);
    expected.writeUInt32LE((payload.length + added.length) / stride, header + 4);
    expected.writeUInt32LE(base + end + added.length, pool);
  };
}

function unsigned(value) {
  const digits = [];
  do {
    digits.push(value > 127n ? Number(value & 127n) | 128 : Number(value));
    value >>= 7n;
  } while (value);
  return digits;
}

function event(start, operand, opcode) {
  const row = Buffer.alloc(9);
  row.writeInt32LE(start, 0);
  row.writeInt32LE(Number(operand), 4);
  row[8] = opcode;
  return row;
}

const free = key => rows.find(([field]) => field === key)[1];
let count = 0;
for (const [regions, omitted] of [[true, false], [true, true], [false, false], [false, true]]) {
  for (const enabled of [false, true]) for (const wider of [0, 1]) for (const offset of [0, 1, 257]) {
    for (const prior of [0, 1, 5]) for (const slot of [5n, 127n, 128n, 16384n, 2n ** 31n - 1n]) {
      const kept = offset % 5;
      memory.fill(0xb7);
      api.s.value = base + frame;
      api.a.value = 0;
      wide[0] = wider;
      memory[beside + 294] = Number(regions);
      memory[beside + 363] = Number(omitted);
      memory[owner + 4] = Number(enabled);
      memory.writeBigInt64LE(slot - BigInt(kept), owner + 115);
      // Reserve exactly what the receipt asks for.
      const events = array(0, 1024, 4097, Buffer.alloc(prior * 9, 3), 9, 9 * free(0));
      const code = array(5, 1072, 12291, Buffer.alloc(offset, 65), 1, room);
      const locals = array(9, 1120, 16389, Buffer.alloc(kept * 8, 7), 8, 8 * free(9));
      const expected = Buffer.from(memory), marks = regions && !omitted;
      if (marks) {
        // global.get 11, then local.set of the new local.
        if (enabled) events(expected, Buffer.concat([event(offset, 11n, 0x23), event(offset + 2, slot, 0x21)]));
        code(expected, Buffer.from([0x23, 11, 0x21, ...unsigned(slot)]));
        const added = Buffer.alloc(8);
        added[0] = wider ? 0x7e : 0x7f;
        locals(expected, added);
      }
      assert.equal(api.x(base + beside, base + owner), marks ? slot : -1n);
      assert.equal(api.s.value, base + frame);
      assert.equal(api.a.value, 0);
      assert.equal(wide[0], wider);
      expected.set(memory.subarray(frame, frame + stack), frame);
      const at = memory.findIndex((byte, i) => byte !== expected[i]);
      assert.equal(at, -1, `regions=${regions} omitted=${omitted} recording=${enabled} offset=${offset} slot=${slot}: byte ${at}`);
      count++;
    }
  }
}
console.log(name, "passed", count, "records at -O" + wasm.optimization);
