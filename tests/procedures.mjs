// Run a compiled function that begins or ends a labelled block. The expected event,
// byte and label count are written here by hand, independently of the
// captured source and of the interpreter.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

const folder = process.argv[2];
const {function: name, wasm} = JSON.parse(readFileSync(join(folder, "receipt.json")));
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
const owner = 31, frame = 60000, {plan, stack, room, rows} = wasm.procedure;
api.l.value = base + 65536;
assert(["cg_begin", "cg_end"].includes(name));
const begins = name === "cg_begin", serials = begins ? [0n, 41n, 2n ** 63n - 2n] : [0n];
const operands = begins ? [[0x02n, 0x40n], [0x03n, 0x7en], [255n, -64n], [0n, 2n ** 40n + 5n]] : [[]];
assert.equal(typeof plan, "string");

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

let count = 0;
for (const enabled of [false, true]) for (const offset of [0, 1, 257]) {
  for (const prior of [0, 1, 5]) for (const labels of [1, 2, 9]) for (const serial of serials) for (const given of operands) {
    memory.fill(0xb7);
    api.s.value = base + frame;
    api.a.value = 0;
    memory[owner + 4] = Number(enabled);
    memory.writeBigInt64LE(serial, owner + 123);
    // Reserve exactly what the receipt asks for.
    const event = array(0, 1024, 4097, Buffer.alloc(prior * 9, 3), 9, 9 * rows.find(([field]) => field === 0)[1]);
    const emit = array(5, 1072, 12291, Buffer.alloc(offset, 65), 1, room);
    const header = 1120, data = 16389, kept = Buffer.alloc(labels * 8, 7);
    const spare = begins ? 8 * rows.find(([field]) => field === 21)[1] : 0;
    const label = array(21, header, data, kept, 8, spare);
    const expected = Buffer.from(memory), row = Buffer.alloc(9);
    row.writeInt32LE(offset, 0);
    const code = begins ? Buffer.from(given.map(value => Number(value & 255n))) : Buffer.of(0x0b);
    row[8] = code[0];
    event(expected, enabled ? row : Buffer.alloc(0));
    emit(expected, code);
    if (begins) {
      const added = Buffer.alloc(8);
      added.writeBigInt64LE(serial + 1n);
      label(expected, added);
      added.copy(expected, owner + 123);
    } else {
      // The last label is only cut off. Its bytes stay where they are.
      expected.writeUInt32LE(labels - 1, header + 4);
      expected.writeUInt32LE(base + data + 8 * (labels - 1), data + kept.length);
    }
    assert.equal(api.x(base + owner, ...given), begins ? serial + 1n : undefined);
    assert.equal(api.s.value, base + frame);
    assert.equal(api.a.value, 0);
    expected.set(memory.subarray(frame, frame + stack), frame);
    const at = memory.findIndex((byte, i) => byte !== expected[i]);
    assert.equal(at, -1, `${name} recording=${enabled} offset=${offset} labels=${labels}: page byte ${at}`);
    count++;
  }
}
console.log(name, "passed", count, "records at -O" + wasm.optimization);
