// Run compiler functions that write several instructions through one
// record. The expected events and bytes come from the Wasm encoding,
// independently of the captured source and of the interpreter.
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
const whole = Buffer.from(api.memory.buffer), memory = whole.subarray(base, base + 65536);
const WIDE = 23118, owner = 31, frame = 60000;
api.l.value = base + 65536;

function unsigned(value) {
  let n = BigInt.asUintN(64, value);
  const out = [];
  do {
    const digit = Number(n & 127n);
    n >>= 7n;
    out.push(n ? digit | 128 : digit);
  } while (n);
  return out;
}

function signed(n) {
  const out = [];
  for (;;) {
    const digit = Number(n & 127n);
    n >>= 7n;
    if (n === (digit & 64 ? -1n : 0n)) return [...out, digit];
    out.push(digit | 128);
  }
}

// Each part is either an access, which may add an event, or plain bytes.
const read = slot => ({event: 32, slot}), write = slot => ({event: 33, slot});
const programs = {
  cg_wire_advance: ([cursor, amount], wide) => [read(cursor),
    [wide ? 66 : 65, ...signed(wide ? amount : BigInt.asIntN(32, amount))], [wide ? 124 : 106], write(cursor)],
  cg_sp_node_ptr: ([start, node], wide) => [read(start), read(node), [66, 9, 134], ...(wide ? [[124]] : [[167], [106]])],
};

function array(field, header, data, length, stride, capacity) {
  const end = data + length * stride, pool = end + capacity;
  memory.writeUInt32LE(base + header, owner + field);
  memory.fill(0, header, header + 24);
  memory.writeUInt32LE(base + data, header);
  memory.writeUInt32LE(length, header + 4);
  memory.writeUInt32LE(base + pool, header + 8);
  memory.fill(0, pool, pool + 16);
  memory.writeUInt32LE(base + end, pool);
  memory.writeUInt32LE(base + data, pool + 8);
  return (expected, payload) => {
    assert.ok(payload.length % stride === 0 && payload.length <= capacity);
    expected.set(payload, end);
    expected.writeUInt32LE(length + payload.length / stride, header + 4);
    expected.writeUInt32LE(base + end + payload.length, pool);
  };
}

let count = 0;
function check(args, {enabled, wide, offset, prior, params}) {
  memory.fill(0xb7);
  whole[WIDE] = Number(wide);
  api.s.value = base + frame;
  api.a.value = 0;
  memory[owner + 4] = Number(enabled);
  memory.writeBigInt64LE(params, owner + 115);
  // Reserve exactly what the receipt asks for.
  const event = array(0, 1024, 4097, prior, 9, wasm.reserved_row_bytes);
  const emit = array(5, 1072, 8195, offset, 1, wasm.spare_bytes);
  array(9, 1120, 16389, 3, 8, 32);
  const expected = Buffer.from(memory), rows = [], code = [];
  for (const part of programs[name](args, wide)) {
    if (Array.isArray(part)) { code.push(...part); continue; }
    if (enabled && part.slot >= params) {
      const row = Buffer.alloc(9);
      row.writeInt32LE(offset + code.length, 0);
      row.writeInt32LE(Number(part.slot), 4);
      row[8] = part.event;
      rows.push(...row);
    }
    code.push(part.event, ...unsigned(part.slot));
  }
  event(expected, rows);
  emit(expected, code);
  assert.equal(api.x(base + owner, ...args), undefined);
  assert.equal(api.s.value, base + frame);
  assert.equal(api.a.value, 0);
  expected.set(memory.subarray(frame, frame + wasm.scratch_bytes), frame);
  const at = memory.findIndex((byte, i) => byte !== expected[i]);
  assert.equal(at, -1, `${name}(${args}) wide=${wide} recording=${enabled} offset=${offset}: page byte ${at}`);
  count++;
}

const slots = [0n, 6n, 7n, 127n, 128n, 16384n, 2147483647n, -1n, -2147483648n];
const values = name === "cg_wire_advance"
  ? [0n, 63n, 64n, -64n, -65n, 8191n, 8192n, -8193n, 2147483648n, -(1n << 63n), (1n << 63n) - 1n] : slots;
for (const enabled of [false, true]) for (const wide of [false, true]) {
  for (const [offset, prior, params] of [[0, 0, 7n], [3, 5, 0n], [257, 2, 128n]]) {
    for (const first of slots) for (const second of values) {
      check([first, second], {enabled, wide, offset, prior, params});
    }
  }
}
console.log(name, "passed", count, "sequences of instructions at -O" + wasm.optimization);
