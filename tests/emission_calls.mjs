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
// A receipt of the procedure rule states its reservations per table.
const rowBytes = wasm.procedure ? 9 * wasm.procedure.rows.find(([field]) => field === 0)[1] : wasm.reserved_row_bytes;
const stack = wasm.procedure ? wasm.procedure.stack : wasm.scratch_bytes;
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
const call = number => [16, ...unsigned(number)];
const programs = {
  cg_sp_dropnode: ([start, tree, node], wide) => [...programs.cg_sp_node_ptr([start, node], wide),
    read(tree), [41, 3, 16], [55, 3, 8], read(tree), read(node), [55, 3, 16]],
  cg_wire_advance: ([cursor, amount], wide) => [read(cursor),
    [wide ? 66 : 65, ...signed(wide ? amount : BigInt.asIntN(32, amount))], [wide ? 124 : 106], write(cursor)],
  cg_sp_node_ptr: ([start, node], wide) => [read(start), read(node), [66, 9, 134], ...(wide ? [[124]] : [[167], [106]])],
  cg_restore_publications: ([mark]) => mark < 0n ? [] : [read(mark), [36, 11]],
  // The slot comes from the record, and an offset of zero adds nothing.
  cg_frame_address: ([offset], wide, slot) => [read(slot), ...(offset === 0n ? [] :
    [[wide ? 66 : 65, ...signed(wide ? offset : BigInt.asIntN(32, offset))], [wide ? 124 : 106]])],
  // The last instruction calls one of two functions of the module.
  cg_sp_call_newnode: ([checked, at], wide, slot, [plain, guarded]) =>
    [read(0n), ...(checked ? [read(1n), read(at), call(guarded)] : [call(plain)])],
  cg_sp_call_2: ([left, right, plain, guarded, checked, at]) =>
    [read(0n), ...(checked ? [read(1n)] : []), read(left), read(right), ...(checked ? [read(at), call(guarded)] : [call(plain)])],
  cg_sp_call_delete: ([path, head, index, checked, at], wide, slot, [plain, guarded]) =>
    [read(0n), ...(checked ? [read(1n)] : []), read(path), read(head), read(index),
      ...(checked ? [read(at), call(guarded)] : [call(plain)])],
};
// These functions get a second record that they only read. The numbers of
// the functions that they call stand at these offsets.
const NUMBERS = {cg_sp_call_newnode: [500, 588], cg_sp_call_2: [], cg_sp_call_delete: [516, 604]};
const other = 40000, beside = name in NUMBERS;
// This function also reads its slot from the record and notes that it did.
const FRAME = 172, USED = 188, framed = name === "cg_frame_address";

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
function check(args, {enabled, wide, offset, prior, params, slot = 0n, used = 0, numbers = []}) {
  memory.fill(0xb7);
  whole[WIDE] = Number(wide);
  api.s.value = base + frame;
  api.a.value = 0;
  memory[owner + 4] = Number(enabled);
  memory.writeBigInt64LE(params, owner + 115);
  if (framed) {
    memory.writeBigInt64LE(slot, owner + FRAME);
    memory[owner + USED] = used;
  }
  (NUMBERS[name] ?? []).forEach((at, i) => memory.writeBigInt64LE(numbers[i], other + at));
  // Reserve exactly what the receipt asks for.
  const event = array(0, 1024, 4097, prior, 9, rowBytes);
  const emit = array(5, 1072, 8195, offset, 1, wasm.spare_bytes);
  array(9, 1120, 16389, 3, 8, 32);
  const expected = Buffer.from(memory), rows = [], code = [];
  for (const part of programs[name](args, wide, slot, numbers)) {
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
  if (framed) expected[owner + USED] = 1;
  event(expected, rows);
  emit(expected, code);
  assert.equal(api.x(...(beside ? [base + other] : []), base + owner, ...args), undefined);
  assert.equal(api.s.value, base + frame);
  assert.equal(api.a.value, 0);
  expected.set(memory.subarray(frame, frame + stack), frame);
  const at = memory.findIndex((byte, i) => byte !== expected[i]);
  assert.equal(at, -1, `${name}(${args}) wide=${wide} recording=${enabled} offset=${offset}: page byte ${at}`);
  count++;
}

const slots = [0n, 6n, 7n, 127n, 128n, 16384n, 2147483647n, -1n, -2147483648n];
const values = !name.startsWith("cg_sp_")
  ? [0n, 63n, 64n, -64n, -65n, 8191n, 8192n, -8193n, 2147483648n, -(1n << 63n), (1n << 63n) - 1n] : slots;
for (const enabled of [false, true]) for (const wide of [false, true]) {
  for (const [offset, prior, params] of [[0, 0, 7n], [3, 5, 0n], [257, 2, 128n]]) {
    if (beside) {
      const targets = [0n, 127n, 128n, 16383n, 16384n, 2147483648n, (1n << 63n) - 1n, -1n];
      for (const checked of [0, 1]) for (const at of slots) for (const [i, target] of targets.entries()) {
        const numbers = [target, targets[(i + 3) % targets.length]], turn = n => slots[(i + n) % slots.length];
        const args = {cg_sp_call_newnode: [], cg_sp_call_2: [turn(1), turn(4), ...numbers],
          cg_sp_call_delete: [turn(1), turn(4), turn(6)]}[name];
        check([...args, checked, at], {enabled, wide, offset, prior, params, numbers});
      }
      continue;
    }
    for (const first of slots) for (const second of values) {
      if (framed) check([second], {enabled, wide, offset, prior, params, slot: first, used: count % 2});
      else if (name === "cg_restore_publications") { if (second === 0n) check([first], {enabled, wide, offset, prior, params}); }
      else if (name === "cg_sp_dropnode") check([first, second, slots[count % slots.length]], {enabled, wide, offset, prior, params});
      else check([first, second], {enabled, wide, offset, prior, params});
    }
  }
}
console.log(name, "passed", count, "sequences of instructions at -O" + wasm.optimization);
