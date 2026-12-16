// Exercise the compiler's own emitters with disjoint inline arrays. The
// expected events and bytecode use the Wasm encoding, independently of
// both the captured IR and the interpreter's symbolic storage model.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

const folder = process.argv[2];
// The compiler command supplies a fresh binding before elaborating proofs.
// Standalone regression tests use the member's checked binding instead.
const probe = process.argv[3] === "--probe";
if (probe) {
  process.on("uncaughtException", error => {
    console.error(error.message);
    process.exitCode = 1;
  });
}
const {function: name, wasm} = JSON.parse(readFileSync(probe ? 0 : join(folder, "receipt.json")));
let bytes = readFileSync(join(folder, "Module.wasm"));
for (const [index, kind, key] of [[wasm.function_index, 0, "x"], [0, 3, "s"], [10, 3, "l"], [11, 3, "a"]]) {
  bytes = expose(bytes, index, kind, key);
}
const module = new WebAssembly.Module(bytes);
const imports = {};
for (const {module: namespace, name} of WebAssembly.Module.imports(module)) {
  (imports[namespace] ??= {})[name] = () => { throw Error(name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
const base = api.memory.grow(1) * 65536;
const frame = 60000, owner = 31, stack = base + frame;
const memory = Buffer.from(api.memory.buffer, base, 65536);
api.l.value = base + 65536;

function unsigned(value) {
  let n = BigInt.asUintN(64, value);
  const bytes = [];
  do {
    const digit = Number(n & 127n);
    n >>= 7n;
    bytes.push(n ? digit | 128 : digit);
  } while (n);
  return Buffer.from(bytes);
}

function array(field, header, data, length, stride, capacity) {
  const end = data + length * stride;
  const pool = end + capacity;
  memory.writeUInt32LE(base + header, owner + field);
  memory.fill(0, header, header + 24);
  memory.writeUInt32LE(base + data, header);
  memory.writeUInt32LE(length, header + 4);
  memory.writeUInt32LE(base + pool, header + 8);
  memory.fill(0, pool, pool + 16);
  memory.writeUInt32LE(base + end, pool);
  memory.writeUInt32LE(base + data, pool + 8);
  for (let i = data; i < end; i++) memory[i] = (i * 13 + 19) & 255;
  return (expected, payload) => {
    assert.equal(payload.length % stride, 0);
    assert.ok(payload.length <= capacity);
    expected.set(payload, end);
    expected.writeUInt32LE(length + payload.length / stride, header + 4);
    expected.writeUInt32LE(base + end + payload.length, pool);
  };
}

let count = 0;
function check(enabled, offset, prior, op, arg, args, params = 7n) {
  const allocate = name === "cg_save" || name === "cg_tee";
  const indexed = name === "cg_get" || name === "cg_set";
  const localCount = allocate ? Number(arg - params) : prior;
  memory.fill(0xb7);
  api.s.value = stack;
  api.a.value = 0;
  memory[owner + 4] = Number(enabled);
  memory.writeBigInt64LE(params, owner + 115);
  const extra = prior ? 23 : 0;
  const event = array(0, 1024, 4097, prior, 9, 9 + extra);
  const emit = array(5, 1072, 8195, offset, 1, (wasm.spare_bytes ?? 0) + extra);
  const local = array(9, 1120, 16389, localCount, 8, 8 + extra);
  const expected = Buffer.from(memory);
  if (enabled && (!indexed || arg >= params)) {
    const row = Buffer.alloc(9);
    row.writeInt32LE(offset, 0);
    row.writeInt32LE(Number(arg), 4);
    row[8] = op;
    event(expected, row);
  }
  if (name !== "cg_record") {
    const operand = name === "cg_control" ? Buffer.alloc(0) : unsigned(arg);
    emit(expected, Buffer.concat([Buffer.from([op]), operand]));
  }
  if (allocate) {
    const word = Buffer.alloc(8);
    word.writeBigInt64LE(args[0]);
    local(expected, word);
  }
  const diagnostic = `${name} (recording=${enabled}, code length=${offset}, events=${prior}, operand=${arg}, params=${params})`;
  assert.equal(api.x(base + owner, ...args), allocate ? arg : undefined, diagnostic);
  assert.equal(api.s.value, stack, diagnostic);
  assert.equal(api.a.value, 0, diagnostic);
  expected.set(memory.subarray(frame, frame + wasm.scratch_bytes), frame);
  const mismatch = memory.findIndex((byte, i) => byte !== expected[i]);
  if (mismatch !== -1) {
    const hex = byte => "0x" + byte.toString(16).padStart(2, "0");
    const where = mismatch === 8195 + offset ? "opcode" : "byte at page offset " + mismatch;
    throw Error(`${diagnostic} expected ${where} ${hex(expected[mismatch])}, got ${hex(memory[mismatch])}`);
  }
  count++;
}

for (const enabled of [false, true]) {
  for (const [offset, prior] of [[0, 0], [3, 5], [257, 2]]) {
    switch (name) {
      case "cg_record":
        for (const [op, arg] of [[0, 0n], [32, 127n], [33, 128n], [254, -2147483648n], [255, 2147483647n]]) {
          check(enabled, offset, prior, op, arg, [BigInt(op), arg]);
        }
        break;
      case "cg_control":
        for (const op of [0, 2, 11, 128, 255]) check(enabled, offset, prior, op, 0n, [BigInt(op)]);
        break;
      case "cg_get":
      case "cg_set":
        for (const arg of [0n, 6n, 7n, 127n, 128n, 16383n, 16384n, 2147483647n, -2147483648n, -1n]) {
          check(enabled, offset, prior, name === "cg_get" ? 32 : 33, arg, [arg]);
        }
        break;
      case "cg_save":
      case "cg_tee":
        for (const slot of [-1n, 0n, 127n, 128n, 16383n, 16384n, 2147483647n]) {
          const params = slot > 4n ? slot - 4n : slot;
          check(enabled, offset, prior, name === "cg_save" ? 33 : 34, slot, [prior ? 126n : 127n], params);
        }
        break;
      default: throw Error("unknown emitter " + name);
    }
  }
}
if (probe || process.argv[3] === "--json") {
  console.log(JSON.stringify({name, count, optimization: wasm.optimization}));
} else {
  console.log(name, "passed", count, "compiler emission cases at -O" + wasm.optimization);
}
