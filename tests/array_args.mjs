// Run the optimized ci_array_args with its original table, forwarding,
// append, and cc_prefix instructions. Observe all frame bytes as well.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(0);
const mod = new WebAssembly.Module(
  expose(expose(expose(expose(raw, Number(process.argv[2])), 0, 3, "s"), 10, 3, "l"), 11, 3, "a"));
const imports = {};
for (const {module, name} of WebAssembly.Module.imports(mod)) {
  (imports[module] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
const { x: write, memory, s: sp, l: limit, a: aliases } = new WebAssembly.Instance(mod, imports).exports;
const page = memory.grow(1) * 65536;
const frame = page + 64, header = page + 511, program = page + 1024;
const types = page + 1600, table = page + 1800, bytes = page + 4096;
const mem = Buffer.from(memory.buffer), expected = Buffer.alloc(mem.length);
sp.value = frame;
limit.value = frame + 280;
assert.equal(aliases.value, 0);

function setup(prefix, rows) {
  const dst = bytes + prefix, pool = dst + 194;
  mem.fill(0xa5, page);
  mem.fill(0, header, header + 24);
  mem.writeUInt32LE(bytes, header);
  mem.writeUInt32LE(prefix, header + 4);
  mem.writeUInt32LE(pool, header + 8);
  mem.writeUInt32LE(dst, pool);
  mem.writeUInt32LE(bytes, pool + 8);
  for (let j = 0; j < prefix; ++j) mem[bytes + j] = 17 + 53 * j;
  mem.writeUInt32LE(types, program + 20);
  mem.fill(0, types, types + 24);
  mem.writeUInt32LE(table, types);
  mem.writeUInt32LE(rows, types + 4);
  return {dst, pool};
}

function check(id, prefix, kind, stored, count, length) {
  const {dst, pool} = setup(prefix, 3);
  const row = table + 180 * id;
  mem.writeBigInt64LE(kind, row);
  mem.writeBigInt64LE(count, row + 16);
  mem.writeBigInt64LE(stored, row + 72);
  mem.writeBigInt64LE(length, row + 88);
  const first = kind === 6n ? 5n : stored;
  const size = stored === 1n && length > 0n ? length :
    stored === 2n && count >= 0n ? (length > 0n ? length : 1n) : 0n;
  const fields = [first, count, size];
  const text = Buffer.from(fields.join(","));
  mem.copy(expected);
  mem.copy(expected, frame, row, row + 180);
  fields.forEach((v, j) => {
    const digits = Buffer.from(v.toString(10));
    expected.set(digits, frame + 180 + 32 * (j + 1) - digits.length);
  });
  expected.set(text, dst);
  expected.writeUInt32LE(dst + text.length, pool);
  expected.writeUInt32LE(prefix + text.length, header + 4);
  assert.equal(write(program, header, BigInt(id)), undefined);
  assert.equal(memory.buffer, mem.buffer);
  assert.equal(sp.value, frame);
  assert.equal(limit.value, frame + 280);
  assert.equal(aliases.value, 0);
  assert.deepEqual(mem.subarray(dst, dst + text.length), text);
  assert.deepEqual(mem.subarray(frame, frame + 280), expected.subarray(frame, frame + 280));
  assert(mem.equals(expected), "unexpected memory change");
}

const min = -(1n << 63n), max = -min - 1n;
const counts = [min, -10000000000n, -1n, 0n, 1n, 99n, 10000000000n, max];
let cases = 0;
for (const kind of [6n, 7n]) {
  for (const stored of [min, 1n, 2n, max]) {
    for (const count of counts) {
      for (const length of [min, 0n, 1n, 10n, max]) {
        check(cases % 3, cases % 2 ? 17 : 0, kind, stored, count, length);
        ++cases;
      }
    }
  }
}

// The subscript check precedes the first append and the row copy.
for (const [rows, id] of [[0, 0n], [3, 3n], [3, -1n], [3, 1n << 32n]]) {
  sp.value = frame;
  setup(17, rows);
  mem.copy(expected);
  assert.throws(() => write(program, header, id), /unexpected import abort/);
  assert(mem.equals(expected), "invalid index wrote memory");
}
sp.value = frame;
limit.value = frame + 279;
setup(0, 3);
mem.copy(expected);
assert.throws(() => write(program, header, 1n), /unexpected import abort/);
assert(mem.equals(expected), "short frame wrote memory");
assert.equal(sp.value, frame);
console.log("ci_array_args matched", cases, "appends and rejected four invalid indices and a short frame");
