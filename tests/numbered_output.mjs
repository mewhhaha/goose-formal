// Compare standalone type and parameter writers beside a read-only table.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(0);
const [name, id, origin, edits] = process.argv.slice(2);
const type = name === "cc_export_c_type";
assert(type || name === "cc_param");

function writer(bytes) {
  const mod = new WebAssembly.Module(
    expose(expose(expose(expose(bytes, Number(id)), 0, 3, "s"), 10, 3, "l"), 11, 3, "a"));
  const imports = {}, stopped = new Error("compiler abort");
  for (const { module, name } of WebAssembly.Module.imports(mod)) {
    (imports[module] ??= {})[name] = () => {
      if (name === "abort") throw stopped;
      throw new Error("unexpected import " + name);
    };
  }
  const { x: write, memory, s, l, a } = new WebAssembly.Instance(mod, imports).exports;
  const page = memory.grow(1) * 65536;
  const stack = 64, program = 256, header = 768, rows = 1024, output = 4099, data = 8195;
  const mem = Buffer.from(memory.buffer, page, 65536);
  return ({args, setup, text, number}, prefix, room) => {
    mem.fill(0xa5);
    mem.writeUInt32LE(page + header, program + (type ? 20 : 16));
    mem.writeUInt32LE(page + rows, header);
    mem.writeUInt32LE(setup(mem, rows), header + 4);
    const dst = data + prefix, pool = dst + room;
    mem.fill(0, output, output + 24);
    mem.writeUInt32LE(page + data, output);
    mem.writeUInt32LE(prefix, output + 4);
    mem.writeUInt32LE(page + pool, output + 8);
    mem.writeUInt32LE(page + dst, pool);
    mem.writeUInt32LE(page + data, pool + 8);
    for (let i = 0; i < prefix; ++i) mem[data + i] = 17 + 53 * i;
    const before = Buffer.from(mem);
    s.value = page + stack;
    l.value = page + stack + 72;
    const call = () => write(page + program, page + output, ...args);
    if (text === null || room < text.length) {
      assert.throws(call, e => e === stopped);
      assert.deepEqual(mem.subarray(data, dst), before.subarray(data, dst));
      assert(mem.readUInt32LE(pool) <= page + pool);
      return;
    }
    const expected = before;
    expected.write(text, dst, "ascii");
    expected.writeUInt32LE(page + dst + text.length, pool);
    expected.writeUInt32LE(prefix + text.length, output + 4);
    assert.equal(call(), undefined);
    assert.equal(memory.buffer, mem.buffer);
    assert.equal(s.value, page + stack);
    assert.equal(l.value, page + stack + 72);
    assert.equal(a.value, 0);
    // Positive values with at least three digits use two 20-byte arrays.
    // Negative ones use the signed formatter at the far end of the frame.
    if (number !== undefined) {
      const digits = number.toString();
      if (number >= 100n) {
        expected.fill(0, stack, stack + 40);
        expected.write(digits, stack + 20 - digits.length, "ascii");
      } else if (number < 0n) {
        expected.write(digits, stack + 72 - digits.length, "ascii");
      }
    }
    assert(mem.equals(expected), name + " " + args + " output " + text);
  };
}

function exported(kind, flags, count, result, external, index = 1n) {
  const setup = (mem, rows) => {
    const row = rows + 180;
    mem.writeBigInt64LE(kind, row);
    mem.writeBigInt64LE(count, row + 16);
    mem.writeBigInt64LE(flags, row + 40);
    return 2;
  };
  let text, number;
  if (index !== 1n) text = null;
  else if (kind === 1n) text = "void";
  else if (kind === 2n) text = "uint8_t";
  else if (kind === 3n) {
    number = count;
    text = (flags & 1n ? "uint" : "int") + count + "_t";
  } else if (kind === 4n) text = count === 32n ? "float" : "double";
  else if (kind === 6n) text = result ? "const uint8_t *" : external ? "gs_slice" : "GForeignSlice";
  else if (kind === 7n) text = flags & 4n ? "const void *" : "void *";
  else {
    number = index;
    text = "g_t" + index;
  }
  return {args: [index, result, external], setup, text, number};
}

function parameter(symbols, index, functionId = 0n) {
  // Reverse physical order so ordinal and table address differ.
  const setup = (mem, rows) => {
    mem.writeInt32LE(symbols.length || -1, rows + 24);
    symbols.forEach((value, i) => {
      const row = rows + 64 * (symbols.length - i);
      mem.writeInt32LE(i + 1 < symbols.length ? symbols.length - i - 1 : -1, row + 32);
      mem.writeInt32LE(value, row + 52);
    });
    return 1 + symbols.length;
  };
  const number = BigInt(symbols[Number(index)] ?? -1);
  return {args: [functionId, index], setup, text: functionId === 0n ? "g_s" + number : null, number};
}

const min = -(1n << 63n), max = (1n << 63n) - 1n;
function* examples() {
  if (type) {
    for (const kind of [1n, 2n, 3n, 4n, 5n, 6n, 7n, 8n, min, max]) {
      const counts = kind === 3n ? [min, -1n, 0n, 9n, 10n, 32n, 99n, 100n, max] : [32n, 64n];
      for (const count of counts) for (const flags of [0n, 1n, 4n, -1n]) {
        for (const bit of [0, 1]) for (const header of [0, 1]) yield exported(kind, flags, count, bit, header);
      }
    }
    for (const index of [-1n, 2n, max, 1n << 32n]) yield exported(3n, 1n, 32n, 0, 1, index);
  } else {
    for (const values of [[], [0], [-1, 21], [-2147483648, -99, 0, 10, 100, 2147483647]]) {
      for (const index of [min, -1n, max, 1n << 32n]) yield parameter(values, index);
      for (let i = 0; i <= values.length; i++) yield parameter(values, BigInt(i));
    }
    for (const index of [-1n, 2n, max, 1n << 32n]) yield parameter([7], 0n, index);
  }
}

const cases = [...examples()], run = writer(raw);
const room = type ? 26 : 23;
let success = 0, outside = 0;
for (const item of cases) for (const prefix of [0, 17]) {
  if (item.text === null) {
    run(item, prefix, room);
    outside++;
  } else {
    for (const space of new Set([item.text.length, room])) {
      run(item, prefix, space);
      success++;
    }
    run(item, prefix, item.text.length - 1);
    outside++;
  }
}
console.log(name, "matched", success, "appends and", outside, "required aborts");

for (const [label, offset, bytes] of JSON.parse(edits)) {
  const alternate = Buffer.from(raw);
  alternate.set(Buffer.from(bytes, "hex"), Number(origin) + offset);
  const other = writer(alternate);
  assert(cases.some(item => {
    try { other(item, 17, room); return false; } catch { return true; }
  }), label);
}
