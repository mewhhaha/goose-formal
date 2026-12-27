// Exercise a pinned decimal writer with its real arena and stack globals.
import assert from "node:assert/strict";
import { expose } from "./expose.mjs";

export function decimalWriter(raw, index, frame) {
  const mod = new WebAssembly.Module(
    expose(expose(expose(expose(raw, index), 0, 3, "s"), 10, 3, "l"), 11, 3, "a"));
  const imports = {}, exhausted = new Error("compiler abort");
  for (const { module, name } of WebAssembly.Module.imports(mod)) {
    (imports[module] ??= {})[name] = () => {
      if (name === "abort") throw exhausted;
      throw new Error("unexpected import " + name);
    };
  }
  const { x: write, memory, s, l, a } = new WebAssembly.Instance(mod, imports).exports;
  const page = memory.grow(1) * 65536;
  const sp = page + 64, header = page + 257, data = page + 513;
  const mem = Buffer.from(memory.buffer), expected = Buffer.alloc(mem.length);
  l.value = sp + frame;
  assert.equal(a.value, 0);

  return (value, prefix, emitted, scratch, room = 20) => {
    assert(emitted.length <= 20 && room >= 0);
    const dst = data + prefix, pool = dst + room, end = dst + emitted.length;
    // An abort may skip the epilogue or follow a one-byte push. Start
    // every case with a fresh frame, prefix, cursor and region limit.
    s.value = sp;
    mem.fill(0xa5, page);
    mem.fill(0, header, header + 24);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(prefix, header + 4);
    mem.writeUInt32LE(pool, header + 8);
    mem.writeUInt32LE(dst, pool);
    mem.writeUInt32LE(data, pool + 8);
    for (let i = 0; i < prefix; ++i) mem[data + i] = 17 + 53 * i;
    if (end > pool) {
      // A trap or an accidental out-of-bounds access is not a call to abort.
      const prior = Buffer.from(mem.subarray(data, dst));
      assert.throws(() => write(header, value), e => e === exhausted);
      assert.equal(memory.buffer, mem.buffer);
      assert.equal(a.value, 0);
      assert.equal(l.value, sp + frame);
      assert.deepEqual(mem.subarray(data, dst), prior);
      assert(mem.readUInt32LE(pool) <= pool);
      return;
    }
    mem.copy(expected);
    expected.set(emitted, dst);
    expected.writeUInt32LE(end, pool);
    expected.writeUInt32LE(end - data, header + 4);
    assert.equal(write(header, value), undefined);
    assert.equal(memory.buffer, mem.buffer);
    assert.equal(s.value, sp);
    assert.equal(l.value, sp + frame);
    assert.equal(a.value, 0);
    assert.equal(mem.readUInt32LE(header + 4), end - data);
    assert.equal(mem.readUInt32LE(pool), end);
    assert.deepEqual(mem.subarray(dst, end), emitted);
    if (scratch === undefined) {
      // The released signed writer frame is outside its output check.
      assert(mem.subarray(0, sp).equals(expected.subarray(0, sp)));
      assert(mem.subarray(sp + frame).equals(expected.subarray(sp + frame)));
    } else {
      if (scratch.length) {
        // The second 20-byte local of cc_u64 initializes the first.
        expected.fill(0, sp, sp + 40);
        expected.set(scratch, sp + 20 - scratch.length);
      }
      assert(mem.equals(expected), `cc_u64(${value}) with prefix ${prefix} and room ${room}`);
    }
  };
}

export function checkCapacity(name, values, write) {
  const sizes = new Set();
  let short = 0, exact = 0, spare = 0;
  for (const value of values) {
    const bytes = Buffer.from(value.toString(10), "ascii");
    sizes.add(bytes.length);
    for (const prefix of [0, 17]) {
      for (const room of new Set([0, bytes.length - 1, bytes.length, 20, 64])) {
        write(value, prefix, bytes, room);
        if (room < bytes.length) ++short;
        else if (room === bytes.length) ++exact;
        else ++spare;
      }
    }
  }
  assert.deepEqual([...sizes].sort((a, b) => a - b), Array.from({length: 20}, (_, i) => i + 1));
  assert.equal(exact, 2 * values.size);
  console.log(name, exact, "exact fits,", spare, "appends with room left,", short, "required aborts");
}
