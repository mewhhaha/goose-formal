// Call the proven body with the Wasm ABI. For a private function we
// expose an alias in a copy of the export section. Code bytes never change.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";

function expose(module, index) {
  let i = 8;
  function encode(n) {
    const bytes = [];
    do {
      const byte = n & 127;
      n >>>= 7;
      bytes.push(n ? byte | 128 : byte);
    } while (n);
    return bytes;
  }
  function uleb() {
    let n = 0, bit = 0, v;
    do {
      v = module[i++];
      n |= (v & 127) << bit;
      bit += 7;
    } while (v & 128);
    return n;
  }
  while (i < module.length) {
    const start = i;
    const id = module[i++];
    const size = uleb();
    if (id === 7) {
      const end = i + size;
      const count = uleb();
      const header = [...encode(count + 1), 1, 120, 0, ...encode(index)];
      return Buffer.concat([module.subarray(0, start),
        Buffer.from([7, ...encode(header.length + end - i), ...header]), module.subarray(i)]);
    }
    i += size;
  }
  throw Error("missing Wasm export table");
}

const dir = process.argv[2];
const { wasm, function: name } = JSON.parse(readFileSync(join(dir, "receipt.json")));
const original = readFileSync(join(dir, "Module.wasm"));
const exported = wasm.exports.includes(name);
const module = new WebAssembly.Module(exported ? original : expose(original, wasm.function_index));
const imports = {};
for (const dependency of WebAssembly.Module.imports(module)) {
  (imports[dependency.module] ??= {})[dependency.name] = () => {
    throw Error("unexpected import call " + dependency.name);
  };
}
const instance = new WebAssembly.Instance(module, imports);
const call = instance.exports[exported ? name : "x"];
if (name === "select") {
  assert(exported);
  for (const c of [0, 1]) for (const a of [0, 1]) for (const b of [0, 1]) {
    assert.equal(call(c, a, b), c ? a : b);
  }
} else if (["lex_digit", "cc_split_word", "is_space"].includes(name)) {
  const oracle = {lex_digit: /[0-9]/, cc_split_word: /[A-Za-z0-9_]/, is_space: /[\t-\r ]/}[name];
  for (let c = 0; c < 256; c++) {
    assert.equal(call(c), Number(oracle.test(String.fromCharCode(c))), name + "(" + c + ")");
  }
} else if (name === "opt_flip_cmp" || name === "cg_invert_comparison") {
  const flip = name === "opt_flip_cmp";
  const pairs = flip ? [[39, 40], [41, 42]] : [[19, 20], [37, 38], [39, 42], [40, 41]];
  const mapping = new Map(pairs.flatMap(([a, b]) => [[BigInt(a), BigInt(b)], [BigInt(b), BigInt(a)]]));
  const inputs = [-(1n << 63n), -1n, ...Array.from({length: 256}, (_, i) => BigInt(i)),
    (1n << 53n) + 1n, (1n << 63n) - 1n];
  for (const token of inputs) {
    assert.equal(call(token), mapping.get(token) ?? (flip ? token : 0n), name + "(" + token + ")");
  }
} else if (name === "read_i8") {
  const mem = new Uint8Array(instance.exports.memory.buffer);
  const base = mem.length - 256;
  for (let i = 0; i < 256; i++) mem[base + i] = i;
  const slice = (256n << 32n) | BigInt(base);
  for (let i = 0; i < 256; i++) {
    assert.deepEqual(call(slice, BigInt(i)), [i < 128 ? i : i - 256, 1]);
  }
  for (const i of [-1n, -(1n << 63n), 256n, (1n << 63n) - 1n]) {
    assert.deepEqual(call(slice, i), [0, 0]);
  }
} else if (name === "read_bytes" || name === "read_name") {
  const { bytes, offsets } = JSON.parse(readFileSync(0, "utf8"));
  const cases = offsets.map(BigInt);
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(actual);
  for (let len = 0; len <= bytes.length; len++) {
    const placements = wasm.record
      ? [[257, actual.length - len], [actual.length - 16, 1025]]
      : [[null, 0], [null, 1025], [null, actual.length - len]];
    for (const [record, data] of placements) {
      const slice = (BigInt(len) << 32n) | BigInt(data);
      for (const mem of [actual, expected]) {
        mem.set(bytes.slice(0, len), data);
        if (wasm.record) mem.writeBigUInt64LE(slice, record);
      }
      for (const at of cases) for (const size of cases) {
        const ok = at >= 0n && size >= 0n && at + size <= len;
        let returned = ok ? size : 0n;
        if (ok && name === "read_name") {
          const zero = bytes.indexOf(0, Number(at));
          if (zero !== -1 && BigInt(zero) < at + size) returned = BigInt(zero) - at;
        }
        const want = ok ? (returned << 32n) | (BigInt(data) + at) : BigInt(data);
        if (wasm.record) {
          actual.writeBigInt64LE(at, record + 8);
          expected.writeBigInt64LE(ok ? at + size : at, record + 8);
        }
        const answer = wasm.record ? call(record, size) : call(slice, at, size);
        assert.deepEqual(answer, [want, Number(ok)], `view at ${at} size ${size} in ${len}`);
        assert.equal(instance.exports.memory.buffer, memory);
        assert(actual.equals(expected), `memory mismatch at ${at} size ${size} in ${len}`);
      }
    }
  }
  if (name === "read_name") {
    // Exercise a long-running loop with the field ending at the last
    // accessible byte. Its cursor consumes even the padding after NUL.
    const length = 4097, base = actual.length - length, record = 513;
    const slice = (BigInt(length) << 32n) | BigInt(base);
    for (const beforeZero of [length, length - 1, 257, 0]) {
      for (const mem of [actual, expected]) {
        mem.fill(255, base);
        if (beforeZero < length) mem[base + beforeZero] = 0;
        if (wasm.record) mem.writeBigUInt64LE(slice, record);
      }
      if (wasm.record) {
        actual.writeBigInt64LE(0n, record + 8);
        expected.writeBigInt64LE(BigInt(length), record + 8);
      }
      const answer = wasm.record ? call(record, BigInt(length)) : call(slice, 0n, BigInt(length));
      assert.deepEqual(answer, [(BigInt(beforeZero) << 32n) | BigInt(base), 1]);
      assert(actual.equals(expected));
    }
  }
} else if (name === "read_u8" && wasm.record) {
  const { bytes, offsets } = JSON.parse(readFileSync(0, "utf8"));
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(actual);
  for (let size = 0; size <= bytes.length; ++size) {
    for (const [record, data] of [[257, actual.length - size], [actual.length - 16, 1025]]) {
      for (const mem of [actual, expected]) {
        mem.set(bytes.slice(0, size), data);
        mem.writeBigUInt64LE((BigInt(size) << 32n) | BigInt(data), record);
      }
      for (const offset of offsets.map(BigInt)) {
        actual.writeBigInt64LE(offset, record + 8);
        const ok = offset >= 0n && offset < size;
        const want = ok ? [bytes[Number(offset)], 1] : [0, 0];
        expected.writeBigInt64LE(ok ? offset + 1n : offset, record + 8);
        assert.deepEqual(call(record), want);
        assert.equal(instance.exports.memory.buffer, memory);
        assert(actual.equals(expected), `memory mismatch at record ${record}, offset ${offset}`);
      }
    }
  }
} else if (name === "read_u8") {
  const { bytes, offsets } = JSON.parse(readFileSync(0, "utf8"));
  const mem = new Uint8Array(instance.exports.memory.buffer);
  const output = [];
  for (let size = 0; size <= bytes.length; ++size) {
    for (const address of [0, 1025, mem.length - size]) {
      // The final placement makes an access at size trap in the engine.
      mem.set(bytes.slice(0, size), address);
      const slice = (BigInt(size) << 32n) | BigInt(address);
      for (const offset of offsets.map(BigInt)) {
        const answer = call(slice, offset);
        const expected = offset >= 0n && offset < size ? [bytes[Number(offset)], 1] : [0, 0];
        assert.deepEqual(answer, expected, `read_u8 at ${address} size ${size} offset ${offset}`);
        if (address === 0) output.push(...answer);
      }
    }
  }
  process.stdout.write(Buffer.from(output));
} else {
  assert.equal(name, "range_ok");
  const values = JSON.parse(readFileSync(0, "utf8")).map(BigInt);
  let result = "";
  for (let n = 0n; n <= 16n; ++n) {
    for (const a of values) for (const b of values) {
      const first = call(n << 32n, a, b);
      assert.equal(first, call((n << 32n) | 1024n, a, b));
      result += first;
    }
  }
  process.stdout.write(result);
}
