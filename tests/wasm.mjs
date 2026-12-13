// Call the proven body with the Wasm ABI. For a private function we
// expose an alias in a copy of the export section. Code bytes never change.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";

function expose(module, index) {
  let i = 8;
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
      // The pinned library has a small export list and function index.
      const count = uleb();
      assert(size + 4 < 128 && count + 1 < 128 && index < 128);
      return Buffer.concat([module.subarray(0, start),
        Buffer.from([7, size + 4, count + 1, 1, 120, 0, index]), module.subarray(i)]);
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
