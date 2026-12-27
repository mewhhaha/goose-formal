// Run the optimized caller and its real alias resolvers. Replace only
// diagnose, recording its arguments and the live frame inside Program.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const [index, start, end] = process.argv.slice(2, 5).map(Number);
const external = process.argv[5] === "validation_extern_diagnostic";
const source = readFileSync(0);
const store = (op, x, at) => [0x20, 0, op, x, 0x36, 2, at];
const view = (x, at) => [0x20, 0, 0x20, x, 0x37, 3, at];
const record = [
  ...store(0x20, 0, 64), ...view(1, 68), ...view(2, 76),
  ...store(0x23, 0, 84), ...store(0x23, 3, 88),
  0x20, 0, 0x20, 0, 0x28, 2, 92, 0x41, 1, 0x6a, 0x36, 2, 92,
];
assert(record.length < end - start && source[end - 1] === 11);
source.fill(1, start, end - 1); // nop
source.set(record, start);
const body = expose(expose(expose(source, index), 0, 3, "s"), 3, 3, "n");
const module = new WebAssembly.Module(expose(expose(body, 9, 3, "e"), 11, 3, "a"));
const imports = {};
for (const { module: host, name } of WebAssembly.Module.imports(module)) {
  (imports[host] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
const { x, memory, s, n, e, a } = new WebAssembly.Instance(module, imports).exports;
assert.equal(x.length, external ? 4 : 5);
const frame = s.value, channel = n.value;
const edge = i => new DataView(memory.buffer).getUint32(e.value + 4 * i, true);
const low = edge(channel), high = edge(channel + 1);
assert(frame + 48 <= low && high - low > 8192);
memory.grow(Math.max(0, Math.ceil(high / 65536) - memory.buffer.byteLength / 65536));
const base = memory.grow(2) * 65536, bytes = Buffer.from(memory.buffer);
const p = base + 13, text = p + 401, tokens = text + 48, data = tokens + 223, rows = data + 197;
const nodes = tokens + 48, members = rows + 200;
const ids = [-1, 0, 1, 2, 3, 4, -(2 ** 31), 2 ** 31 - 1];
const input = Buffer.from([240, 1, 0, 255, 7, 42, 64]);
const ranges = [[0, 0], [1, 4], [4, 7], [0, 7]];
const slice = (ptr, length) => BigInt(length) << 32n | BigInt(ptr);
const small = Buffer.from("token `"), empty = Buffer.alloc(0), suffix = Buffer.from([96, 0]);
const large = Buffer.alloc(4097, 97);
const cases = external
  ? [[-1, empty], [-(2 ** 62), suffix], [0, input], [7, empty], [2, suffix], [4, large]]
  : [[empty, empty], [small, empty], [small, suffix], [large, suffix]];
const part = i => ranges[i] ? input.subarray(...ranges[i]) : empty;
let runs = 0;
for (const [left, right] of cases) {
  for (const [k, i] of (external ? ids : [-1, 0, 1, 2, 3, 4, -(2 ** 62), 2 ** 62]).entries()) {
    const prefix = members + 700;
    // In one case reason borrows the same bytes as both token lookups.
    const ending = right === input ? data : prefix + (external ? 0 : left.length) + 173;
    const token = external ? BigInt(i) : (1n << 61n) + BigInt(runs);
    bytes.fill(0x56, base);
    bytes.writeUInt32LE(text, p);
    bytes.writeUInt32LE(tokens, p + 12);
    bytes.writeUInt32LE(0, p + 92);
    for (const [header, addr, size] of [[text, data, input.length], [tokens, rows, ranges.length]]) {
      bytes.fill(0, header, header + 24);
      bytes.writeUInt32LE(addr, header);
      bytes.writeUInt32LE(size, header + 4);
    }
    input.copy(bytes, data);
    if (external) {
      bytes.writeUInt32LE(nodes, p + 16);
      bytes.fill(0, nodes, nodes + 24);
      bytes.writeUInt32LE(members, nodes);
      bytes.writeUInt32LE(ids.length, nodes + 4);
      ids.forEach((value, j) => bytes.writeInt32LE(value, members + j * 64 + 20));
    } else {
      left.copy(bytes, prefix);
    }
    right.copy(bytes, ending);
    ranges.forEach(([lo, hi], j) => {
      bytes.writeInt32LE(lo, rows + j * 32 + 8);
      bytes.writeInt32LE(hi, rows + j * 32 + 12);
    });
    const expected = Buffer.from(bytes);
    const msg = external
      ? Buffer.concat([Buffer.from("extern fn "), part(i),
          ...(left >= 0 ? [Buffer.from(": parameter "), part(ids[left])] : []), Buffer.from(": "), right])
      : Buffer.concat([left, part(i), right]);
    expected.writeUInt32LE(p, p + 64);
    expected.writeBigInt64LE(token, p + 68);
    expected.writeBigUInt64LE(slice(low, msg.length), p + 76);
    expected.writeUInt32LE(frame + 24, p + 84);
    expected.writeUInt32LE(channel + 1, p + 88);
    expected.writeUInt32LE(1, p + 92);
    if (external) x(p, BigInt(k), BigInt(left), slice(ending, right.length));
    else x(p, token, slice(prefix, left.length), BigInt(i), slice(ending, right.length));
    assert.equal(memory.buffer, bytes.buffer);
    assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
    assert.equal(bytes.readUInt32LE(frame), low);
    assert.equal(bytes.readUInt32LE(frame + 4), msg.length);
    assert.equal(bytes.readUInt32LE(high - 16), low + msg.length);
    assert(bytes.subarray(low, low + msg.length).equals(msg));
    for (const [a, b] of [[0, frame], [frame + 24, low], [low + msg.length, high - 16], [high, bytes.length]]) {
      assert(bytes.subarray(a, b).equals(expected.subarray(a, b)), "memory or call arguments");
    }
    runs++;
  }
}
console.log(process.argv[5] ?? "diag_tok_err", "matched", runs, "messages and restored the stack and channel");
