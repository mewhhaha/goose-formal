import assert from "node:assert/strict";
import { checkReceiver } from "../tools/receiver.mjs";

// Explicit decisions and the set of rows a fresh size query must publish.
// The fixed array exercises a direct child only in the image search.
const pad = 1n << 19n, root = 1n << 43n, variable = 1n << 31n;
const field = (type, next = -1, flags = 0n) => ({type, next, flags});
const nodes = [
  {kind: 5, flags: 0n, first: 1}, field(99, 2, pad), field(0, 3), field(1),
  {kind: 5, flags: root, first: 5}, field(9, 6), field(9),
  {kind: 5, flags: 0n, first: 8}, field(0, 9), field(99),
  {kind: 5, flags: 0n, first: 11}, field(1, 99),
];
const cases = [
  [{kind: 3, storage: 0}, 0, 0],
  [{kind: 3, storage: 1}, 1, 1],
  [{kind: 7, length: -1}, 0, 0],
  [{kind: 7, length: 0}, 1, 1],
  [{kind: 5, array: 0, element: 1}, 0, 1],
  [{kind: 5, array: 1, element: 99}, 1, 1],
  [{kind: 5, array: 2, count: -1, element: 99}, 1, 1],
  [{kind: 5, array: 2, count: 0, element: 2}, 0, 0],
  [{kind: 5, array: 3, element: 4}, 2, 1],
  [{kind: 8, declaration: 0}, 1, 1, [0, 1]],
  [{kind: 8, declaration: 4}, 2, 1, [0, 1, 9]],
  [{kind: 9, declaration: 0, flags: 0n}, 0, 1],
  [{kind: 9, declaration: -1, flags: variable}, 1, 1],
  [{kind: 9, declaration: -1, flags: 0n}, 0, 0],
  [{kind: 8, declaration: -1}, 0, 0],
  [{kind: 8, declaration: 7}, null, null],
  [{kind: 8, declaration: 10}, null, 1], // Early hit skips a bad next link.
  [{kind: 8, declaration: 99}, null, null],
  [{kind: 5, array: 0, element: 99}, 0, null],
  [{kind: 9, declaration: 99, flags: variable}, null, 1],
];

export function recursiveLayout(name, call, memory, programTables, signature, wasm) {
  const size = name === "cc_size_class";
  assert(wasm.recursive);
  assert.equal(wasm.calls.filter(([i]) => i === wasm.function_index).length, size ? 1 : 2);
  let queries = 0, faults = 0;
  function check(i, hit, fresh) {
    const types = cases.map(([row], k) => ({
      ...row, memoId: fresh ? k : -1,
      memoFlags: fresh ? 0x513579ac | (k === i ? hit : 0) : -1,
    }));
    const {p, bytes} = programTables(nodes, types, []);
    const address = k => bytes.readUInt32LE(bytes.readUInt32LE(p + k));
    const addresses = {nodes: address(16), types: address(20)};
    if (size) checkReceiver({signature, wasm}, memory, p, {addresses});
    const expected = Buffer.from(bytes);
    const [, level, image, published = []] = cases[i] ?? [];
    const answer = size ? (i < 0 ? 0 : hit ? hit - 1 : level) : image;
    const run = () => call(p, BigInt(i));
    if (answer == null) {
      assert.throws(run, /unreachable|unexpected import call/);
      ++faults;
      return;
    }
    if (size && !hit && i >= 0) {
      for (const k of [...published, i]) {
        const tag = addresses.types + k * 180 + 160;
        expected.writeInt32LE(k, tag);
        expected.writeUInt32LE((fresh ? 0x513579ac : 0) + cases[k][1] + 1, tag + 4);
      }
    }
    for (let step = 0; step < 2; ++step) {
      assert.equal(run(), size ? BigInt(answer) : answer, `${name} key ${i} hit ${hit}`);
      assert.equal(memory.buffer, bytes.buffer);
      assert(bytes.equals(expected), `${name} changed unexpected bytes for key ${i} hit ${hit}`);
      ++queries;
    }
  }
  for (let i = 0; i < cases.length; ++i) {
    check(i, 0, false);
    for (const code of [0, 1, 2, 3]) check(i, code, true);
  }
  for (const i of [-1, -(1n << 63n), cases.length, 1n << 32n, (1n << 63n) - 1n]) check(i, 0, false);
  console.log(`${name} passed ${queries} calls and ${faults} failed reads`);
}
