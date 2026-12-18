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
  if (size) {
    // Type 10 visits type 9 twice, which in turn reads types 0 and 1.
    // Seed a live sibling and vary just the second child's tag and code.
    // A matching stale hit poisons the parent and is outside the fresh law.
    const high = 0x513579ac;
    for (const [key, code, stale] of [[1, 2, false], [1, 1, true], [0, 1, false], [1, 0, false]]) {
      const types = cases.map(([row], k) => ({
        ...row, memoId: k === 1 ? key : k,
        memoFlags: high | (k === 0 ? 1 : k === 1 ? code : 0),
      }));
      const {p, bytes} = programTables(nodes, types, []);
      const base = bytes.readUInt32LE(bytes.readUInt32LE(p + 20));
      const tag = k => base + k * 180 + 160;
      const expected = Buffer.from(bytes);
      if (key !== 1 || !code) {
        expected.writeInt32LE(1, tag(1));
        expected.writeUInt32LE((key === 1 ? high : 0) | 2, tag(1) + 4);
      }
      expected.writeUInt32LE(high | (stale ? 1 : 2), tag(9) + 4);
      expected.writeUInt32LE(high | (stale ? 1 : 3), tag(10) + 4);
      for (const [i, level] of [[10, 2], [10, 2], [9, 1], [1, 1]]) {
        assert.equal(call(p, BigInt(i)), stale ? 0n : BigInt(level));
        assert.equal(memory.buffer, bytes.buffer);
        assert(bytes.equals(expected), `mixed cache key ${key} code ${code} failed at type ${i}`);
        ++queries;
      }
    }
  }
  console.log(`${name} passed ${queries} calls and ${faults} failed reads`);
}

// Preserve every byte outside the selected two-bit fields. A cold tag
// resets the word once, including when a size miss writes it first.
export function imageCaller(name, call, memory, programTables, signature, wasm) {
  const wrapper = name === "cc_variable_enum_image";
  const [size, search] = wasm.nested;
  assert.equal(wasm.calls.filter(([i]) => i === size).length, 2);
  assert.equal(wasm.calls.filter(([i]) => i === search).length, 3);
  const old = 0x513579a0;
  let queries = 0, faults = 0;
  function check(i, fresh, hit = 0, sizeHit = 0) {
    const types = cases.map(([row], k) => ({
      ...row, memoId: fresh ? k : -1,
      memoFlags: fresh ? old | (k === i ? (hit << 2) | sizeHit : 0) : -1,
    }));
    const {p, bytes} = programTables(nodes, types, []);
    const address = k => bytes.readUInt32LE(bytes.readUInt32LE(p + k));
    const addresses = {nodes: address(16), types: address(20)};
    checkReceiver({signature, wasm}, memory, p, {addresses});
    const expected = Buffer.from(bytes);
    const [row, level, image, published = []] = cases[i] ?? [];
    const run = () => call(p, BigInt(i));
    const tag = k => addresses.types + k * 180 + 160;
    const initial = fresh ? old : 0;
    let answer = 0;
    if (row && (!wrapper || row.kind === 9)) {
      if (hit) {
        answer = Number(hit === 2);
      } else {
        const container = row.kind === 8 || row.kind === 9;
        const sizeCode = sizeHit || (container && level !== null ? level + 1 : 0);
        const needSize = container && !sizeHit;
        const needImage = row.kind === 8 && sizeCode === 2;
        if ((needSize && level === null) || (needImage && image === null)) {
          assert.throws(run, /unreachable|unexpected import call/);
          ++faults;
          return;
        }
        if (needSize) {
          for (const k of published) {
            expected.writeInt32LE(k, tag(k));
            expected.writeUInt32LE(initial | (cases[k][1] + 1), tag(k) + 4);
          }
        }
        if (row.kind === 5) answer = Number(row.array === 1 || (row.array === 2 && row.count < 0));
        if (row.kind === 9) answer = Number(sizeCode === 2);
        if (needImage) answer = image;
        expected.writeInt32LE(i, tag(i));
        expected.writeUInt32LE(initial | sizeCode | ((answer + 1) << 2), tag(i) + 4);
      }
    }
    for (let step = 0; step < 2; ++step) {
      const label = `${name} key ${i} tag ${fresh} image ${hit} size ${sizeHit}`;
      assert.equal(run(), answer, label);
      assert.equal(memory.buffer, bytes.buffer);
      assert(bytes.equals(expected), `${label} changed unexpected bytes`);
      ++queries;
    }
  }
  for (let i = 0; i < cases.length; ++i) {
    check(i, false);
    for (const code of [0, 1, 2, 3]) check(i, true, code);
    for (const code of [1, 2, 3]) check(i, true, 0, code);
  }
  for (const i of [-1, -(1n << 63n), cases.length, 1n << 32n, (1n << 63n) - 1n]) check(i, false);
  console.log(`${name} passed ${queries} calls and ${faults} failed reads`);
}
