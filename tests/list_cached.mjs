// Compare the result and all six cache words, including the swap that
// happens before the scan can discover a missing item.
import assert from "node:assert/strict";

class BadIndex extends Error {}

function lookup(values, first, index, state, paths) {
  function item(i) {
    if (i < 0n || i >= BigInt(values.length)) throw new BadIndex();
    return values[Number(i)];
  }
  if (index === 0n) {
    paths.add("first");
    return first < 0n ? -1n : item(first).value;
  }
  if (index === 1n) {
    paths.add("second");
    if (first < 0n) return -1n;
    const i = item(first).next;
    return i < 0n ? -1n : item(i).value;
  }
  if (first >= 0n && state.main[0] !== first && state.other[0] === first) {
    [state.main, state.other] = [state.other, state.main];
    paths.add("swap");
  }
  const [key, pos, found] = state.main;
  let i = first, at = 0n;
  if (first >= 0n && key === first && 0n <= pos && pos <= index) {
    i = found;
    at = pos;
    paths.add(at === index ? "hit" : "resume");
  }
  while (i >= 0n && at < index) {
    i = item(i).next;
    at++;
  }
  if (i < 0n) {
    paths.add("end");
    return -1n;
  }
  if (key !== first) {
    state.other = state.main;
    paths.add("evict");
  }
  state.main = [first, index, i];
  return item(i).value;
}

export function cachedList(call, {memory, a}) {
  const page = memory.grow(1) * 65536;
  const bytes = Buffer.from(memory.buffer, page, 65536);
  const c = 13, list = 3129, rows = 4089;
  const low = -(1n << 63n), high = (1n << 63n) - 1n;
  const paths = new Set();
  let passed = 0, faults = 0;
  function caches(data, {main, other}) {
    [...main, ...other].forEach((value, i) => data.writeBigInt64LE(value, c + 1672 + 8 * i));
  }
  for (const n of [7, 32, 257, 2, 1, 0]) {
    const order = Array.from({length: n}, (_, i) => n - 1 - (i * 3) % n);
    const head = BigInt(order[0] ?? 0), alt = BigInt(order[1] ?? -1);
    const last = BigInt(order.at(-1) ?? -1);
    for (const circle of [false, true]) {
      const values = [];
      bytes.fill(0x5c);
      bytes.fill(0, c + 1080, c + 1104);
      bytes.writeUInt32LE(page + rows, c + 1080);
      bytes.writeUInt32LE(n, c + 1084);
      for (let j = 0; j < n; j++) {
        const i = order[j];
        const value = j % 2 ? high - BigInt(i) : low + BigInt(i);
        const next = BigInt(order[j + 1] ?? (circle ? head : -2n));
        bytes.writeBigInt64LE(value, rows + 16 * i);
        bytes.writeBigInt64LE(next, rows + 16 * i + 8);
        values[i] = {value, next};
      }
      const cold = [-1n, -1n, -1n], old = [alt, 2n, last];
      const positions = [low, -1n, 0n, 1n, 2n, 3n, BigInt(n), BigInt(n + 1)];
      if (!circle) positions.push(high);
      for (const first of new Set([head, -1n, low, BigInt(n)])) {
        const cached = [first, 2n, alt];
        const starts = [
          [cold, old], [cached, old], [old, cached], [[first, 0n, last], old],
          [[first, -1n, last], old], [[first, 3n, -2n], cached],
          [old, [first, high, last]], [[first, 1n, BigInt(n)], cold],
        ];
        for (const [main, other] of starts) for (const index of new Set(positions)) {
          bytes.writeBigInt64LE(first, list);
          bytes.writeBigInt64LE(last, list + 8);
          bytes.writeBigInt64LE(BigInt(n), list + 16);
          const state = {main, other};
          caches(bytes, state);
          const expected = Buffer.from(bytes);
          let answer;
          try {
            answer = lookup(values, first, index, state, paths);
          } catch (error) {
            if (!(error instanceof BadIndex)) throw error;
          }
          caches(expected, state);
          const title = `check_list_at(${first}, ${index}) of ${n} from ${main} / ${other}`;
          if (answer === undefined) {
            assert.throws(() => call(page + c, page + list, index), /unexpected import call abort/, title);
            faults++;
          } else {
            assert.equal(call(page + c, page + list, index), answer, title);
            passed++;
          }
          assert.equal(memory.buffer, bytes.buffer);
          assert.equal(a.value, 0);
          assert(bytes.equals(expected), title + " changed other memory");
        }
      }
    }
  }
  assert.deepEqual(paths, new Set(["first", "second", "swap", "hit", "resume", "end", "evict"]));
  assert(passed > 0 && faults > 0);
  console.log("Compared list lookups and complete memory pages", {passed, faults});
}
