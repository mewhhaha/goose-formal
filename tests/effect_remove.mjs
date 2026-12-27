// Derive the probe order from the original key, then put the first
// matching row or an empty slot at a chosen point on that path.
import assert from "node:assert/strict";

export function effectRemove(call, memory) {
  const page = memory.grow(1) * 65536;
  const bytes = Buffer.from(memory.buffer);
  const old = Buffer.from(bytes.subarray(0, page));
  const local = bytes.subarray(page);
  const row = 19, data = 3021;
  const word = x => BigInt.asUintN(64, x);
  const max = (1n << 63n) - 1n;
  const inputs = [
    [0n, 0n, -1n], [0n, 0n, 0n], [0n, 0n, 14n],
    [max, max, max - 1n], [1n << 29n, 13n, 2n], [5n, 1n << 59n, 1n],
  ];
  let runs = 0, found = 0, missed = 0, wrapped = 0, collisions = 0;
  for (const n of [1, 2, 3, 4, 5, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 256]) {
    const mask = BigInt(n - 1);
    for (let k = 0; k < 48; ++k) {
      const [fn, root, kind] = inputs[k] ?? [BigInt(k), BigInt(7 * k), BigInt(k % 7)];
      const key = word(fn << 34n | root << 4n | kind + 1n);
      const h = word(key * 11400714819323198485n);
      const first = Number((h ^ h >> 31n) & mask);
      const path = [];
      let at = first;
      do {
        path.push(at);
        at = (at + 1) & (n - 1);
      } while (at !== first);
      for (const last of new Set([0, Math.floor(path.length / 2), path.length - 1])) {
        for (const stop of new Set([key, 0n])) {
          local.fill(0xa7);
          local.fill(0, row + 260, row + 284);
          local.writeUInt32LE(page + data, row + 260);
          local.writeUInt32LE(n, row + 264);
          local.writeBigInt64LE(-17n, row + 2104);
          local.writeBigInt64LE(max, row + 2128);
          for (let i = 0; i < path.length; ++i) {
            let item = i < last ? (i % 2 ? word(-5n) : 15n) : key;
            if (i < last && item === key) item = 11n;
            local.writeBigUInt64LE(i === last ? stop : item, data + path[i] * 8);
          }
          const expected = Buffer.from(local);
          if (stop !== 0n) {
            ++found;
            expected.writeBigUInt64LE(15n, data + path[last] * 8);
            for (const field of [2104, 2128]) expected.writeBigInt64LE(-1n, row + field);
          } else ++missed;
          collisions += last;
          if (path[last] < first) ++wrapped;
          call(page + row, fn, root, kind);
          assert(local.equals(expected), JSON.stringify({n, k, first, last, stop: String(stop)}));
          ++runs;
        }
      }
    }
  }
  assert(bytes.subarray(0, page).equals(old));
  assert(found > 0 && missed > 0 && wrapped > 0 && collisions > 0);
  console.log(`check_effect_remove: ${runs} calls, ${found} hits, ${missed} misses, ${collisions} collisions, ${wrapped} wraparounds`);
}
