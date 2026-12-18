import assert from "node:assert/strict";

// Lay out the compiler's records independently, including unaligned
// elements and unused fields. Use repeated keys to distinguish direction.
const layouts = {
  cc_channels_address: [106, 24],
  cc_channels_place: [106, 24],
  cc_run_capability: [106, 24],
  check_need_active: [1032, 56, 1752],
  opt_sym_has_guard: [0, 35, 52],
  opt_mapped_symbol: [22, 16, 54],
  opt_has_nonneg: [4, 8, 60],
  life_defer_target_mark: [4168, 12],
  life_defer_target_hold_mark: [4168, 12],
  cg_named_prefix: [57, 40],
  cg_receiving: [57, 40],
};

export const rowSearches = Object.keys(layouts);

export function rowSearch(name, call, programTables, globals, wasm) {
  const [offset, stride, count] = layouts[name];
  if (name.startsWith("life_defer_target_")) {
    const min = -(2 ** 31), max = ~min;
    const column = name === "life_defer_target_mark" ? 1 : 2;
    const keys = [min, max, -1, 0, 1, 2, 4, 9, 20, 2 ** 32 - 1].map(BigInt);
    const data = [[4, 11, 12], [1, 31, -8], [-1, min, max], [2, 9, 10],
      [min, -7, 29], [max, 5, min], [1, -3, 5], [2, max, -13]];
    const padding = Array.from({length: 257}, () => [9, 17, -19]);
    let returns = 0;
    for (const values of [[], data.slice(0, 1), data, [...padding, ...data, ...padding]]) {
      const {bytes, c, rows} = programTables([], [], []);
      rows(offset, null, stride, values, [[0, 0, 32], [1, 4, 32], [2, 8, 32]], c);
      const before = Buffer.from(bytes);
      for (const key of [...keys, -(1n << 63n), (1n << 63n) - 1n]) {
        const match = values.findLast(([node]) => BigInt(node) === key);
        assert.equal(call(c, key), BigInt(match ? match[column] : -1));
        assert.equal(globals.a.value, 0);
        returns++;
      }
      assert.equal(globals.memory.buffer, bytes.buffer);
      assert(bytes.equals(before));
    }
    console.log(name, returns, "returns on signed i32 tables");
    return;
  }
  const reverse = name === "cg_named_prefix" || name === "cg_receiving";
  const mapped = name === "opt_mapped_symbol";
  const scratch = count ? 0 : stride;
  assert(wasm.empty_channels && (wasm.scratch_bytes || 0) >= scratch);
  const min = -(1n << 63n), max = ~min;
  const keys = [min, -1n, 0n, 1n, 2n, 9n, 11n, 17n, 99n, max];
  const data = [
    [1n, 9n, -1n, 1n, 31n],
    [1n, 9n, 30n, 1n, 47n],
    [9n, -1n, 33n, 0n, 27n],
    [1n, 9n, 37n, 1n, -1n],
    [2n, 9n, min, 2n, 0n],
    [min, min, max, min, max],
    [max, max, min, max, min],
    [11n, 0n, 2n, 11n, -1n],
  ];
  function reference(rows, key, extra, limit) {
    if (name === "opt_has_nonneg") {
      // Wasm wraps at signed min. The source contract excludes that case.
      if (limit === min || limit > rows.length) return [];
      return [Number(limit > 0n && rows.slice(0, Number(limit)).some(([v]) => v === key))];
    }
    const start = mapped ? extra : 0n;
    let copied;
    const miss = ["check_need_active", "opt_sym_has_guard", "cc_channels_place"].includes(name)
      ? 0 : mapped ? key : -1n;
    if (key < 0 && ["cc_channels_address", "cc_run_capability", "opt_sym_has_guard"].includes(name)) {
      return [miss];
    }
    for (let cursor = start; cursor < limit; cursor++) {
      const i = reverse ? limit - 1n - cursor : cursor;
      if (!rows[i]) return [];
      if (scratch) copied = Number(i);
      const [a, b, c, symbol, prefix] = rows[i];
      switch (name) {
        case "cc_channels_address": if (a === key) return [b, copied]; break;
        case "cc_channels_place": if (b === key && c < 0) return [1, copied]; break;
        case "cc_run_capability": if (b === key && c >= 0) return [c, copied]; break;
        case "check_need_active": if (a === key) return [1]; break;
        case "opt_sym_has_guard": if (a === key && b < 0) return [1]; break;
        case "opt_mapped_symbol": if (a === key) return [b]; break;
        case "cg_named_prefix": if (symbol === key && prefix >= 0) return [prefix, copied]; break;
        case "cg_receiving": if (a === key && b === extra) return [c, copied]; break;
      }
    }
    return [miss, copied];
  }
  let returns = 0, faults = 0;
  const padding = Array.from({length: 257}, () => [33n, 42n, -2n, 66n, 9n]);
  for (const values of [[], data.slice(0, 1), data, [...padding, ...data, ...padding]]) {
    const {bytes, c, rows} = programTables([], [], []);
    const header = name === "check_need_active" ? null : 1271;
    const columns = Array.from({length: Math.min(5, Math.floor(stride / 8))}, (_, i) => [i, 8 * i]);
    rows(offset, header, stride, values, columns, c);
    const start = bytes.readUInt32LE(header ?? c + offset);
    const frame = scratch ? globals.s.value : 0;
    if (scratch) assert(frame >= c + 400 && frame + scratch <= start);
    const length = BigInt(values.length);
    const limits = count ? [min, -1n, 0n, 1n, 3n, length, length + 1n, max] : [length];
    const extras = mapped ? [min, -1n, 0n, 1n, 3n, length, max]
      : name === "cg_receiving" ? [min, -1n, 0n, 9n, max] : [undefined];
    for (const limit of new Set(limits)) {
      if (count) bytes.writeBigInt64LE(limit, c + count);
      const before = Buffer.from(bytes);
      for (const key of keys) for (const extra of new Set(extras)) {
        const [expected, copied] = reference(values, key, extra, limit);
        if (scratch) bytes.fill(0xbb, frame, frame + scratch);
        const run = () => extra === undefined ? call(c, key) : call(c, key, extra);
        if (expected === undefined) {
          assert.throws(run, /unreachable|unexpected import call abort/);
          faults++;
        } else {
          assert.equal(run(), expected, `${name}(${length}, ${key}, ${extra}, ${limit})`);
          returns++;
        }
        assert.equal(globals.a.value, 0);
        if (scratch) {
          assert.equal(globals.s.value, frame);
          const at = start + copied * stride;
          const wanted = copied === undefined ? Buffer.alloc(stride, 0xbb) : before.subarray(at, at + stride);
          assert.deepEqual(bytes.subarray(frame, frame + stride), wanted);
        }
      }
      assert.equal(globals.memory.buffer, bytes.buffer);
      assert(bytes.subarray(0, frame).equals(before.subarray(0, frame)));
      assert(bytes.subarray(frame + scratch).equals(before.subarray(frame + scratch)));
    }
  }
  console.log(name, returns, "returns,", faults, "out-of-range traps");
}
