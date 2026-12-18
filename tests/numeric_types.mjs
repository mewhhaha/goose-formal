import assert from "node:assert/strict";

export function numericTypes(call, programTables) {
  const min = -(1n << 63n), max = ~min;
  let returns = 0, faults = 0;
  // Duplicate widths distinguish the first match, and slot 10 is
  // immediately after the unsigned bank. A fifth read must never win.
  for (const widths of [[8n, 16n, 32n, 64n], [8n, 8n, min, max], [64n, 32n, 16n, 8n]]) {
    const types = [{}, {}, ...widths.map(count => ({count})),
      ...[...widths].reverse().map(count => ({count})), {count: 19n}, {}];
    const expected = [];
    function add(row, answer) {
      expected.push(answer ?? BigInt(types.length));
      types.push(row);
    }
    for (const count of [min, -1n, 8n, 16n, 19n, 32n, 64n, max]) {
      add({kind: 4, count, storage: 1}, count === 32n ? 10n : 11n);
      add({kind: 5, count, storage: 1});
      for (const flags of [0n, 1n, 2n, -1n, min, max]) {
        add({kind: 3, count, storage: 1, flags}, 5n);
        const first = flags & 1n ? 6 : 2;
        const found = types.slice(first, first + 4).findIndex(t => t.count === count);
        add({kind: 3, count, storage: 0, flags}, found < 0 ? undefined : BigInt(first + found));
      }
    }
    for (const values of [[], types.slice(0, 12), types.slice(0, 13), types]) {
      const {p, readOnly} = programTables([], values, []);
      readOnly(() => {
        for (const ty of [min, -1n, 0n, 1n, 2n, 9n, 10n, 11n]) {
          assert.equal(call(p, ty), ty);
          returns++;
        }
        for (let ty = 12; ty < values.length; ty++) {
          assert.equal(call(p, BigInt(ty)), expected[ty - 12]);
          returns++;
        }
        for (const ty of [BigInt(Math.max(12, values.length)), 1n << 32n, max]) {
          assert.throws(() => call(p, ty), /unreachable|unexpected import call/);
          faults++;
        }
      });
    }
  }
  console.log("check_numeric_value_type", returns, "returns,", faults, "out-of-range traps");
}
