import assert from "node:assert/strict";

// The smallest size - 1 over the guards that name the symbol itself and
// the constant marker. Row padding and unread fields hold noise.
export function constantBound(call, programTables, globals) {
  const min = -(1n << 63n), max = ~min;
  let seed = 1997;
  const pick = xs => {
    seed = (Math.imul(seed, 1103515245) + 12345) >>> 0;
    return xs[(seed >>> 16) % xs.length];
  };
  const totals = {bounded: 0, updated: 0, none: 0, negative: 0, fault: 0};
  for (let round = 0; round < 600; round++) {
    const count = pick([0, 1, 2, 5, 9, 40]);
    const guards = Array.from({length: count}, () => [
      pick([0n, 1n, 1n, 1n, 2n, -1n, max, min]), pick([-1n, -1n, -1n, min, 0n, 3n]), pick([0n, 77n]),
      pick([-2n, -2n, -2n, -2n, -1n, 0n, -3n]), pick([1n, 2n, 8n, 9n, 64n, 65n, max, 0n, -1n, min]),
    ]);
    const {bytes, c, rows} = programTables([], [], []);
    rows(0, 1271, 35, guards, [[0, 0], [1, 8], [3, 17], [4, 25]], c);
    const length = BigInt(count);
    for (const limit of new Set([length, length / 2n, 0n, -1n, min, length + 1n, max])) {
      bytes.writeBigInt64LE(limit, c + 52);
      const before = Buffer.from(bytes);
      for (const symbol of [1n, 0n, 2n, 5n, max, -1n, min]) {
        const label = `opt_sym_const_ub(${symbol}, ${limit}) over ${guards}`;
        if (symbol >= 0n && limit > length) {
          assert.throws(() => call(c, symbol), /unreachable|unexpected import call abort/, label);
          totals.fault++;
        } else {
          const sizes = symbol < 0n || limit < 0n ? [] : guards.slice(0, Number(limit))
            .filter(([key, field, , array, size]) => key === symbol && field < 0n && array === -2n && size > 0n)
            .map(row => row[4] - 1n);
          const best = sizes.reduce((a, b) => b < a ? b : a, max);
          assert.equal(call(c, symbol), sizes.length ? best : -1n, label);
          totals[symbol < 0n ? "negative" : !sizes.length ? "none" : best < sizes[0] ? "updated" : "bounded"]++;
        }
        assert.equal(globals.a.value, 0);
      }
      assert(bytes.equals(before));
    }
  }
  assert(Object.values(totals).every(n => n > 100), JSON.stringify(totals));
  console.log("opt_sym_const_ub matched", JSON.stringify(totals));
}
