import assert from "node:assert/strict";

// Whether the stored relations lead from one length to the other, written
// from the source. A row outside the table traps, and a shift takes the
// low six bits of its count.
function lengthLe(eqs, limit, from, to, seen, count) {
  count.calls++;
  if (from[0] === to[0] && from[1] === to[1]) return true;
  for (let i = 0n; i < limit; i++) {
    const bit = BigInt.asUintN(64, 1n << (i & 63n));
    if (seen & bit) continue;
    if (i >= BigInt(eqs.length)) throw new RangeError(`row ${i}`);
    const [as, af, bs, bf, ordered] = eqs[Number(i)];
    if (as === from[0] && af === from[1] && lengthLe(eqs, limit, [bs, bf], to, seen | bit, count)) return true;
    if (!ordered && bs === from[0] && bf === from[1] && lengthLe(eqs, limit, [as, af], to, seen | bit, count)) return true;
  }
  return false;
}

export function lengthQuery(call, programTables, globals) {
  const min = -(1n << 63n), max = ~min, all = (1n << 64n) - 1n;
  let seed = 1917;
  const below = n => (seed = seed * 48271 % 2147483647) % n;
  const pick = xs => xs[below(xs.length)];
  const totals = {same: 0, found: 0, turned: 0, none: 0, marked: 0, fault: 0};
  let longest = 0;

  function table(eqs) {
    const {bytes, c, rows} = programTables([], [], []);
    rows(16, 1271, 36, eqs, [[0, 0], [1, 8], [2, 17], [3, 25], [4, 34, 8]], c);
    return (limit, from, to, seen = 0n) => {
      bytes.writeBigInt64LE(limit, c + 84);
      const before = Buffer.from(bytes);
      const run = () => call(c, ...from, ...to, BigInt.asIntN(64, seen));
      const label = `opt_length_le(${from}, ${to}, ${seen}), limit ${limit}`;
      const count = {calls: 0};
      let expected;
      try {
        expected = lengthLe(eqs, limit, from, to, seen, count);
      } catch (error) {
        assert(error instanceof RangeError, error);
        assert.throws(run, /unreachable|unexpected import call/, label);
        totals.fault++;
        return;
      }
      longest = Math.max(longest, count.calls);
      assert.equal(run(), Number(expected), label);
      assert.equal(globals.a.value, 0);
      assert(bytes.equals(before), label);
      const strict = expected && count.calls > 1 && limit <= BigInt(eqs.length) &&
        !lengthLe(eqs.map(row => row.with(4, 1)), limit, from, to, seen, {calls: 0});
      totals[count.calls === 1 && expected ? "same" : strict ? "turned" : expected ? "found" : seen ? "marked" : "none"]++;
    };
  }

  // Few names, so that relations meet, form cycles and repeat.
  const names = [0n, 1n, 2n, 3n, -1n, max, min];
  for (let round = 0; round < 500; round++) {
    const count = below(9);
    const eqs = Array.from({length: count}, () => [pick(names), pick([-1n, -1n, 0n]), pick(names), pick([-1n, -1n, 0n]), below(2)]);
    const ask = table(eqs);
    for (const limit of [BigInt(count), BigInt(count), BigInt(count >> 1), 0n, -1n, min, BigInt(count) + 1n]) {
      for (let i = 0; i < 6; i++) {
        ask(limit, [pick(names), pick([-1n, 0n])], [pick(names), pick([-1n, 0n])], pick([0n, 0n, 1n, 5n, 255n, 1n << 63n, all]));
      }
    }
  }
  // A path through all 64 rows that have a bit of their own, both ways, and
  // the first rows behind them, whose bits are taken.
  for (const count of [63, 64, 65, 80]) {
    const chain = Array.from({length: count}, (_, i) => [BigInt(i), 7n, BigInt(i + 1), 7n, 0]);
    for (const eqs of [chain, chain.toReversed(), chain.map(row => row.with(4, 1))]) {
      const ask = table(eqs), last = [BigInt(count), 7n];
      for (const limit of [BigInt(count), BigInt(count - 1)]) {
        for (const end of [last, [63n, 7n], [64n, 7n], [3n, 7n], [3n, 6n]]) {
          ask(limit, [0n, 7n], end);
          ask(limit, end, [0n, 7n]);
          ask(limit, [0n, 7n], end, 1n << 40n);
        }
      }
    }
  }
  assert(longest >= 65, String(longest));
  assert(Object.values(totals).every(n => n > 100), JSON.stringify(totals));
  console.log("opt_length_le matched", JSON.stringify(totals), "with up to", longest, "calls");
}

// Whether a stored length of at least `needed` leads to the array. The table
// is read before the relations, and only while they are needed.
function hasMin(mins, used, eqs, limit, to, needed) {
  if (to[0] < 0n || needed <= 0n) return false;
  for (let i = 0n; i < used; i++) {
    if (i >= BigInt(mins.length)) throw new RangeError(`row ${i}`);
    const [sym, field, least] = mins[Number(i)];
    if (least >= needed && (sym === to[0] && field === to[1] ||
        limit > 0n && lengthLe(eqs, limit, [sym, field], to, 0n, {calls: 0}))) return true;
  }
  return false;
}

export function lengthMinimum(call, programTables, globals) {
  const min = -(1n << 63n), max = ~min;
  let seed = 1975;
  const below = n => (seed = seed * 48271 % 2147483647) % n;
  const pick = xs => xs[below(xs.length)];
  const totals = {found: 0, related: 0, none: 0, fault: 0};
  const names = [0n, 1n, 2n, 3n, -1n, max];
  for (let round = 0; round < 1200; round++) {
    const eqs = Array.from({length: below(7)}, () => [pick(names), pick([-1n, -1n, 0n]), pick(names), pick([-1n, -1n, 0n]), below(2)]);
    const mins = Array.from({length: below(5)}, () => [pick(names), pick([-1n, 0n]), pick([min, 0n, 1n, 2n, 3n, max])]);
    const {bytes, c, rows} = programTables([], [], []);
    rows(12, 1311, 25, mins, [[0, 0], [1, 8], [2, 17]], c);
    rows(16, 1271, 36, eqs, [[0, 0], [1, 8], [2, 17], [3, 25], [4, 34, 8]], c);
    for (const used of [BigInt(mins.length), BigInt(mins.length), 0n, 1n, min, BigInt(mins.length) + 1n]) {
      for (const limit of [BigInt(eqs.length), 0n, -1n, BigInt(eqs.length) + 1n]) {
        bytes.writeBigInt64LE(used, c + 76);
        bytes.writeBigInt64LE(limit, c + 84);
        const before = Buffer.from(bytes);
        const to = [pick(names), pick([-1n, 0n])], needed = pick([min, 0n, 1n, 1n, 2n, 3n, max]);
        const run = () => call(c, ...to, needed);
        const label = `opt_has_len_min_raw(${to}, ${needed}), rows ${used} and ${limit}`;
        let expected;
        try {
          expected = hasMin(mins, used, eqs, limit, to, needed);
        } catch (error) {
          assert(error instanceof RangeError, error);
          assert.throws(run, /unreachable|unexpected import call/, label);
          totals.fault++;
          continue;
        }
        assert.equal(run(), Number(expected), label);
        assert.equal(globals.a.value, 0);
        assert(bytes.equals(before), label);
        const direct = mins.slice(0, used < 0n ? 0 : Number(used)).some(m => m[0] === to[0] && m[1] === to[1] && m[2] >= needed);
        totals[!expected ? "none" : direct ? "found" : "related"]++;
      }
    }
  }
  assert(Object.values(totals).every(n => n > 100), JSON.stringify(totals));
  console.log("opt_has_len_min_raw matched", JSON.stringify(totals));
}
