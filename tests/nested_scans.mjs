import assert from "node:assert/strict";

const least = -(1n << 63n), greatest = (1n << 63n) - 1n;
const low = -(2 ** 31), high = 2 ** 31 - 1;

const at = (rows, i) => i >= 0n && i < BigInt(rows.length) ? rows[Number(i)] : undefined;

// The position of a root in one run of alternatives. The oracle follows
// the source and returns undefined if a visited row is absent.
export function find(sets, alternatives, set, root) {
  const run = at(sets, set);
  if (!run) return undefined;
  const first = BigInt(run.first), count = BigInt(run.count);
  if (count === 0n) return -1n;
  if (count < 8n) {
    for (let i = 0n; i < count; i++) {
      const row = at(alternatives, first + i);
      if (!row) return undefined;
      if (BigInt(row.root) === root) return first + i;
    }
    return -1n;
  }
  let lo = first, hi = first + count;
  while (lo < hi) {
    const mid = lo + ((hi - lo) >> 1n);
    const row = at(alternatives, mid);
    if (!row) return undefined;
    const key = BigInt(row.root);
    if (key === root) return mid;
    if (key < root) lo = mid + 1n;
    else hi = mid;
  }
  return -1n;
}

// Each walk visits a row at most once in the tables below.
function recursive({roots, sets, alternatives, cells, frames}, place, frame) {
  const start = at(sets, place);
  if (!start) return undefined;
  let fuel = alternatives.length + 1;
  for (let i = BigInt(start.first); i >= 0n;) {
    const row = at(alternatives, i);
    if (!row || fuel-- === 0) return undefined;
    if (row.root !== 0) {
      const root = at(roots, BigInt(row.root));
      if (!root) return undefined;
      if (BigInt(root.frame) === frame) {
        const owner = at(frames, frame);
        if (!owner) return undefined;
        let inner = cells.length + 1;
        for (let k = owner.parameter; k >= 0n;) {
          const cell = at(cells, k);
          if (!cell || inner-- === 0) return undefined;
          const found = find(sets, alternatives, BigInt(cell.refs), BigInt(row.root));
          if (found === undefined) return undefined;
          if (found >= 0n) return true;
          k = BigInt(cell.next);
        }
      }
    }
    i = BigInt(row.next);
  }
  return false;
}

export function nestedScans(name, call, programTables) {
  const seen = {yes: 0, no: 0, fault: 0};
  const searching = name === "life_find";
  function check(tables, keys, values) {
    const {roots = [], sets, alternatives, cells = [], frames = []} = tables;
    const {c, rows, readOnly} = programTables([], [], []);
    if (!searching) {
      rows(64, null, 63, roots, [["frame", 4, 32]], c);
      rows(208, null, 59, cells, [["refs", 13, 32], ["next", 51, 32]], c);
      rows(256, null, 704, frames, [["parameter", 172]], c);
    }
    rows(160, null, 37, sets, [["first", 0, 32], ["count", 4, 32]], c);
    rows(184, null, 27, alternatives, [["root", 0, 32], ["next", 16, 32]], c);
    readOnly(() => {
      for (const key of keys) for (const value of values) {
        const wanted = searching ? find(sets, alternatives, key, value)
                                 : recursive({roots, sets, alternatives, cells, frames}, key, value);
        if (wanted === undefined) {
          assert.throws(() => call(c, key, value), /unreachable|unexpected import call abort/);
          seen.fault++;
        } else {
          assert.equal(call(c, key, value), searching ? wanted : Number(wanted));
          seen[searching ? wanted >= 0n ? "yes" : "no" : wanted ? "yes" : "no"]++;
        }
      }
    });
  }

  let state = 23;
  const random = n => (state = Math.imul(state, 1103515245) + 12345 >>> 0) % 65521 % n;
  const sorted = n => {
    let key = random(3) - 1;
    return Array.from({length: n}, () => ({root: key += 1 + random(3), next: -1}));
  };
  if (searching) {
    // Every count around the switch to halving, and larger powers of two.
    for (const count of [0, 1, 2, 6, 7, 8, 9, 15, 16, 17, 31, 32, 33, 255, 256, 1000]) {
      for (const first of [0, 1, 5]) {
        const alternatives = sorted(first + count + 2);
        const last = alternatives[alternatives.length - 1].root;
        const keys = Array.from({length: Math.min(last, 90) + 4}, (_, i) => BigInt(i - 2));
        check({sets: [{first, count}], alternatives}, [-1n, 0n, 1n], [least, ...keys, BigInt(last), greatest]);
      }
    }
    // Runs that leave the table, with either sign and the extreme counts.
    for (const first of [low, -9, -1, 0, 3, 12, high]) {
      for (const count of [low, -1, 0, 1, 7, 8, 13, 100, high]) {
        check({sets: [{first, count}], alternatives: sorted(12)}, [0n], [-1n, 0n, 3n, 9n, 1n << 32n]);
      }
    }
    // Unsorted and equal keys still give the first probe that matches.
    for (let round = 0; round < 300; round++) {
      const alternatives = Array.from({length: random(30)}, () => ({root: random(9) - 1, next: -1}));
      check({sets: [{first: random(6), count: random(30)}], alternatives}, [0n], [-1n, 0n, 1n, 4n, 7n, 9n]);
    }
    check({sets: [{first: 0, count: 2}], alternatives: [{root: low, next: 0}, {root: high, next: 0}]}, [0n],
          [BigInt(low), BigInt(high), 1n << 31n, least]);
  } else {
    const frames = [{parameter: 0n}, {parameter: -1n}, {parameter: 1n << 32n}, {parameter: least}, {parameter: 2n}];
    const roots = [0, 0, 1, 0, 4, -1, 2, 3].map(frame => ({frame}));
    const chain = values => values.map((root, i) => ({root, next: i + 1 < values.length ? i + 1 : -1}));
    const places = [least, -1n, 0n, 1n, 2n, 3n, 4n, 1n << 32n, greatest], names = [least, -1n, 0n, 1n, 2n, 3n, 4n, 5n, greatest];
    const sets = [{first: 0, count: 0}, {first: 0, count: 5}, {first: 2, count: 1}, {first: -1, count: 0}];
    for (const cells of [[], [{refs: 1, next: -1}], [{refs: 2, next: 1}, {refs: 3, next: 2}, {refs: 1, next: -1}],
                         [{refs: 9, next: -1}], [{refs: 3, next: 7}], [{refs: 3, next: low}]]) {
      for (const list of [[1], [0, 0, 1], [2, 4, 6, 7, 1], [0, 5, 3, 1], [8, 1], [low, 1], [2, 2, 2]]) {
        check({roots, sets, alternatives: chain(list), cells, frames}, places, names);
      }
    }
    // A chain with several roots of one frame walks the cells again for
    // each of them. The runs are on both sides of the switch to halving.
    for (let round = 0; round < 1500; round++) {
      const size = 1 + random(24);
      const alternatives = sorted(size).map(row => ({...row, root: Math.max(row.root, 0)}));
      alternatives.forEach((row, i) => { row.next = i + 1 < size && random(6) ? i + 1 + random(Math.min(3, size - i - 1)) : -1; });
      const valid = () => { const first = random(size); return {first, count: random(size - first + 1)}; };
      const count = 1 + random(6);
      const cells = Array.from({length: count}, (_, i) => ({refs: random(4), next: i + 1 < count && random(4) ? i + 1 : -1}));
      check({alternatives, cells, sets: Array.from({length: 4}, valid),
             roots: Array.from({length: random(5) ? 80 : 4}, () => ({frame: random(3)})),
             frames: [{parameter: 0n}, {parameter: BigInt(random(count + 1) - 1)}, {parameter: -1n}]}, [0n, 1n, 3n], [0n, 1n, 2n]);
    }
  }
  assert(Object.values(seen).every(n => n > 0));
  console.log(name, "found", seen.yes, "roots, with", seen.no, "misses and", seen.fault, "faults");
}
