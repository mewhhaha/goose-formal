// Run functions with loops in any nesting against the same queries in
// JavaScript, on small tables and slices.
import assert from "node:assert/strict";

const MIN = -(2 ** 31), MAX = 2 ** 31 - 1;

// Every row of a set has root 0. Set 0 is the empty one.
function onlyStatic(call, programTables) {
  let returns = 0, faults = 0;
  const alts = [0, 0, 7, 0, 0, MIN, 0].map(root => ({root}));
  const sets = [];
  for (const first of [MIN, -1, 0, 1, 2, 3, 4, 5, 6, 7, MAX])
    for (const count of [MIN, -1, 0, 1, 2, 3, 7, 8, MAX]) sets.push({first, count});
  function wanted(set) {
    if (set === 0n) return 1;
    const row = sets[set];
    if (!row) return;
    for (let i = 0; i < row.count; i++) {
      const alt = alts[row.first + i];
      if (!alt) return;
      if (alt.root !== 0) return 0;
    }
    return 1;
  }
  const {c, rows, readOnly} = programTables([], [], []);
  rows(160, null, 37, sets, [["first", 0, 32], ["count", 4, 32]], c);
  rows(184, null, 27, alts, [["root", 0, 32]], c);
  readOnly(() => {
    for (const set of [-(1n << 63n), -1n, ...sets.keys(), BigInt(sets.length), 1n << 32n, (1n << 63n) - 1n].map(BigInt)) {
      const answer = wanted(set);
      if (answer === undefined) {
        assert.throws(() => call(c, set), /unreachable|unexpected import call/);
        faults++;
      } else {
        assert.equal(call(c, set), answer, `set ${set}`);
        returns++;
      }
    }
  });
  return [returns, faults];
}

// Every symbol of the first list also stands in the second one.
function subset(call, {memory}) {
  const bytes = Buffer.from(memory.buffer);
  const values = [MIN, -1, 0, 1, MAX];
  const lists = [[]];
  for (const a of values) {
    lists.push([a]);
    for (const b of values) lists.push([a, b], [b, a, 0, b]);
  }
  const place = (list, at) => {
    bytes.fill(0xa7, at - 8, at + 64);
    list.forEach((v, i) => bytes.writeInt32LE(v, at + 4 * i));
    return BigInt(list.length) << 32n | BigInt(at);
  };
  let returns = 0;
  for (const old of lists) for (const next of lists) {
    const args = [place(old, 1027), place(next, 2049)], before = Buffer.from(bytes);
    assert.equal(call(...args), Number(old.every(v => next.includes(v))), `${old} in ${next}`);
    assert(bytes.equals(before));
    returns++;
  }
  return [returns, 0];
}

const QUERIES = {
  life_only_static: (call, programTables) => onlyStatic(call, programTables),
  ws_callees_subset: (call, programTables, globals) => subset(call, globals),
};
export const loopQueries = Object.keys(QUERIES);

export function loopQuery(name, ...rest) {
  const [returns, faults] = QUERIES[name](...rest);
  assert(returns > 40);
  console.log(name, returns, "returns and", faults, "faults matched");
}
