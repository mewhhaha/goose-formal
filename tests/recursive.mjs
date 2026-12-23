import assert from "node:assert/strict";

const FUNCTION = 3, INTEGER = 12, NAME = 17, UNARY = 18, MEMBER = 21, INDEX = 22, STAR = 23;

// Read a row as the emitted code does, which traps outside the table.
function at(rows, i) {
  if (i < 0 || i >= rows.length) throw new RangeError(`row ${i}`);
  return rows[i];
}

// What each query answers, written from its source. The kinds are the
// ones that it tells apart, and one that it does not know.
export const recursiveQueries = {
  cc_loop_path: {
    kinds: [NAME, MEMBER, UNARY, INDEX],
    answer: function path({nodes}, i) {
      if (i < 0) return false;
      const n = at(nodes, i);
      if (n.kind === NAME) return true;
      return n.kind === MEMBER || n.kind === UNARY && n.integer === STAR ? path({nodes}, n.left) : false;
    },
  },
  cg_replayable: {
    kinds: [NAME, INTEGER, MEMBER, UNARY, INDEX, FUNCTION],
    answer: function replay({nodes}, i) {
      if (i < 0) return true;
      const n = at(nodes, i);
      if (n.kind === NAME || n.kind === INTEGER) return true;
      if (n.kind === MEMBER || n.kind === UNARY) return replay({nodes}, n.left);
      return n.kind === INDEX && replay({nodes}, n.left) && replay({nodes}, n.right);
    },
  },
};

export function recursiveQuery(name, call, programTables) {
  const {kinds, answer} = recursiveQueries[name];
  let seed = 7, yes = 0, no = 0, faults = 0;
  const below = n => (seed = seed * 48271 % 2147483647) % n;

  function check(nodes) {
    const tables = {nodes};
    const {p, readOnly} = programTables(nodes, [], []);
    readOnly(() => {
      for (let i = -1; i <= nodes.length; i++) {
        let expected;
        try {
          expected = answer(tables, i);
        } catch (error) {
          assert(error instanceof RangeError, error);
          assert.throws(() => call(p, BigInt(i)), /unreachable|unexpected import call/, `row ${i}`);
          faults++;
          continue;
        }
        assert.equal(call(p, BigInt(i)), Number(expected), `row ${i}`);
        expected ? yes++ : no++;
      }
    });
  }

  // Every link leads to an earlier row, is absent, or leaves the table.
  for (let round = 0; round < 60; round++) {
    const nodes = [];
    for (let i = 0; i < 40; i++) {
      const link = () => below(12) === 0 ? (below(4) === 0 ? 1 << 20 : -1) : i - 1 - below(Math.min(i + 1, 4));
      nodes.push({kind: kinds[below(kinds.length)], integer: below(3) ? STAR : below(40), left: link(), right: link()});
    }
    check(nodes);
  }
  // A path through every row, in both directions.
  const chain = [{kind: NAME, integer: 0, left: -1, right: -1}];
  while (chain.length < 700) chain.push({kind: MEMBER, integer: 0, left: chain.length - 1, right: 1 << 20});
  check(chain);
  check(chain.map((_, i) => i === 699 ? chain[0] : {...chain[1], left: i + 1}));
  console.log(name, yes, "accepted and", no, "other rows,", faults, "out-of-range traps");
}
