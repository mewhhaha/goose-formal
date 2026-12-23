import assert from "node:assert/strict";

const BLOCK = 11, CALL = 20, IF = 27, FUNCTION = 3, FUNCTION_VALUE = 43;
const DIVERGES = 1n << 36n, EARLY = 1n << 25n, BUILTIN = 64;

// Whether control can never reach the end of a node.
function bottom(nodes, symbols, i) {
  if (i < 0) return false;
  const n = nodes[i];
  if ((BigInt(n.flags) & DIVERGES) && n.kind !== FUNCTION && n.kind !== FUNCTION_VALUE) return true;
  if ([33, 34, 35].includes(n.kind)) return true;
  if (n.kind === BLOCK) return !(BigInt(n.flags) & EARLY) && bottom(nodes, symbols, n.last);
  if (n.kind === IF) return n.third >= 0 && bottom(nodes, symbols, n.right) && bottom(nodes, symbols, n.third);
  if (n.kind !== CALL || n.symbol < 0) return false;
  const {flags, index} = symbols[n.symbol];
  return (flags & BUILTIN) !== 0 && [4, 5].includes(index);
}

export function bottomCheck(call, programTables) {
  // The columns that a row does not use lead outside the tables.
  const node = (kind, more = {}) => {
    const unused = 1 << 20, link = -1, all = {last: unused, right: unused, third: unused, symbol: unused};
    if (kind === BLOCK) all.last = link;
    if (kind === IF) all.right = all.third = link;
    if (kind === CALL) all.symbol = link;
    return {kind, flags: 0, ...all, ...more};
  };
  let yes = 0, no = 0, faults = 0;
  function check(nodes, symbols) {
    const {p, readOnly} = programTables(nodes, [], symbols);
    readOnly(() => {
      for (let i = -1; i < nodes.length; i++) {
        const answer = bottom(nodes, symbols, i);
        assert.equal(call(p, BigInt(i)), answer ? 1 : 0, `row ${i}`);
        answer ? yes++ : no++;
      }
    });
  }

  // Every kind with every flag that matters, and one that does not.
  const nodes = [];
  for (let kind = 0; kind < 60; kind++) {
    for (const flags of [0n, DIVERGES, EARLY, DIVERGES | EARLY, ~(DIVERGES | EARLY)]) nodes.push(node(kind, {flags}));
  }
  const leaves = [-1, 17 * 5, 33 * 5, 34 * 5 + 2, 3 * 5 + 1, 17 * 5 + 1];
  for (const last of leaves) for (const flags of [0n, EARLY]) nodes.push(node(BLOCK, {last, flags}));
  for (const right of leaves) for (const third of leaves) nodes.push(node(IF, {right, third}));
  const symbols = [];
  for (const flags of [0, BUILTIN, BUILTIN - 1, -1]) for (const index of [-4, 0, 3, 4, 5, 6]) symbols.push({flags, index});
  symbols.forEach((_, symbol) => nodes.push(node(CALL, {symbol})));
  const count = nodes.length;
  for (let i = count - 30; i < count; i++) nodes.push(node(BLOCK, {last: i}), node(IF, {right: i, third: i - 1}));
  check(nodes, symbols);

  // A path through every row of the table, in both directions.
  const chain = [node(33)];
  while (chain.length < 900) chain.push(node(BLOCK, {last: chain.length - 1}));
  check(chain, []);
  check(chain.map((_, i) => i === 899 ? node(34) : node(BLOCK, {last: i + 1})), []);

  // A branch is only read when the ones before it answer yes.
  const guarded = [node(17), node(33), node(IF, {right: 0, third: 99}), node(IF, {right: 99}), node(IF, {right: 1, third: 99}),
                   node(BLOCK, {last: 99}), node(BLOCK, {last: 99, flags: EARLY}), node(CALL, {symbol: 5}), node(IF, {right: 99, third: 0})];
  const {p, readOnly} = programTables(guarded, [], []);
  readOnly(() => {
    for (const i of [2n, 3n, 6n]) {
      assert.equal(call(p, i), 0);
      no++;
    }
    for (const i of [4n, 5n, 7n, 8n, 99n, 1n << 32n]) {
      assert.throws(() => call(p, i), /unreachable|unexpected import call/);
      faults++;
    }
  });
  console.log("check_bottom", yes, "closed and", no, "other rows,", faults, "out-of-range traps");
}
