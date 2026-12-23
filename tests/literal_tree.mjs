import assert from "node:assert/strict";

const MINUS = 22, PLUS = 21, BITNOT = 48, GLOBAL = 2, MUTABLE = 8;

// Answer straight from the definition, with the same limit on the depth.
export function literal(nodes, symbols, i, depth) {
  if (i < 0 || depth > 64) return false;
  const n = nodes[i];
  if (n.kind === 12) return true;
  if (n.kind === 18 && (n.integer === MINUS || n.integer === BITNOT)) return literal(nodes, symbols, n.left, depth + 1);
  if (n.kind === 19) return literal(nodes, symbols, n.left, depth + 1) && literal(nodes, symbols, n.right, depth + 1);
  if (n.kind !== 17 || n.symbol < 0) return false;
  const s = symbols[n.symbol];
  return (s.flags & GLOBAL) !== 0 && (s.flags & MUTABLE) === 0 && s.node >= 0 && nodes[s.node].left < 0
    && literal(nodes, symbols, nodes[s.node].right, depth + 1);
}

export function literalTree(call, programTables) {
  const node = (kind, more = {}) => ({kind, integer: 0, left: -1, right: -1, symbol: kind === 17 ? -1 : 1 << 20, ...more});
  let yes = 0, no = 0, faults = 0;
  function check(nodes, symbols, depths = [0]) {
    const {p, readOnly} = programTables(nodes, [], symbols);
    readOnly(() => {
      for (let i = -1; i < nodes.length; i++) {
        for (const depth of depths) {
          const answer = literal(nodes, symbols, i, depth);
          assert.equal(call(p, BigInt(i), BigInt(depth)), answer ? 1 : 0, `row ${i} at depth ${depth}`);
          answer ? yes++ : no++;
        }
      }
    });
  }

  // Each operator over each pair of leaves, and every symbol shape.
  const nodes = [node(12, {integer: 7}), node(13), node(17)];
  for (const integer of [PLUS, MINUS, BITNOT, 0]) {
    for (const left of [-1, 0, 1]) nodes.push(node(18, {integer, left}));
  }
  for (const left of [-1, 0, 1]) {
    for (const right of [-1, 0, 1]) nodes.push(node(19, {left, right, integer: PLUS}));
  }
  const symbols = [];
  for (const left of [-1, 0]) {
    for (const right of [-1, 0, 1]) {
      nodes.push(node(10, {left, right}));
      for (const flags of [0, GLOBAL, MUTABLE, GLOBAL | MUTABLE, -1]) {
        symbols.push({flags, node: nodes.length - 1});
        symbols.push({flags, node: -1});
      }
    }
  }
  symbols.forEach((_, symbol) => nodes.push(node(17, {symbol})));
  const names = nodes.length;
  for (let i = names - symbols.length; i < names; i++) nodes.push(node(18, {integer: MINUS, left: i}), node(19, {left: 0, right: i}));
  check(nodes, symbols, [0, 1, 62, 63, 64, 65, 1000]);

  // A chain has one node more at every row. Only the first 65 rows fit.
  const chain = [node(12)];
  while (chain.length < 80) chain.push(node(18, {integer: BITNOT, left: chain.length - 1}));
  check(chain, [], [0, 1, 40, 64, 65]);
  // A cycle ends at the limit, through a unary, a binary or a name.
  check([node(18, {integer: MINUS, left: 0}), node(12), node(17, {symbol: 0}), node(10, {right: 2}), node(19, {left: 1, right: 2})],
    [{flags: GLOBAL, node: 3}]);

  // An unsafe right operand is never read once the left one fails.
  const guarded = [node(13), node(19, {left: 0, right: 99}), node(12), node(19, {left: 2, right: 99}),
                   node(17, {symbol: 5}), node(18, {integer: PLUS, left: 99})];
  const {p, readOnly} = programTables(guarded, [], []);
  readOnly(() => {
    for (const i of [1n, 5n]) {
      assert.equal(call(p, i, 0n), 0);
      no++;
    }
    assert.equal(call(p, 99n, 65n), 0);
    no++;
    for (const [i, depth] of [[3n, 0n], [4n, 0n], [99n, 64n], [1n << 32n, 0n]]) {
      assert.throws(() => call(p, i, depth), /unreachable|unexpected import call/);
      faults++;
    }
  });
  console.log("check_literal_tree", yes, "literal and", no, "other trees,", faults, "out-of-range traps");
}
