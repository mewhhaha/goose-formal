import assert from "node:assert/strict";
import { literal } from "./literal_tree.mjs";
import { constant } from "./float_tree.mjs";

const GLOBAL = 2, MUTABLE = 8, LITERAL = 256, UNSIGNED = 1, MINUS = 22;
const VARIABLE = 10, INTEGER = 12, FLOAT = 13, NAME = 17, UNARY = 18, BINARY = 19;

// The first built-in type with the same representation.
export function numeric(types, id) {
  if (id <= 11 || types[id].kind !== 3 && types[id].kind !== 4) return id;
  const t = types[id];
  if (t.kind === 4) return t.count === 32 ? 10 : 11;
  if (t.storage === 1) return 5;
  const first = t.flags & UNSIGNED ? 6 : 2, found = types.slice(first, first + 4).findIndex(u => u.count === t.count);
  return found < 0 ? id : first + found;
}

function scalar({nodes, types, symbols}, i) {
  const n = nodes[i];
  if (n.kind === NAME && n.symbol >= 0 && (symbols[n.symbol].flags & LITERAL) !== 0) return true;
  const type = numeric(types, n.type);
  if (type >= 2 && type <= 9) return literal(nodes, symbols, i, 0);
  return (type === 10 || type === 11) && constant({nodes, types, symbols}, i, 0);
}

export function literalScalar(call, programTables) {
  const node = (kind, type, more = {}) => ({kind, type, integer: 0, left: -1, right: -1, symbol: kind === NAME ? -1 : 1 << 20, ...more});
  let yes = 0, no = 0, faults = 0;
  function check(nodes, types, symbols) {
    const {p, readOnly} = programTables(nodes, types, symbols);
    readOnly(() => {
      assert.equal(call(p, 0n), scalar({nodes, types, symbols}, 0) ? 1 : 0);
      for (let i = 0; i < nodes.length; i++) {
        const answer = scalar({nodes, types, symbols}, i);
        assert.equal(call(p, BigInt(i)), answer ? 1 : 0, `row ${i}`);
        answer ? yes++ : no++;
      }
      for (const i of [-1n, BigInt(nodes.length), 1n << 32n]) {
        assert.throws(() => call(p, i), /unreachable|unexpected import call/);
        faults++;
      }
    });
  }

  const types = [...Array(12)].map((_, id) => ({kind: 0, count: id >= 2 && id <= 9 ? 8 << (id - 2) % 4 : 0, flags: 0, storage: 0}));
  types.push({kind: 4, count: 32, flags: 0, storage: 0}, {kind: 4, count: 64, flags: 0, storage: 0}, {kind: 7, count: 32, flags: 0, storage: 0},
             {kind: 3, count: 16, flags: 0, storage: 0}, {kind: 3, count: 32, flags: 1, storage: 0}, {kind: 3, count: 8, flags: 0, storage: 1},
             {kind: 3, count: 7, flags: 0, storage: 0});

  // Every type over a literal, a number, an operator on each and every
  // kind of name. A literal parameter needs neither a type nor a tree.
  const nodes = [node(INTEGER, 5), node(FLOAT, 11), node(VARIABLE, 0, {right: 0}), node(VARIABLE, 0, {right: 1})];
  const symbols = [2, 3].flatMap(at => [0, GLOBAL, MUTABLE, LITERAL, LITERAL | MUTABLE, LITERAL - 1, -1].map(flags => ({flags, node: at})));
  symbols.push({flags: LITERAL, node: -1}, {flags: GLOBAL, node: -1});
  for (let type = -2; type < types.length; type++) {
    nodes.push(node(INTEGER, type), node(FLOAT, type), node(NAME, type), node(VARIABLE, type));
    for (const left of [0, 1]) nodes.push(node(UNARY, type, {integer: MINUS, left}), node(BINARY, type, {left: 0, right: left}));
    symbols.forEach((_, symbol) => nodes.push(node(NAME, type, {symbol})));
  }
  check(nodes, types, symbols);

  // The trees start at depth zero, so exactly 65 rows of a chain fit.
  for (const [kind, type] of [[INTEGER, 5], [FLOAT, 10]]) {
    const chain = [node(kind, type)];
    while (chain.length < 80) chain.push(node(UNARY, type, {integer: MINUS, left: chain.length - 1}));
    const before = yes;
    check(chain, types, []);
    assert.equal(yes - before, 65);
  }

  // A literal parameter is accepted before its type is read. A type that
  // is not numeric rejects a node before its tree is read.
  const {p, readOnly} = programTables([node(NAME, 99, {symbol: 0}), node(UNARY, 0, {integer: MINUS, left: 99}), node(INTEGER, 99),
    node(UNARY, 5, {integer: MINUS, left: 99}), node(NAME, 5, {symbol: 5})], types, [{flags: LITERAL, node: 99}]);
  readOnly(() => {
    assert.equal(call(p, 0n), 1);
    assert.equal(call(p, 1n), 0);
    yes++, no++;
    for (const i of [2n, 3n, 4n]) {
      assert.throws(() => call(p, i), /unreachable|unexpected import call/);
      faults++;
    }
  });
  console.log("check_literal_scalar", yes, "literal and", no, "other nodes,", faults, "out-of-range traps");
}
