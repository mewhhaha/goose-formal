import assert from "node:assert/strict";

import { bound } from "./nested_calls.mjs";

const VARIABLE = 10, NAME = 17, REFERENCE = 7n, GLOBAL = 2n, PARAMETER = 4n;
const least = -(1n << 63n), greatest = (1n << 63n) - 1n;

// Decide if a name refers to a fresh local of a declaration. The oracle
// follows the source. It returns undefined if a visited link has no row.
function reference(nodes, types, symbols, id, owner) {
  const n = nodes[id];
  if (!n) return undefined;
  if (n.kind !== NAME || n.symbol < 0) return false;
  const s = symbols[n.symbol];
  if (!s) return undefined;
  if (s.type < 0n) return false;
  if (!types[s.type]) return undefined;
  if (types[s.type].kind === REFERENCE || (s.flags & (PARAMETER | GLOBAL)) !== 0n) return false;
  return bound(nodes, owner, BigInt(n.symbol), 0n);
}

export function nestedEntry(call, programTables, globals) {
  const seen = {yes: 0, no: 0, fault: 0};
  function check(nodes, types, symbols, ids, owners) {
    const {p, bytes} = programTables(nodes, types, symbols);
    const before = Buffer.from(bytes);
    for (const id of ids) {
      for (const owner of owners) {
        const result = reference(nodes, types, symbols, id, owner);
        if (result === undefined) {
          assert.throws(() => call(p, id, owner), /unreachable|unexpected import call abort/);
          seen.fault++;
        } else {
          assert.equal(call(p, id, owner), Number(result));
          seen[result ? "yes" : "no"]++;
        }
        assert(bytes.equals(before));
        assert.equal(globals.a.value, 0);
      }
    }
  }

  const node = (more = {}) => ({kind: NAME, symbol: -1, first: -1, next: -1, left: -1, right: -1, third: -1, ...more});
  const variable = (symbol, more = {}) => node({kind: VARIABLE, symbol, ...more});
  const local = (more = {}) => ({type: 0n, flags: 0n, ...more});
  const plain = {kind: 1n};
  const rows = [least, -1n, 0n, 1n, 2n, 3n, 4n, 1n << 32n, greatest];

  // The kind and symbol of the expression, below and above the i32 range
  // of the constant.
  for (const kind of [NAME, VARIABLE, 16, 18, 0, -1, NAME - 2 ** 31, 2 ** 31 - 1, -(2 ** 31)]) {
    for (const symbol of [0, 1, 2, -1, -(2 ** 31), 2 ** 31 - 1]) {
      check([node({kind, symbol}), variable(0, {next: 2}), variable(1), node({first: 1})],
            [plain], [local(), local()], rows, rows);
    }
  }
  // Every sign and bound of the type, its kind, and each flag.
  for (const type of [least, -1n, 0n, 1n, 2n, 1n << 32n, greatest]) {
    for (const kind of [REFERENCE, 0n, 6n, 8n, 15n, -1n, 7n + (1n << 32n), least]) {
      check([node({symbol: 1}), variable(1)], [{kind}, plain], [local(), local({type})], [0n, 1n], [0n, 1n]);
    }
  }
  for (let bit = 0n; bit < 64n; bit++) {
    for (const flags of [1n << bit, ~(1n << bit), PARAMETER | GLOBAL | 1n << bit]) {
      check([node({symbol: 0}), variable(0)], [plain], [local({flags: BigInt.asIntN(64, flags)})], [0n], [-1n, 0n, 1n]);
    }
  }
  // The search starts at depth zero. Its last call is 128 links below the owner.
  for (const link of ["first", "left", "right", "third"]) {
    const chain = Array.from({length: 131}, (_, i) => node({symbol: 0, [link]: i + 1}));
    chain.push(variable(0));
    check(chain, [plain], [local()], [0n, 130n], [0n, 1n, 2n, 3n, 4n, 131n]);
  }
  // A question that needs no search ignores a broken owner.
  check([node(), node({symbol: 0, left: 9}), variable(0)], [plain, {kind: REFERENCE}], [local({type: 1n})], [0n, 1n, 2n], rows);

  let state = 11;
  const random = n => (state = Math.imul(state, 1103515245) + 12345 >>> 0) % 65521 % n;
  for (let round = 0; round < 600; round++) {
    const count = 2 + random(8);
    const nodes = Array.from({length: count}, (_, i) => {
      const link = () => i + 1 < count && random(2) ? i + 1 + random(count - i - 1) : -1;
      return node({kind: [VARIABLE, NAME, NAME, NAME, 3][random(5)], symbol: random(4) - 1,
                   first: link(), next: link(), left: link(), right: link(), third: link()});
    });
    const symbols = Array.from({length: 3}, () => local({type: BigInt(random(5) - 1), flags: BigInt([0, 0, 1, 8, 2, 4][random(6)])}));
    check(nodes, [plain, {kind: 8n}, {kind: random(2) ? REFERENCE : 0n}], symbols, [0n, 1n], [-1n, 0n, 1n, BigInt(count - 1)]);
  }
  assert(Object.values(seen).every(n => n > 0));
  console.log("validation_fresh_local found", seen.yes, "fresh locals, with", seen.no, "others and", seen.fault, "faults");
}
