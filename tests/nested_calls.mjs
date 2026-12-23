import assert from "node:assert/strict";

const FUNCTION = 3, VALUE = 43, IMPORT = 1, VARIABLE = 10, NAME = 17;
const least = -(1n << 63n), greatest = (1n << 63n) - 1n;

// Search a subtree for a variable. The oracle follows the source. It
// returns undefined if a visited link has no row.
export function bound(nodes, id, symbol, depth) {
  if (id < 0n || depth > 128n) return false;
  const n = nodes[id];
  if (!n) return undefined;
  if ([FUNCTION, VALUE, IMPORT].includes(n.kind)) return false;
  if (n.kind === VARIABLE && BigInt(n.symbol) === symbol) return true;
  for (let i = n.first; i >= 0; i = nodes[i].next) {
    if (!nodes[i]) return undefined;
    if (n.kind === VARIABLE && BigInt(nodes[i].symbol) === symbol) return true;
    const found = bound(nodes, BigInt(i), symbol, depth + 1n);
    if (found !== false) return found;
  }
  for (const i of [n.left, n.right, n.third]) {
    const found = bound(nodes, BigInt(i), symbol, depth + 1n);
    if (found !== false) return found;
  }
  return false;
}

export function nestedCalls(call, programTables, globals) {
  const seen = {yes: 0, no: 0, fault: 0};
  function check(nodes, ids, symbols, depths = [0n]) {
    const {p, bytes} = programTables(nodes, [], []);
    const before = Buffer.from(bytes);
    for (const id of ids) {
      for (const symbol of symbols) {
        for (const depth of depths) {
          const result = bound(nodes, id, symbol, depth);
          if (result === undefined) {
            assert.throws(() => call(p, id, symbol, depth), /unreachable|unexpected import call abort/);
            seen.fault++;
          } else {
            assert.equal(call(p, id, symbol, depth), Number(result));
            seen[result ? "yes" : "no"]++;
          }
          assert(bytes.equals(before));
          assert.equal(globals.a.value, 0);
        }
      }
    }
  }

  const node = (more = {}) => ({kind: NAME, symbol: -1, first: -1, next: -1, left: -1, right: -1, third: -1, ...more});
  const variable = (symbol, more = {}) => node({kind: VARIABLE, symbol, ...more});
  const extremes = [least, -1n, 0n, 1n, 2n, 1n << 32n, greatest];

  // One child behind each link, below every kind of parent.
  for (const kind of [FUNCTION, VALUE, IMPORT, VARIABLE, NAME, 0, -1, 2 ** 31 - 1, -(2 ** 31)]) {
    for (const link of ["first", "next", "left", "right", "third"]) {
      check([node({kind, symbol: 1, [link]: 1}), variable(2), node({symbol: 2})], [0n], extremes);
      // The child is not a variable, so only its parent's test can match.
      check([node({kind, symbol: 1, [link]: 1}), node({symbol: 2})], [0n], extremes);
    }
  }
  check([variable(-1), variable(-(2 ** 31)), variable(2 ** 31 - 1)],
        [least, -1n, 0n, 1n, 2n, 3n, 1n << 32n, greatest], [...extremes, -(1n << 31n), (1n << 31n) - 1n, (1n << 32n) - 1n],
        [least, -1n, 0n, 128n, 129n, greatest]);

  // A match comes before a broken link in the walk and in each tail call.
  for (const broken of [3, 2 ** 31 - 1]) {
    for (const link of ["first", "left", "right", "third"]) {
      check([node({first: 1, [link]: broken}), variable(1, {next: 2}), variable(2, {next: broken})], [0n], [1n, 2n, 3n]);
      check([node({left: 1, right: 2, [link]: broken}), variable(1), variable(2)], [0n], [1n, 2n, 3n]);
    }
  }

  // The cutoff counts nested calls. Every link adds one to the depth.
  for (const link of ["first", "left", "right", "third"]) {
    const chain = Array.from({length: 132}, (_, i) => node({[link]: i + 1}));
    chain.push(variable(5));
    check(chain, [0n, 3n, 4n, 5n, 132n], [5n], [0n, 1n, 2n, 127n, 128n, 129n]);
    // Each test of a child name runs one call before that child would.
    const named = Array.from({length: 131}, (_, i) => node({[link]: i + 1, kind: i === 128 ? VARIABLE : NAME}));
    named.push(node({symbol: 5}));
    named[129].symbol = 7;
    check(named, [0n, 1n], [7n, 5n]);
  }
  // Siblings do not add to the depth, and a self link stops at the cutoff.
  const siblings = Array.from({length: 1000}, (_, i) => node({next: i < 998 ? i + 2 : -1}));
  siblings[0] = node({first: 1});
  siblings[999] = variable(9);
  siblings[998].next = 999;
  check(siblings, [0n], [8n, 9n]);
  for (const link of ["left", "right", "third"]) check([node({[link]: 0})], [0n], [1n], [0n, 95n]);
  // A sibling cycle ends only if a match comes first.
  check([node({first: 1}), node({next: 2, left: 3}), node({next: 1, right: 4}), variable(6), variable(7)], [0n], [6n, 7n]);

  // Shared children and nested scopes, over many small tables.
  let state = 7;
  const random = n => (state = Math.imul(state, 1103515245) + 12345 >>> 0) % 65521 % n;
  for (let round = 0; round < 400; round++) {
    const count = 2 + random(9);
    const nodes = Array.from({length: count}, (_, i) => {
      const link = () => i + 1 < count && random(2) ? i + 1 + random(count - i - 1) : -1;
      return node({kind: [FUNCTION, VARIABLE, NAME, NAME, NAME][random(5)], symbol: random(4),
                   first: link(), next: link(), left: link(), right: link(), third: link()});
    });
    check(nodes, [0n, 1n], [0n, 1n, 2n, 3n], [0n, 126n, 127n]);
  }
  assert(Object.values(seen).every(n => n > 0));
  console.log("validation_contains_binding found", seen.yes, "bindings, with", seen.no, "misses and", seen.fault, "faults");
}
