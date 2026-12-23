import assert from "node:assert/strict";

const NAME = 17, PLAIN = [12, 13, 14, 15, 16, 47];
const least = -(1n << 63n), greatest = (1n << 63n) - 1n;

// Look for a name of the symbol in an expression. The oracle follows the
// source. It returns undefined if a visited link has no row.
export function mentions(nodes, id, symbol, depth) {
  if (id < 0n || depth > 24n) return true;
  const n = nodes[id];
  if (!n) return undefined;
  if (n.kind === NAME) return BigInt(n.symbol) === symbol;
  if (PLAIN.includes(n.kind)) return false;
  for (const i of [n.left, n.right, n.third]) {
    const found = i >= 0 ? mentions(nodes, BigInt(i), symbol, depth + 1n) : false;
    if (found !== false) return found;
  }
  for (let i = n.first; i >= 0; i = nodes[i].next) {
    const found = mentions(nodes, BigInt(i), symbol, depth + 1n);
    if (found !== false) return found;
    // Past the cutoff the answer is yes, so a no means that the row exists.
  }
  return false;
}

export function heapSearch(call, programTables, globals) {
  const seen = {yes: 0, no: 0, fault: 0};
  function check(nodes, ids, symbols, depths = [0n]) {
    const {p, bytes} = programTables(nodes, [], []);
    const before = Buffer.from(bytes);
    for (const id of ids) {
      for (const symbol of symbols) {
        for (const depth of depths) {
          const result = mentions(nodes, id, symbol, depth);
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

  const node = (more = {}) => ({kind: 20, symbol: -1, first: -1, next: -1, left: -1, right: -1, third: -1, ...more});
  const name = (symbol, more = {}) => node({kind: NAME, symbol, ...more});
  const leaf = (more = {}) => node({kind: 12, ...more});
  const links = ["first", "left", "right", "third"];
  const extremes = [least, -1n, 0n, 1n, 2n, 1n << 32n, greatest];

  // One child behind each link, below every kind of parent.
  for (const kind of [NAME, ...PLAIN, 0, 11, 18, 46, 48, -1, 2 ** 31 - 1, -(2 ** 31)]) {
    for (const link of [...links, "next"]) {
      check([node({kind, symbol: 1, [link]: 1}), name(2), name(1)], [0n], extremes);
      check([node({kind, symbol: 1, [link]: 1}), leaf({symbol: 2})], [0n], extremes);
    }
  }
  check([name(-1), name(-(2 ** 31)), name(2 ** 31 - 1)],
        [least, -1n, 0n, 1n, 2n, 3n, 1n << 32n, greatest], [...extremes, -(1n << 31n), (1n << 31n) - 1n, (1n << 32n) - 1n],
        [least, -1n, 0n, 24n, 25n, greatest]);

  // The operands come before the children. A match hides a later broken
  // link, and a broken link hides a later match.
  for (const broken of [5, 2 ** 31 - 1]) {
    for (const link of links) {
      const row = {left: 1, right: 2, third: 3, first: 4};
      check([node({...row, [link]: broken}), name(1), name(2), name(3), name(4)], [0n], [1n, 2n, 3n, 4n, 5n]);
    }
    check([node({first: 1}), name(1, {next: 2}), name(2, {next: broken})], [0n], [1n, 2n, 3n]);
    // Past the cutoff a call answers before it reads the broken row.
    for (const link of links) check([node({[link]: broken})], [0n], [1n], [0n, 23n, 24n]);
  }

  // The cutoff counts nested calls. Every link adds one to the depth.
  for (const link of links) {
    const chain = Array.from({length: 27}, (_, i) => node({[link]: i + 1}));
    chain.push(leaf());
    check(chain, [0n, 1n, 2n, 3n, 4n, 27n], [5n], [0n, 1n, 2n, 23n, 24n, 25n]);
    check([node({[link]: 0})], [0n], [1n], [0n, 20n]);
  }
  // Siblings do not add to the depth.
  const siblings = Array.from({length: 1000}, (_, i) => leaf({next: i < 998 ? i + 1 : -1}));
  siblings[0] = node({first: 1});
  siblings[999] = name(9);
  siblings[998].next = 999;
  check(siblings, [0n], [8n, 9n], [0n, 23n]);
  // A sibling cycle ends only if a match comes first.
  check([node({first: 1}), node({next: 2, left: 3}), node({next: 1, right: 4}), name(6), name(7)], [0n], [6n, 7n]);

  // Shared children, over many small tables.
  let state = 7;
  const random = n => (state = Math.imul(state, 1103515245) + 12345 >>> 0) % 65521 % n;
  for (let round = 0; round < 400; round++) {
    const count = 2 + random(9);
    const nodes = Array.from({length: count}, (_, i) => {
      const link = () => i + 1 < count && random(2) ? i + 1 + random(count - i - 1) : -1;
      return node({kind: [NAME, NAME, 12, 47, 20, 20, 20][random(7)], symbol: random(4),
                   first: link(), next: link(), left: link(), right: link(), third: link()});
    });
    check(nodes, [0n, 1n], [0n, 1n, 2n, 3n], [0n, 21n, 23n]);
  }
  assert(Object.values(seen).every(n => n > 0));
  console.log("cg_heap_expr_mentions_sym found", seen.yes, "mentions, with", seen.no, "misses and", seen.fault, "faults");
}
