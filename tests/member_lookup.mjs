// Canonical lookup checks token keys directly. The slow path falls back
// to the name comparison, where a missing token has empty spelling.
import assert from "node:assert/strict";

class BadIndex extends Error {}

export function memberLookup(call, programTables) {
  const tokens = [
    {start: 0, end: 3, kind: 1, key: 12},
    {start: 3, end: 6, kind: 1, key: 12},
    {start: 0, end: 3, kind: 1, key: 13},
    {start: 0, end: 3, kind: 1, key: 0},
    {start: 3, end: 6, kind: 1, key: -1},
    {start: 0, end: 3, kind: 2, key: 12},
    {start: 0, end: 0, kind: 1, key: 0},
    {start: 0, end: 4, kind: 1, key: -2147483648},
    {start: -1, end: 7, kind: 1, key: 12},
    {start: 4, end: 3, kind: 0, key: 0},
    {start: 0, end: 3, kind: 1, key: 2147483647}
  ];
  const text = Buffer.from([97, 0, 98, 97, 0, 99]);
  const key = t => t?.kind === 1 && t.key > 0;
  function bytes(t) {
    if (!t) return Buffer.alloc(0);
    if (t.start < 0 || t.end < t.start || t.end > text.length) throw new BadIndex();
    return text.subarray(t.start, t.end);
  }
  const pad = 1n << 19n, low = -(1n << 63n), high = (1n << 63n) - 1n;
  let passed = 0, faults = 0;
  const paths = new Set();
  function find(nodes, first, tok, skip) {
    const wanted = tokens[tok];
    let at = first, ordinal = 0n;
    while (at >= 0n) {
      const row = nodes[at];
      if (!row) throw new BadIndex();
      if (skip && (row.flags & pad) !== 0n) {
        paths.add("pad");
      } else {
        const ft = BigInt(row.token), t = tokens[ft];
        let equal;
        if (key(wanted)) {
          paths.add("canonical");
          if (ft >= 0n && !t) throw new BadIndex();
          equal = ft >= 0n && t.key === wanted.key && t.kind === 1;
        } else {
          paths.add("same name");
          equal = ft === tok || bytes(t).equals(bytes(wanted));
        }
        if (equal) {
          paths.add("hit");
          return [at, ordinal];
        }
      }
      at = BigInt(row.next);
      ordinal++;
    }
    paths.add("miss");
    return [-1n, ordinal];
  }
  const ids = tokens.map((_, i) => i);
  for (const chain of [[2, 1, 0, 3], [3, 5, 6, 9], [-1, 10, 4], [11, -1], [8, 2], [], ids]) {
    const nodes = chain.map((token, i) => ({
      flags: [low + pad, 0n, 2n * pad, pad - 1n, high][i % 5], token,
      next: i + 1 < chain.length ? i + 1 : -2
    }));
    if (chain === ids) nodes.at(-1).next = nodes.length;
    const {p, rows, readOnly} = programTables(nodes, [], []);
    rows(0, 1173, 1, Array.from(text, value => ({value})), [["value", 0, 8]]);
    rows(12, 1213, 32, tokens, [["start", 8, 32], ["end", 12, 32], ["key", 16, 32], ["kind", 30, 8]]);
    readOnly(() => {
      for (const first of new Set([0n, 1n, -1n, low, high, ...chain.map((_, i) => BigInt(i))])) {
        for (const tok of [...ids.map(BigInt), -1n, low, 11n, high]) for (const skip of [false, true]) {
          const label = `check_find_member(${first}, ${tok}, ${skip}) in ${chain}`;
          let result;
          try {
            result = find(nodes, first, tok, skip);
          } catch (error) {
            if (!(error instanceof BadIndex)) throw error;
          }
          if (result === undefined) {
            assert.throws(() => call(p, first, tok, Number(skip)), /unexpected import call abort/, label);
            faults++;
          } else {
            assert.deepEqual(call(p, first, tok, Number(skip)), result, label);
            passed++;
          }
        }
      }
    });
  }
  assert.deepEqual(paths, new Set(["canonical", "same name", "pad", "hit", "miss"]));
  assert(passed > 0 && faults > 0);
  console.log("Compared member searches, ordinals and untouched memory", {passed, faults});
}
