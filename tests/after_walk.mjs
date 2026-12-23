import assert from "node:assert/strict";

const narrow = [-(2 ** 31), -1, 0, 1, 2, 3, 2 ** 31 - 1];
const wide = [-(1n << 63n), ...narrow.map(BigInt), 1n << 32n, (1n << 63n) - 1n];

// Run the statements after a finished loop on the original function. The
// oracle is written from the source, with undefined for a rejected read.
// Cycles are only checked against the entry condition, never executed.
export function afterWalk(name, call, programTables) {
  const seen = {hit: 0, miss: 0, fault: 0};
  function expect(args, result) {
    if (result === undefined) {
      assert.throws(() => call(...args), /unexpected import call abort/);
      seen.fault++;
    } else {
      assert.equal(call(...args), result);
      seen[result === -1n ? "miss" : "hit"]++;
    }
  }

  if (name === "cc_cursor_symbol") {
    const deref = {kind: 18, integer: 23n};
    for (const kind of [16, 17, 18, 19, -1]) {
      for (const integer of [22n, 23n, (1n << 32n) + 23n]) {
        for (const symbol of [-(2 ** 31), -1, 0, 7, 2 ** 31 - 1]) {
          for (const left of narrow.filter(i => i < 0 || i > 2)) {
            const nodes = [{...deref, left: 1}, {...deref, left: 2}, {kind, integer, left, symbol}];
            const {p, readOnly} = programTables(nodes, [], []);
            readOnly(() => {
              for (const i of wide) {
                // Rows 0 and 1 lead to row 2. Its own link is either
                // a sentinel or a missing row.
                const more = kind === 18 && integer === 23n;
                expect([p, i], i < 0n ? -1n : i > 2n || (more && left >= 0) ? undefined :
                  kind === 17 ? BigInt(symbol) : -1n);
              }
            });
          }
        }
      }
    }
  } else {
    for (const kind of [4n, 5n, 6n, 7n, 8n, (1n << 32n) + 5n, (1n << 32n) + 7n]) {
      for (const element of wide.filter(i => i < 0n || i > 2n)) {
        const types = [{kind: 7n, element: 1n}, {kind: 7n, element: 2n}, {kind, element}];
        const nodes = narrow.map(type => ({type}));
        const {p, readOnly} = programTables(nodes, types, []);
        readOnly(() => {
          for (const node of [...wide, 4n, 5n, 6n, 7n]) {
            const type = node < 0n ? -1n : nodes[node] && BigInt(nodes[node].type);
            expect([p, node], type === undefined ? undefined : type < 0n ? -1n :
              type > 2n || (kind === 7n && element >= 0n) ? undefined :
              kind === 5n || kind === 6n ? 2n : -1n);
          }
        });
      }
    }
  }
  assert(Object.values(seen).every(n => n > 0));
  console.log(name, "passed", seen.hit, "results,", seen.miss, "misses and", seen.fault, "faults after the loop");
}
