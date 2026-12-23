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
  } else if (name === "check_storage_type") {
    // The type of the operand, seen through references and as it is.
    const types = [{kind: 7n, element: 1n}, {kind: 7n, element: 2n}, {kind: 5n, element: 30n}, {kind: 6n, element: 31n},
      {kind: 4n, element: 32n}, {kind: 7n, element: -1n}, {kind: 7n, element: 9n}];
    const symbols = [{type: 40n}, {type: -5n}];
    const operands = [-1, 0, 1, 2, 3, 4, 5, 6, 7].map(type => ({type}));
    for (const kind of [16, 17, 18, 21, 22, 23]) {
      for (const integer of [22n, 23n, (1n << 32n) + 23n]) {
        for (const symbol of [-(2 ** 31), -1, 0, 1, 2, 9, 2 ** 31 - 1]) {
          const rows = [-1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 2 ** 31 - 1].map(left => ({kind, integer, symbol, left, type: 50 + left % 100}));
          const nodes = [...operands, ...rows];
          const {p, readOnly} = programTables(nodes, types, symbols);
          readOnly(() => {
            for (const i of [-1n, 0n, BigInt(nodes.length), 1n << 32n, ...rows.map((_, i) => BigInt(i + operands.length))]) {
              const node = nodes[i];
              let result = node && BigInt(node.type);
              if (node?.kind === 17 && symbol >= 0 && symbol < symbols.length) result = symbols[symbol].type;
              else if (node?.kind === 21 && symbol >= 0) result = nodes[symbol] && BigInt(nodes[symbol].type);
              else if (node?.kind === 22) {
                let type = nodes[node.left] && BigInt(nodes[node.left].type);
                while (type >= 0n && types[type]?.kind === 7n) type = types[type].element;
                if (type === undefined || (type >= 0n && !types[type])) result = undefined;
                else if (type >= 0n && [5n, 6n].includes(types[type].kind)) result = types[type].element;
              } else if (node?.kind === 18 && integer === 23n) {
                const type = nodes[node.left]?.type;
                if (type === undefined || (type >= 0 && !types[type])) result = undefined;
                else if (type >= 0 && types[type].kind === 7n) result = types[type].element;
              }
              if (result === undefined) {
                assert.throws(() => call(p, i), /unexpected import call abort/);
                seen.fault++;
              } else {
                assert.equal(call(p, i), result);
                seen[result === BigInt(node.type) ? "miss" : "hit"]++;
              }
            }
          });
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
