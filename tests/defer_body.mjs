import assert from "node:assert/strict";

const least = -(1n << 63n), greatest = (1n << 63n) - 1n;
const low = -(2 ** 31), high = 2 ** 31 - 1;

const at = (rows, i) => i >= 0n && i < BigInt(rows.length) ? rows[Number(i)] : undefined;

// Whether an open loop entry is a defer of this function or of one that
// encloses it. The entries are read from the last one down. The answer is
// undefined for an absent row and null for owners that form a cycle.
function insideDefer({nodes, symbols, stack, start, count}) {
  for (let i = BigInt.asIntN(64, count - 1n); i >= 0n; i--) {
    const entry = at(stack, i);
    const node = entry && at(nodes, BigInt(entry.node));
    if (!node) return undefined;
    if (node.kind !== 59) continue;
    let fuel = nodes.length + 1;
    for (let k = start; k >= 0n;) {
      if (BigInt(entry.owner) === k) return true;
      const owner = at(nodes, k);
      if (!owner) return undefined;
      if (fuel-- === 0) return null;
      if (owner.kind !== 43 || owner.symbol < 0) break;
      const symbol = at(symbols, BigInt(owner.symbol));
      if (!symbol) return undefined;
      k = BigInt(symbol.owner);
    }
  }
  return false;
}

export function deferBody(call, programTables, stackPointer) {
  const seen = {yes: 0, no: 0, fault: 0}, frame = 4096, size = 120;
  function check({nodes, symbols, stack}, starts, counts, whole = true) {
    const {p, c, bytes, rows} = programTables(nodes, [], symbols);
    rows(1056, null, 114, stack, [["node", 0], ["owner", 16]], c);
    // The random tables skip the comparison, since the memory is large.
    const before = whole && Buffer.from(bytes);
    for (const start of starts) for (const count of counts) {
      bytes.writeBigInt64LE(start, c + 1424);
      bytes.writeBigInt64LE(count, c + 1760);
      const wanted = insideDefer({nodes, symbols, stack, start, count});
      // The compiled function would follow a cycle forever.
      if (wanted === null) continue;
      stackPointer.value = frame;
      if (wanted === undefined) assert.throws(() => call(p, c), /unreachable|unexpected import call abort/);
      else {
        assert.equal(call(p, c), Number(wanted));
        assert.equal(stackPointer.value, frame);
      }
      seen[wanted === undefined ? "fault" : wanted ? "yes" : "no"]++;
    }
    if (whole) {
      // The arguments above are part of c, and the copy of an entry is in
      // the function's own frame. Nothing else changes.
      for (const [at, n] of [[c + 1424, 8], [c + 1760, 8], [frame, size]]) before.copy(bytes, at, at, at + n);
      assert(bytes.equals(before));
    }
  }

  let state = 31;
  const random = n => (state = Math.imul(state, 1103515245) + 12345 >>> 0) % 65521 % n;
  const from = n => Array.from({length: n + 3}, (_, i) => BigInt(i - 1));
  // Function values 1, 2 and 3 are nested in function 0. Nodes 4 to 6 are
  // defers and node 7 is another loop.
  const nodes = [{kind: 1, symbol: 9}, ...[0, 1, 2].map(symbol => ({kind: 43, symbol})),
                 ...[59, 59, 59, 28].map(kind => ({kind, symbol: -1}))];
  const symbols = [0, 1, 2].map(owner => ({owner}));
  const entry = (node, owner) => ({node, owner});
  for (const stack of [[], [entry(4, 0)], [entry(4, 2)], [entry(7, 3)], [entry(4, 0), entry(7, 0), entry(7, 3)],
                       [entry(7, 0), entry(4, 3), entry(5, 3)], [entry(4, 1), entry(9, 0), entry(5, 3)], [entry(5, -1), entry(4, least)]]) {
    check({nodes, symbols, stack}, [least, ...from(8), greatest], [least, least + 1n, ...from(stack.length), greatest]);
  }
  // Functions without a name or with a missing one, and a missing owner.
  for (const [chain, owners] of [[[-1], []], [[low], []], [[0], []], [[0], [-1]], [[0], [least]], [[0], [7]], [[high], [0]]]) {
    check({nodes: [...chain.map(symbol => ({kind: 43, symbol})), {kind: 59, symbol: 0}], symbols: owners.map(owner => ({owner})),
           stack: [entry(chain.length, 5)]}, from(4), [1n]);
  }
  for (let round = 0; round < 3000; round++) {
    const size = 1 + random(9), count = random(5);
    check({nodes: Array.from({length: size}, () => ({kind: [43, 43, 43, 59, 59, 28][random(6)], symbol: random(size + 1) - 1})),
           symbols: Array.from({length: size}, (_, i) => ({owner: random(4) ? i - 1 : random(size)})),
           stack: Array.from({length: count}, () => entry(random(size), random(size)))}, [BigInt(random(size)), BigInt(size - 1)], [BigInt(count)], false);
  }
  assert(Object.values(seen).every(n => n > 0));
  console.log("check_in_defer_body found", seen.yes, "defers, with", seen.no, "misses and", seen.fault, "faults");
}
