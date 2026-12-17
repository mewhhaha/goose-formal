// The link is a signed i32. Resolve each table through its own
// header. Invalid indices in untaken branches must remain unread.
export function linearLookup(assert, name, call, programTables) {
  const storage = name === "lin_is_storage_place";
  const flag = 1n << 34n, min = -(1n << 63n), max = ~min;
  const nodes = [], expected = [], faults = [];
  const miss = storage ? 0 : -1n;
  const lookup = [-1n, 2n, 0n, 1n, 3n, max, min];
  function chain(length, terminal, answer) {
    // All suffixes share the same outcome, including a poisoned
    // left link at a terminal whose gate is false.
    let left = terminal;
    if (typeof terminal === "object") {
      left = nodes.push({left: nodes.length, ...terminal}) - 1;
      expected.push(answer);
    }
    for (let k = 0; k < length; ++k) {
      left = nodes.push({kind: 18, flags: k % 2 ? flag : -1n, left}) - 1;
      expected.push(answer);
    }
  }
  chain(0, {kind: 18, flags: ~flag, symbol: 4}, miss);
  chain(257, {kind: 17, symbol: 1}, storage ? 0 : 2n);
  chain(90, -2147483648, miss);
  chain(3, 2147483647, null);
  for (const kind of [-1, 0, 16, 17, 18, 19, 20, 21, 22, 23, 2147483647]) {
    for (const symbol of [-2147483648, -1, 0, 1, 2, 3, 4, 5, 6, 7, 2147483647]) {
      const vi = lookup[symbol] ?? -1n;
      const linear = vi === 0n || vi === 2n;
      let answer = storage ? Number(kind === 21 || kind === 22) : -1n;
      if (kind === 17) {
        answer = vi >= 3n ? null : storage ? Number(!linear) : linear ? vi : -1n;
      }
      chain(3, {kind, symbol, flags: kind === 18 ? ~flag : flag}, answer);
    }
  }
  const {p, c, rows, readOnly} = programTables(nodes, [], []);
  rows(92, null, 131, [1, 0, 1].map(linear => ({linear})), [["linear", 84, 8]], c);
  rows(116, null, 8, lookup.map(value => ({value})), [["value", 0]], c);
  readOnly(() => {
    for (const [i, result] of expected.entries()) {
      if (result === null) faults.push(BigInt(i));
      else assert.equal(call(p, c, BigInt(i)), result, `node ${i}`);
    }
    for (const start of [min, -1n]) assert.equal(call(p, c, start), miss);
  });
  const returns = expected.length - faults.length + 2;
  faults.push(BigInt(nodes.length), (1n << 32n) + 1n, max);
  for (const i of faults) assert.throws(() => call(p, c, i), /unreachable|unexpected import call/);
  console.log(name, returns, "returns,", faults.length, "traps");
}
