// The sorter compares two unsigned hashes before consulting the two names.
import assert from "node:assert/strict";

function read(list, i) {
  if (i < 0 || i >= list.length) throw new RangeError();
  return list[i];
}

function order(a, b) {
  return a < b ? -1n : a > b ? 1n : 0n;
}

export function compareIsland(name, call, programTables) {
  const high = 1n << 63n;
  const text = [97, 98, 97, 98, 255, 97, 98, 127, 0, 0, 65, 65, 98, 97, 65];
  // Equal names at different offsets, prefixes, high bytes, and ranges whose
  // ends are out of bounds but whose first byte may decide the order.
  const tokens = [[0, 2], [2, 4], [2, 5], [5, 8], [8, 11], [9, 18],
                  [0, 1], [4, 5], [-2, -2], [5, 1], [-1, 0], [10, 18], [11, 13], [13, 15],
                  [-2147483648, -2147483648], [2147483647, 2147483647],
                  [0, -2147483648], [1, -2147483647], [0, 2147483647], [1, 2147483647]]
    .map(([start, end]) => ({start, end}));
  const symbols = [0, -high, ...[...tokens.keys()].slice(1), 1n << 32n, -1].map(token => ({token}));
  const nodes = [3, 0, 2, 1, ...[...symbols.keys()].slice(4), -2147483648, symbols.length].map(symbol => ({symbol}));
  const {p, bytes, rows, readOnly} = programTables(nodes, [], symbols);
  rows(0, 1173, 1, text.map(value => ({value})), [["value", 0, 8]]);
  rows(12, 1213, 32, tokens, [["start", 8, 32], ["end", 12, 32]]);
  // Keep the three unaligned slices below the program's trailing tables.
  const tables = nodes.length * 64 + symbols.length * 112 + tokens.length * 32 + text.length;
  assert(6001 + 3 * 256 <= bytes.length - tables);
  function token(fns, i) {
    const {symbol} = read(nodes, read(fns, i));
    return symbol < 0 ? -1 : read(symbols, symbol).token;
  }
  function expected(h0, h1, fns, a, b) {
    for (const hash of [h0, h1]) {
      const byHash = order(read(hash, a), read(hash, b));
      if (byHash) return byHash;
    }
    const ta = token(fns, a), tb = token(fns, b);
    if (ta < 0 || tb < 0) return order(ta >= 0, tb >= 0);
    const x = read(tokens, ta), y = read(tokens, tb);
    const m = x.end - x.start, n = y.end - y.start;
    for (let i = 0; i < Math.min(m, n); i++) {
      const byByte = order(read(text, x.start + i), read(text, y.start + i));
      if (byByte) return byByte;
    }
    return order(m, n);
  }

  let returns = 0, faults = 0;
  function compare(h0, h1, fns) {
    const packed = [h0, h1, fns].map((xs, j) => {
      assert(xs.length * 8 <= 256);
      const at = 6001 + j * 256;
      xs.forEach((v, i) => bytes.writeBigUInt64LE(BigInt.asUintN(64, BigInt(v)), at + 8 * i));
      return BigInt(xs.length) << 32n | BigInt(at);
    });
    readOnly(() => {
      const ids = [...h0.keys(), h0.length, -1, 1n << 32n, -high];
      for (const a of ids) for (const b of ids) {
        const run = () => call(p, ...packed, BigInt(a), BigInt(b));
        const label = `${name}(${h0}, ${h1}, ${fns}, ${a}, ${b})`;
        let answer;
        try {
          answer = expected(h0, h1, fns, a, b);
        } catch (error) {
          assert(error instanceof RangeError);
          assert.throws(run, /unreachable|unexpected import call/, label);
          faults++;
          continue;
        }
        assert.equal(run(), answer, label);
        returns++;
      }
    });
  }

  const keys = [high, 0n, 1n, high - 1n, high + 1n, high * 2n - 1n];
  compare(keys, [], []);
  compare(keys.map(() => high), keys, []);
  // Same length, differing at each of the two byte positions in turn.
  // Nodes 2 and 4 also share a prefix. Looking past the shorter name
  // would reverse their order because the extra bytes compare as 255 and 127.
  const close = [1, 13, 14, 0, 2, 3, 4];
  compare(close.map(() => 0), close.map(() => 1), close);
  const ids = [...nodes.keys()].reverse().concat(-1, 1n << 32n);
  const same = Array(ids.length + 1).fill(high);
  compare(same, same, ids);
  compare(same, same.map((x, i) => x + BigInt(i % 3)), ids);
  assert(returns > 300 && faults > 500);
  console.log(name, returns, "comparisons and", faults, "read faults");
}
