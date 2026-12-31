// Look up a class in a frame of a record and then in a list of its own.
import assert from "node:assert/strict";

const top = (1n << 63n) - 1n;
const wrap = v => BigInt.asIntN(64, v);

function ordinal(frames, typed, frame, root) {
  if (frame < 0n || frame >= BigInt(frames.length)) return null; // the bounds check aborts
  const {classes, base} = frames[Number(frame)];
  const own = wrap(3n * base);
  if (root >= classes && root < wrap(classes + own)) return wrap(root - classes);
  const i = typed.indexOf(root);
  return i < 0 ? -1n : wrap(own + BigInt(i));
}

export function classOrdinal(name, call, programTables) {
  const frames = [
    {classes: 0n, base: 0n}, {classes: 5n, base: 2n}, {classes: 4n, base: 1n << 32n},
    // Arithmetic that the entry condition excludes still has to agree.
    {classes: top - 2n, base: 1n}, {classes: -9n, base: top}, {classes: -top, base: -1n},
  ];
  let answers = 0, aborts = 0;
  for (const size of [0, 1, 2, 9, 130]) {
    // The first of two equal roots counts.
    const typed = Array.from({length: size}, (_, i) => i % 7 === 3 ? 4n : BigInt(i) * 11n - 30n);
    if (size) typed[size - 1] = 1n << 33n;
    const {c, bytes, rows, readOnly} = programTables([], [], []);
    rows(256, null, 704, frames, [["classes", 342], ["base", 358]], c);
    const start = 9001; // no alignment is promised
    typed.forEach((root, i) => bytes.writeBigInt64LE(root, start + 8 * i));
    // A read past the end finds a root that no row has.
    bytes.writeBigInt64LE(77n, start + 8 * size);
    const slice = BigInt(size) << 32n | BigInt(start);
    const roots = [0n, 4n, 5n, 7n, 10n, 11n, 77n, -30n, -1n, 1n << 33n, top, top - 1n, -top - 1n];
    readOnly(() => {
      for (const frame of [-top - 1n, -1n, ...frames.keys(), frames.length, 1n << 32n].map(BigInt)) {
        for (const root of roots) {
          const answer = ordinal(frames, typed, frame, root);
          if (answer === null) {
            assert.throws(() => call(c, frame, root, slice), /unreachable|unexpected import call/);
            aborts++;
          } else {
            assert.equal(call(c, frame, root, slice), answer);
            answers++;
          }
        }
      }
    });
  }
  console.log(name, "passed", answers, "class numbers and", aborts, "bounds aborts");
}

// The root encoder can return a pair before it reads either table.
export function encodeRoot(name, call, programTables) {
  const high = 2 ** 31 - 1;
  const roots = [
    null, null, null, [0, 0, -1], [-1, 0, 1], [-1, 0, 0], [0, 1, -1], [0, 0, 0],
    [-(2 ** 31), 0, -1], [high, 0, -1], [1, 0, -1], [2, 0, -1], [3, 0, -1],
    [4, 0, -1], [-1, 0, 2],
  ].map(row => {
    const [symbol, frame, owner] = row ?? [-1, 1, -1];
    return {symbol, frame, owner};
  });
  const defaults = [2n, 1n, (-top - 1n) | 2n, 3n, 2n].map(flags => ({flags}));
  let returns = 0, faults = 0;
  function check(typed, {global = 2n, symbols = defaults, order = [3, 8, high, -1, 0],
                         classes = 100n, base = 2n, limit = roots.length, alias = false} = {}) {
    const frames = [{classes: 100n, base: 2n}, {classes, base}];
    const {p, c, bytes, rows, readOnly} = programTables([], [], symbols);
    const inner = 8143;
    bytes.writeBigInt64LE(global, c + 2808);
    bytes.writeUInt32LE(inner, c + 5044);
    rows(64, null, 63, roots.slice(0, limit), [["symbol", 0, 32], ["frame", 4, 32], ["owner", 52, 32]], c);
    rows(256, null, 704, frames, [["classes", 342], ["base", 358]], c);
    rows(136, null, 4, order.map(value => ({value})), [["value", 0, 32]], inner);
    // Reading the unaligned slice may alias a field of the selected frame.
    const ptr = alias ? bytes.readUInt32LE(c + 256) + 704 + 358 : 10001;
    if (alias) {
      assert.deepEqual(typed, [bytes.readBigInt64LE(ptr)]);
    } else {
      typed.forEach((v, i) => bytes.writeBigInt64LE(v, ptr + 8 * i));
      bytes.writeBigInt64LE(4n, ptr + 8 * typed.length);
    }
    const slice = BigInt(typed.length) << 32n | BigInt(ptr);
    function answer(r, fid, allow) {
      if (r < 0n) return [0, Number(allow)];
      if (r === 0n) return [1, 1];
      if (r === global) return [-1000000000, 1];
      if (r >= limit) return null;
      const {symbol, frame, owner} = roots[r];
      if (fid > 0n && fid === BigInt(owner)) {
        const k = ordinal(frames, typed, fid, r);
        if (k === null) return null;
        return k < 0n ? [0, 0] : [Number(BigInt.asIntN(32, k + 2n)), 1];
      }
      if (!frame && owner < 0 && symbol >= 0 && symbol < symbols.length && (symbols[symbol].flags & 2n)) {
        if (symbol >= order.length) return null;
        if (order[symbol] >= 0) return [-1 - order[symbol], 1];
      }
      return [0, 0];
    }
    const ids = [-1n, 0n, 2n, 3n, 4n, ...roots.keys(), roots.length, -top - 1n, top, 1n << 32n];
    readOnly(() => {
      for (const r of new Set(ids.map(BigInt))) {
        for (const fid of [1n, 0n, -1n, 2n, top]) {
          for (const allow of [false, true]) {
            const expected = answer(r, fid, allow);
            const label = name + "(" + [r, fid, typed.length, allow] + ")";
            const run = () => call(p, c, fid, r, slice, allow);
            if (expected === null) {
              assert.throws(run, /unreachable|unexpected import call/, label);
              faults++;
            } else {
              assert.deepEqual(run(), expected, label);
              returns++;
            }
          }
        }
      }
    });
  }
  check([]);
  check([4n, 4n]);
  check([4n], {base: 4n, alias: true});
  check([3n, 4n], {classes: 3n});
  check([5n, 6n, 4n], {base: 715827881n});
  check(Array(127).fill(-11n).concat([4n, 4n]));
  check([4n, 3n], {base: -1n, global: -1n});
  check([4n], {base: top, classes: 3n});
  check([], {base: -top - 1n, global: 0n, symbols: [], order: []});
  check([], {global: 4n, order: []});
  check([], {global: top, limit: 0});
  assert(returns > 1000 && faults > 100);
  console.log(name, returns, "root encodings and", faults, "read faults");
}
