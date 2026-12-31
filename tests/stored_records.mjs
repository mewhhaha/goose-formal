// Decode a lifetime root with a table behind a reference in the record.
import assert from "node:assert/strict";

const top = (1n << 63n) - 1n;
const wrap = v => BigInt.asIntN(64, v);
const globals = -1000000000;

function decodable({root, cells, order}, enc, base, typed, none) {
  if (enc === 0) return none;
  if (enc === 1) return true;
  if (enc === globals) return root >= 0n;
  if (enc >= 2) return BigInt(enc) - 2n < wrap(3n * base + typed);
  const at = -1 - enc;
  return at < order.length && order[at] >= 0 && order[at] < cells;
}

export function decodeRoot(name, call, programTables) {
  let answers = 0;
  const encodings = [0, 1, 2, 3, 4, 8, 9, 2 ** 31 - 1, -1, -2, -3, -4, -5, -6, -7, globals, globals + 1, -(2 ** 31)];
  for (const root of [-1n, 0n, 7n, -top - 1n]) {
    for (const cells of [0, 1, 3]) {
      for (const order of [[], [0], [2, -1, 1, 0, 3, 2 ** 31 - 1], [-(2 ** 31), 0]]) {
        const {c, bytes, rows, readOnly} = programTables([], [], []);
        const inner = 131; // no alignment is promised, and the two records are apart
        // Neither the parent nor the pointer's neighbours hold a usable table.
        bytes.writeUInt32LE(inner, c + 5044);
        bytes.writeUInt32LE(inner + 24, c + 5040);
        bytes.writeUInt32LE(inner + 24, c + 5048);
        bytes.writeBigInt64LE(root, c + 2808);
        rows(748, null, 4, Array(cells).fill({cell: 0}), [["cell", 0, 32]], c);
        rows(160, null, 4, order.map(symbol => ({symbol})), [["symbol", 0, 32]], inner);
        rows(184, null, 4, Array(9).fill({symbol: 0}), [["symbol", 0, 32]], inner);
        rows(160, null, 4, Array(9).fill({symbol: 0}), [["symbol", 0, 32]], c);
        readOnly(() => {
          for (const enc of encodings) {
            for (const [base, typed] of [[0n, 0n], [2n, 1n], [-1n, 2n], [top, top], [1n << 61n, 1n << 61n]]) {
              for (const none of [false, true]) {
                assert.equal(call(c, enc, base, typed, none) !== 0, decodable({root, cells, order}, enc, base, typed, none));
                answers++;
              }
            }
          }
        });
      }
    }
  }
  console.log(name, "passed", answers, "roots");
}

// The first word of each set indexes 21-byte alternatives in a second
// module table. Only the lookups before the first failed test must exist.
export function decodeSet(name, call, programTables, layout) {
  const offset = key => layout.observed.find(f => f.name === "watch_isl_dec_" + key).offset;
  const fault = Symbol("bounds");
  const at = (xs, i) => {
    if (i < 0 || i >= xs.length) throw fault;
    return xs[i];
  };
  const encodings = [0, 1, 2, 4, 9, 2 ** 31 - 1, globals, -(2 ** 31), -1, -2, -3, -4];
  const alt = (root = 1, from = 0, target = -1, component = -1) => ({root, from, target, component});
  const alternatives = [
    alt(0), alt(), alt(1, 1), alt(1, 0, 1, 0), alt(1, 0, 0, 0), alt(1, 0, 0, 1),
    alt(1, 0, 17), alt(1, 0, 0, 17), alt(1, 0, 1, 17), alt(0, 1, 17, 17),
    ...encodings.flatMap(e => [alt(e), alt(1, e)])
  ];
  const sets = [[-1, 4], [1, 2], [1, 3], [4, 2], [0, 30], [-1, 1], [1, -1],
    [alternatives.length, 1], [1 << 30, 0], [alternatives.length - 1, 2],
    ...alternatives.map((_, i) => [i, 1])].map(([first, count]) => ({first, count}));
  const types = [4, -1], components = [0, -2], cells = 2, order = [1, -1, 2];
  const expected = (root, index, base, typed) => {
    if (index === 0) return true;
    if (index < 0 || index >= sets.length) return false;
    const {first, count} = sets[index];
    for (let i = 0; i < count; i++) {
      const row = at(alternatives, first + i);
      const l = {root, cells, order};
      if (!decodable(l, row.root, base, typed, false) || !decodable(l, row.from, base, typed, true)) return false;
      if (row.target >= 0 && at(types, row.target) < 0) return false;
      if (row.component >= 0 && at(components, row.component) < 0) return false;
    }
    return true;
  };
  let answers = 0, traps = 0;
  for (const [l, inner] of [[34201, 32533], [40619, 48475]]) {
    for (const root of [3n, -1n]) {
      const {bytes, rows, readOnly} = programTables([], [], []);
      rows(offset("sets"), null, 8, sets, [["first", 0, 32], ["count", 4, 32]], 1024);
      rows(offset("alts"), null, 21, alternatives, [["root", 0, 32], ["from", 4, 32],
        ["target", 8, 32], ["component", 16, 32]], 1024);
      bytes.writeUInt32LE(inner, l + 5044);
      bytes.writeBigInt64LE(root, l + 2808);
      const vector = (base, pos, a) => rows(pos, null, 4, a.map(v => ({v})), [["v", 0, 32]], base);
      vector(l, 748, [3, 5]);
      vector(inner, 160, order);
      vector(inner, 496, types);
      vector(inner, 520, components);
      readOnly(() => {
        for (let index = -1; index <= sets.length; index++) {
          for (const [base, typed] of [[0n, 0n], [2n, 1n], [-1n, 2n], [top, top], [1n << 61n, 1n << 61n]]) {
            const invoke = () => call(l, index, base, typed);
            let want;
            try {
              want = expected(root, index, base, typed);
            } catch (error) {
              if (error !== fault) throw error;
              assert.throws(invoke, {message: "unexpected import call abort"});
              traps++;
              continue;
            }
            assert.equal(invoke(), +want, `${name} set ${index}, base ${base}, typed ${typed}`);
            answers++;
          }
        }
      });
    }
  }
  console.log(name, "matched", answers, "set decodings and", traps, "traps");
}
