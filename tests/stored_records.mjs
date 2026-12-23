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
