// The source record may describe a shorter span than the token table.
// Look for the first matching column, then walk only the bytes in reach.
import assert from "node:assert/strict";

export function tokenColumn(call, memory) {
  const page = memory.grow(1) * 65536;
  const bytes = Buffer.from(memory.buffer, page, 65536);
  const p = 13, text = 947, sources = 1235, tokens = 1483, columns = 6841;
  const data = Buffer.from("abc\ndef\rxyz\npqr");
  let answered = 0, faults = 0;
  bytes.fill(0x5c);
  data.copy(bytes, text);
  function slice(offset, header, base, n) {
    bytes.writeUInt32LE(page + header, p + offset);
    bytes.fill(0, header, header + 24);
    bytes.writeUInt32LE(page + base, header);
    bytes.writeUInt32LE(n, header + 4);
  }
  slice(0, 509, text, data.length);
  slice(8, 553, sources, 2);
  slice(12, 585, tokens, 128);
  const missing = Symbol("missing");
  function run(token, expected) {
    const label = `token_column(${token})`;
    const before = Buffer.from(bytes);
    if (expected === missing) {
      assert.throws(() => call(page + p, token), /unexpected import call abort/, label);
      ++faults;
    } else {
      assert.equal(call(page + p, token), BigInt(expected), label);
      ++answered;
    }
    assert.deepEqual(bytes, before, label);
  }
  run(-1n, missing);
  run(128n, missing);
  run(1n << 32n, missing);
  for (const count of [0, 1, 2, 5, 65]) {
    slice(44, 627, columns, count);
    // Include negative keys, duplicates with different values and signed columns.
    const items = Array.from({length: count}, (_, i) =>
      ({token: count === 1 ? 0 : (i >> 1) * 3 - 3, column: i % 2 ? i + 99 : i - 130}));
    items.forEach((value, i) => {
      bytes.writeInt32LE(value.token, columns + 8 * i);
      bytes.writeInt32LE(value.column, columns + 8 * i + 4);
    });
    for (const token of [0, 1, 3, 6, 9, 42, 87, 90, 93, 127]) {
      const row = tokens + 32 * token;
      bytes.writeUInt16LE(65535, row + 28);
      run(BigInt(token), missing);
      for (const [source, origin, length] of [[0, 0, 8], [1, 2, 3], [1, 8, 7]]) {
        bytes.writeUInt16LE(source, row + 28);
        bytes.writeBigInt64LE(BigInt(origin), sources + source * 65 + 16);
        bytes.writeBigInt64LE(BigInt(length), sources + source * 65 + 24);
        for (const kind of [0, 30]) {
          bytes[row + 30] = kind;
          for (const [start, end] of [[0, 1], [3, 4], [4, 4], [7, 8], [8, 9], [9, 11],
                                     [12, 14], [15, 15], [-3, -1], [19, 23], [12, 25]]) {
            bytes.writeInt32LE(start, row + 8);
            bytes.writeInt32LE(end, row + 12);
            const hit = end > origin + length && items.find(v => v.token === token);
            const position = kind === 0 ? end : start;
            let answer;
            if (hit) answer = hit.column;
            else if (position > data.length) answer = missing;
            else if (position <= origin) answer = 1;
            else {
              const line = data.subarray(origin, position);
              answer = line.length - line.lastIndexOf(10);
            }
            run(BigInt(token), answer);
          }
        }
      }
    }
  }
  assert(answered > 2500 && faults > 200);
  console.log("token_column matched", answered, "columns and", faults, "out-of-range aborts");
}
