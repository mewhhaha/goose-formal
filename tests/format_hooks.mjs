// The scanner changes the checker cursor before examining a symbol from
// the program. A successful comparison must stop at the first user hook.
import assert from "node:assert/strict";

export function formatHooks(call, {memory}, wasm) {
  const word = Buffer.from("format");
  assert(wasm.static_views.some(v => Buffer.from(v.bytes).equals(word)));
  const start = memory.grow(1) * 65536;
  const page = Buffer.from(memory.buffer, start, 65536);
  const program = 11, checker = 399, text = 4099, tokens = 5001, symbols = 65536 - 112 * 256;
  const names = ["", "FORMAT", "format!", "forma", "format", "format\0", "formAt", "forMat"];
  const rows = [
    // token, node, owner, flags
    [-1, 0, -1, 0], [1n << 45n, 1, -1, 0], [4, -1, -1, 0], [4, 0, 0, 0],
    [4, 8, -1, 64], [4, 1, -1, 65], ...names.map((_, i) => [i, 1, -1, 0]),
    [4, (1n << 63n) - 1n, -(1n << 63n), 1n << 62n],
  ];
  const hook = ([i, node, owner, flags]) =>
    node >= 0 && owner < 0 && names[i] === "format" && (BigInt(flags) & 64n) === 0n;
  const misses = rows.filter(r => !hook(r));
  const counts = {present: 0, found: 0, missing: 0, skipped: 0};
  function header(slot, location, data, length) {
    page.writeUInt32LE(start + location, program + slot);
    page.fill(0, location, location + 24);
    page.writeUInt32LE(start + data, location);
    page.writeUInt32LE(length, location + 4);
  }
  function run(list, cursor, seen) {
    page.fill(0xa6);
    let pos = 0;
    for (const [i, name] of names.entries()) {
      page.writeInt32LE(pos, tokens + i * 32 + 8);
      pos += page.write(name, text + pos);
      page.writeInt32LE(pos, tokens + i * 32 + 12);
      pos++;
    }
    header(0, 3101, text, pos);
    header(12, 3133, tokens, names.length);
    header(48, 3165, symbols, list.length);
    for (const [i, [token, node, owner, flags]] of list.entries()) {
      const at = symbols + 112 * i;
      page.writeBigInt64LE(BigInt(token), at);
      page.writeBigInt64LE(BigInt(node), at + 16);
      page.writeBigInt64LE(BigInt(flags), at + 40);
      page.writeBigInt64LE(BigInt(owner), at + 56);
    }
    page.writeBigInt64LE(BigInt(cursor), checker + 56);
    page[checker + 64] = Number(seen);
    const expected = Buffer.from(page);
    let found = seen, next = cursor;
    while (!found && next < list.length) found = hook(list[next++]);
    expected.writeBigInt64LE(BigInt(next), checker + 56);
    expected[checker + 64] = Number(found);
    assert.equal(call(start + program, start + checker), Number(found));
    assert(page.equals(expected), `scan of ${list.length} symbols from ${cursor}`);
    if (seen) counts.present++;
    else if (found) counts.found++;
    else if (next === cursor) counts.skipped++;
    else counts.missing++;
  }
  for (const n of [0, 1, 2, rows.length, 63, 256]) {
    const list = Array.from({length: n}, (_, i) => misses[i % misses.length]);
    for (const cursor of new Set([0, n >> 1, n, n + 1])) {
      run(list, cursor, false);
      run(list, cursor, true);
      if (n) {
        for (const row of rows) {
          const sample = list.slice();
          sample[n >> 1] = row;
          if (n > 2) sample[n - 1] = rows.at(-1);
          run(sample, cursor, false);
        }
      }
    }
  }
  assert(Object.values(counts).every(n => n > 0));
  console.log("Compared hook scans and entire program and checker pages", counts);
}
