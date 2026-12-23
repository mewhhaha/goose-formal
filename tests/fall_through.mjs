import assert from "node:assert/strict";

const scalars = {
  plain: ([b, c], a) => c ? (b ? 6n : 2n) : b ? 5n : a,
  deep: ([b, c, d, e], a) => {
    let x = a, y = 1n;
    if (b) { x = 2n; if (c) { y = 3n; x = y; if (d) return y; } y = 8n; }
    return e ? x : y;
  },
  last: ([b, c], a) => b && c ? 1n : a,
};

export function fallsThrough(name, signature) {
  return name in scalars || name === "local" && signature.projected?.name === "const Table&";
}

export function runBranches(name, call, memory) {
  let calls = 0, traps = 0;
  if (name in scalars) {
    const flags = {plain: 2, deep: 4, last: 2}[name];
    for (const a of [0n, 1n, 2n, 8n, -1n, 1n << 32n, -(1n << 63n)]) for (let bits = 0; bits < 1 << flags; bits++) {
      const choice = Array.from({length: flags}, (_, i) => bits >> i & 1);
      assert.equal(call(a, ...choice), scalars[name](choice, a));
      calls++;
    }
  } else {
    const table = 111, header = 211, rows = 307, stride = 17, size = 2;
    const bytes = Buffer.from(memory.buffer, 0, 512);
    for (const kind of [0n, 3n, 4n, 5n, 3n + (1n << 32n)]) for (const next of [-1n, 0n, 7n, -(1n << 63n)])
      for (const wide of [0, 1]) for (const used of [0n, 7n]) for (const i of [-1n, 0n, 1n, 2n, 1n << 32n]) {
        bytes.fill(0x67);
        bytes.writeUInt32LE(header, table);
        bytes.writeBigInt64LE(used, table + 4);
        bytes.fill(0, header, header + 24);
        bytes.writeUInt32LE(rows, header);
        bytes.writeUInt32LE(size, header + 4);
        for (let row = 0; row < size; row++) {
          const here = BigInt(row) === i, at = rows + row * stride;
          bytes.writeBigInt64LE(here ? kind : 77n, at);
          bytes.writeBigInt64LE(here ? next : 88n, at + 8);
          bytes[at + 16] = here ? wide : 1 - wide;
        }
        const before = Buffer.from(bytes);
        if (i >= BigInt(size)) {
          assert.throws(() => call(table, i), /unexpected import call abort/);
          traps++;
        } else {
          const early = kind === 3n && next >= 0n ? next : kind === 3n && wide ? 9n : undefined;
          assert.equal(call(table, i), i < 0n ? 0n : early ?? (kind === 4n && used === 7n ? 5n : kind));
          calls++;
        }
        assert.deepEqual(bytes, before);
      }
  }
  console.log(name, "passed", calls, "calls and", traps, "traps");
}
