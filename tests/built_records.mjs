import assert from "node:assert/strict";

// A returned record arrives as the last argument, the address to fill.
// These layouts are written out here, independently of the captured ones.
const names = ["make", "either", "merge", "settle"];
const i32 = [0, 1, -1, 2, 77, -78, 2147483647, -2147483648];

export function buildsRecord(name, signature) {
  return names.includes(name) && Boolean(signature.built);
}

export function builtRecords(name, call, memory, stack) {
  const bytes = Buffer.from(memory.buffer);
  const a = 9011, b = 9111, dest = 9211;
  const used = new Set();
  let calls = 0;
  const put = (at, v) => {
    bytes.writeInt32LE(v.from, at);
    bytes.writeInt32LE(v.size, at + 4);
    bytes.writeBigInt64LE(v.tag, at + 8);
    bytes[at + 16] = v.open;
    bytes[at + 17] = v.last;
  };
  const got = at => ({from: bytes.readInt32LE(at), size: bytes.readInt32LE(at + 4), tag: bytes.readBigInt64LE(at + 8),
                      open: bytes[at + 16], last: bytes[at + 17]});
  // Only the 18 bytes of the result and the function's own frame may change.
  const check = (args, expected, at = dest) => {
    bytes.fill(0x67, 9000, 9400);
    args.records?.forEach(([where, v]) => put(where, v));
    const before = Buffer.from(bytes), top = stack?.value;
    assert.equal(call(...args.values, at), at);
    assert.deepEqual(got(at), expected);
    assert.equal(stack?.value, top);
    before.copy(bytes, at, at, at + 18);
    assert(bytes.subarray(8192).equals(before.subarray(8192)));
    for (let i = 0; i < 8192; i++) if (bytes[i] !== before[i]) used.add(i);
    calls++;
  };
  const values = [];
  for (const [i, from] of i32.entries()) for (const open of [0, 1]) for (const last of [0, 1])
    values.push({from, size: i32[(i * 3 + open) % 8], tag: BigInt(from) * 5n + BigInt(last), open, last});
  if (name === "make") for (const x of i32) for (const open of [0, 1]) for (const tag of [0n, -1n, 1n << 62n])
    check({values: [x, open, tag]}, {from: x, size: 0, tag, open, last: 0});
  if (name === "either") for (const x of i32) for (const y of i32) for (const tag of [0n, 3n, -8n])
    check({values: [x, y, tag]}, {from: 7, size: Math.max(x, y), tag, open: 0, last: Number(x === y)});
  if (name === "merge") for (const x of values) for (const y of values) {
    const out = {from: x.from === y.from ? x.from : -1, size: Math.max(x.size, y.size), tag: x.tag === y.tag ? x.tag : 0n,
                 open: x.open & y.open, last: x.last | y.last};
    check({records: [[a, x], [b, y]], values: [a, b]}, out);
  }
  if (name === "settle") for (const x of values) for (const limit of i32) {
    const out = {...x};
    if (out.size > limit) { out.size = limit; out.last = 0; }
    if (out.last) out.from = limit; else out.open = 1;
    check({records: [[a, x]], values: [a, limit]}, out);
  }
  assert(calls);
  // The frame holds one copy of the record, always at the same place.
  const frame = [...used];
  assert.equal(frame.length > 0, ["merge", "settle"].includes(name));
  assert(frame.length === 0 || Math.max(...frame) - Math.min(...frame) < 18);
  console.log(name, "passed", calls, "calls that return a record");
}
