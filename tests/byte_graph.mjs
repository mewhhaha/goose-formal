import assert from "node:assert/strict";

// Execute the original private cg_byte_record on every type. Compare
// complete memory after each pass and check the returned bit at each ID.
export function checkByteGraph(call, p, mem, start, baseline, unchanged, {freeze, decisions}) {
  const pos = i => start + i * 180 + 152;
  const tag = i => (i + 1) * 65536;
  const put = (dst, i, value) => dst.writeBigInt64LE(BigInt(value), pos(i));
  const indices = decisions.map((_, i) => i);
  const active = indices.filter(i => decisions[i] !== null);
  const expected = Buffer.from(baseline);
  const words = () => indices.map(i => String(mem.readBigInt64LE(pos(i))));
  const run = order => {
    for (const i of order) assert.equal(call(p, BigInt(i)), Number(decisions[i]), "byte decision " + i);
    unchanged(expected);
  };

  // Give every slot a present but unrelated key and the wrong value.
  // Frozen queries recompute it but cannot replace the old slot.
  for (const i of indices) put(mem, i, tag(i+1) + (decisions[i] ? 1 : 3));
  mem[freeze] = 1;
  mem.copy(expected);
  run(indices);
  const frozen = words();
  mem[freeze] = expected[freeze] = 0;
  for (const i of active) put(expected, i, tag(i) + (decisions[i] ? 3 : 1));
  run(indices);
  const cold = words();
  run([...indices].reverse());

  // A matching key with a missing byte-record slot retains the other
  // predicates, even when replacing a stray result bit in the low pair.
  for (const i of active) {
    put(mem, i, tag(i) + 0xfffe);
    put(expected, i, tag(i) + 0xfffc + (decisions[i] ? 3 : 1));
  }
  run(indices);
  mem[freeze] = expected[freeze] = 1;
  run(indices);
  const warm = words();

  const wrong = active[0];
  const flipped = 1 - decisions[wrong];
  put(mem, wrong, tag(wrong) + 1 + 2 * flipped);
  mem.copy(expected);
  assert.equal(call(p, BigInt(wrong)), flipped);
  unchanged(expected);
  const stale = words();
  baseline.copy(mem);
  return {frozen, cold, warm, stale};
}
