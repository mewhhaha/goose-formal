import assert from "node:assert/strict";

// Exercise the emitted parser and its direct comparison, including the
// last byte of a long spelling and short-circuit paths over bad views.
export function namespaceAliases(call, programTables, globals, wasm) {
  const size = 8193;
  const text = Buffer.alloc(3 * size);
  for (let i = 0; i < size; i++) text[i] = Math.imul(i, 93) ^ (i >>> 4);
  text.copy(text, size, 0, size);
  text.copy(text, 2 * size, 0, size);
  text[text.length - 1] ^= 0x80;
  const tokens = [
    [0, size], [size, 2 * size], [2 * size, 3 * size], [1, 2],
    [0, 0], [text.length, text.length], [1, 5, 23, 1], [4, 8, 23, 1],
    [1, 5, 24, 1], [1, 5, -1, 1], [1, 5, 24, 255],
    [-1, 0, 23, 1], [1, 0], [0, text.length + 1], [-(2 ** 31), 0],
  ].map(([start, end, key = 0, kind = 0]) => ({start, end, key, kind}));
  const ids = [-1n, -(1n << 63n), ...tokens.map((_, i) => BigInt(i)), 15n, 1n << 32n, (1n << 63n) - 1n];
  const alias = (token, scope, next = -1) => ({kind: 2, flags: 32n, token, scope, next});
  const nodes = [
    {first: 1}, alias(2, 45, 2), alias(0, -2147483648, 3), alias(1, 42, -2147483648),
    {first: 5}, {...alias(12, 10, 6), kind: 1}, {...alias(13, 11, 7), flags: 64n},
    {...alias(6, 12, 8), flags: -1n}, alias(4, 2147483647),
    {first: 10}, alias(11, -3, 500), {first: 12}, alias(12, 0),
    {first: -1}, {first: 900}, {first: 16}, alias(-1, 101, 17), alias(500, 102),
    {first: 19}, alias(0, 59, 20), alias(2, 61),
  ];
  const {p, c, bytes, rows} = programTables(nodes, [], []);
  rows(12, 1213, 32, tokens, [["start", 8, 32], ["end", 12, 32], ["key", 16, 32], ["kind", 30, 8]]);
  rows(0, 1173, 1, Array.from(text, value => ({value})), [["value", 0, 8]]);
  const frame = globals.s.value;
  const start = bytes.readUInt32LE(1053);
  assert(wasm.empty_channels && wasm.scratch_bytes === 64);
  assert(frame >= c + 86 && frame + 64 <= bytes.readUInt32LE(1173));
  const before = Buffer.from(bytes);
  const keyed = t => t?.kind === 1 && t.key > 0;
  const valid = t => !t || (t.start >= 0 && t.start <= t.end && t.end <= text.length);
  const spelling = t => t ? text.subarray(t.start, t.end) : Buffer.alloc(0);
  function reference(root, enabled, query) {
    if (!enabled || root < 0n) return [-1n];
    if (!nodes[root]) return [];
    let last;
    for (let i = nodes[root].first; i >= 0; i = nodes[i].next) {
      const row = nodes[i];
      if (!row) return [undefined, last];
      last = i;
      if (row.kind !== 2 || !(row.flags & 32n)) continue;
      if (BigInt(row.token) === query) return [BigInt(row.scope), i];
      const a = tokens[row.token], b = tokens[query];
      if (keyed(a) && keyed(b)) {
        if (a.key === b.key) return [BigInt(row.scope), i];
      } else {
        if (!valid(a) || !valid(b)) return [undefined, last];
        if (spelling(a).equals(spelling(b))) return [BigInt(row.scope), i];
      }
    }
    return [-1n, last];
  }
  let hit = 0, miss = 0, faults = 0;
  for (const root of [-1n, -(1n << 63n), 0n, 4n, 9n, 11n, 13n, 14n, 15n, 18n, 21n, 1n << 32n]) {
    for (const enabled of [0, 1]) {
      bytes.writeBigInt64LE(root, c + 54);
      bytes[c + 62] = enabled;
      for (const id of ids) {
        const [expected, copied] = reference(root, enabled, id);
        bytes.fill(0xbb, frame, frame + 64);
        if (expected === undefined) {
          assert.throws(() => call(p, c, id), /unreachable|unexpected import call abort/);
          globals.s.value = frame;
          faults++;
        } else {
          assert.equal(call(p, c, id), expected);
          assert.equal(globals.s.value, frame);
          if (expected === -1n) miss++;
          else hit++;
        }
        assert.equal(globals.a.value, 0);
        assert.equal(bytes.readBigInt64LE(c + 54), root);
        assert.equal(bytes[c + 62], enabled);
        const at = start + copied * 64;
        const wanted = copied === undefined ? Buffer.alloc(64, 0xbb) : before.subarray(at, at + 64);
        assert.deepEqual(bytes.subarray(frame, frame + 64), wanted);
      }
    }
  }
  before.copy(bytes, c + 54, c + 54, c + 63);
  assert(bytes.subarray(0, frame).equals(before.subarray(0, frame)));
  assert(bytes.subarray(frame + 64).equals(before.subarray(frame + 64)));
  console.log("parse_find_ns_alias", hit, "matches,", miss, "misses,", faults, "read faults");
}
