// Run a compiled writer that a cached image query on another record selects.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(0);
const [name, index, start, asked] = [process.argv[2], ...process.argv.slice(3, 6).map(Number)];
const changes = JSON.parse(process.argv[6]);
const max = (1n << 63n) - 1n;

function writer(bytes) {
  // The query is also exported, so its answer and its cache are known.
  const mod = new WebAssembly.Module(
    expose(expose(expose(expose(expose(bytes, index), asked, 0, "q"), 0, 3, "s"), 10, 3, "l"), 11, 3, "a"));
  const imports = {};
  for (const {module, name} of WebAssembly.Module.imports(mod)) {
    (imports[module] ??= {})[name] = () => { throw Error("unexpected import " + name); };
  }
  const { x: write, q: query, memory, s, l, a } = new WebAssembly.Instance(mod, imports).exports;
  const page = memory.grow(1) * 65536;
  const sp = page + 512, record = page + 1027, header = page + 1301, table = page + 1329, rows = page + 1400;
  const data = page + 2049, pool = page + 5120, program = page + 6001, nodes = page + 6501, types = page + 6551, first = page + 7003;
  const mem = Buffer.from(memory.buffer);
  s.value = sp;
  // The called writers take their frames from the same stack.
  l.value = sp + 256;
  assert.equal(a.value, 0);

  function list(at, first, count) {
    mem.fill(0, at, at + 24);
    mem.writeUInt32LE(first, at);
    mem.writeUInt32LE(count, at + 4);
  }

  return ({serial, value, channels, id, rowsOf}, prefix) => {
    const dst = data + prefix;
    mem.fill(0xa5, page);
    mem.writeUInt32LE(nodes, program + 16);
    mem.writeUInt32LE(types, program + 20);
    list(nodes, 0, 0);
    list(types, first, rowsOf.length);
    mem.fill(0, first, first + 180 * rowsOf.length);
    rowsOf.forEach((row, i) => {
      for (const [at, x] of Object.entries(row.wide)) mem.writeBigInt64LE(x, first + 180 * i + Number(at));
      mem.writeInt32LE(row.memo ?? -1, first + 180 * i + 160);
      mem.writeInt32LE(row.bits ?? 0, first + 180 * i + 164);
    });
    mem.writeUInt32LE(header, record);
    mem.writeBigInt64LE(serial, record + 25);
    mem.writeUInt32LE(table, record + 106);
    list(header, data, prefix);
    mem.writeUInt32LE(pool, header + 8);
    mem.writeUInt32LE(dst, pool);
    mem.writeUInt32LE(data, pool + 8);
    list(table, rows, channels.length);
    channels.forEach(([key, address], i) => {
      mem.writeBigInt64LE(key, rows + 24 * i);
      mem.writeBigInt64LE(address, rows + 24 * i + 8);
      mem.writeBigInt64LE(77n, rows + 24 * i + 16);
    });
    for (let i = 0; i < prefix; ++i) mem[data + i] = 17 + 53 * i;
    const before = Buffer.from(mem);
    let image;
    try {
      image = query(program, id);
    } catch {
      // A row outside the condition stops the query, so it stops the writer.
      s.value = sp;
      mem.set(before);
      assert.throws(() => write(program, record, value, id));
      s.value = sp;
      return ["stopped", false];
    }
    const expected = Buffer.from(mem);
    mem.set(before);
    const found = value < 0n ? undefined : channels.find(([key]) => key === value)?.[1];
    const stops = !image && found !== undefined && found >= 0n;
    const n = serial, x = value;
    const output = Buffer.from(image ? `GRef g_v${n}=0;\ng_v${n}=g_ref(g_v${x}.base);\n`
                               : stops ? "" : `GRef g_v${n}=g_ref(&g_v${x});\n`, "ascii");
    expected.set(output, dst);
    expected.writeUInt32LE(dst + output.length, pool);
    expected.writeUInt32LE(prefix + output.length, header + 4);
    if (!stops) expected.writeBigInt64LE(serial + 1n, record + 25);
    assert.equal(write(program, record, value, id), stops ? found : serial);
    assert.equal(memory.buffer, mem.buffer);
    assert.equal(s.value, sp);
    // The contents of released frames are outside this output check.
    assert(mem.subarray(0, page).equals(expected.subarray(0, page)));
    assert(mem.subarray(sp + 256).equals(expected.subarray(sp + 256)));
    return [image, !mem.subarray(program).equals(before.subarray(program))];
  };
}

// Plain values, the three kinds of array, one array of each kind of
// element, and cached answers of both kinds.
const kinds = [
  {wide: {0: 3n, 8: -1n, 40: -1n}}, {wide: {0: 2n, 8: -1n, 40: -1n}},
  ...[1n, 2n, 3n].map(mode => ({wide: {0: 5n, 8: 0n, 16: 4n, 40: -1n, 72: mode, 88: 4n}})),
  ...[1n, 2n].map(mode => ({wide: {0: 5n, 8: 2n, 16: 1n, 40: -1n, 72: mode, 88: 1n}})),
  {wide: {0: 7n, 8: 0n, 40: -1n}}, {wide: {0: 9n, 8: -1n, 40: -1n}},
  ...[0x55555555, 0x7fffffff, 0x2aaaaaaa].map((bits, i) => ({wide: {0: 5n, 8: 0n, 40: -1n, 72: 1n, 88: 2n}, memo: 9 + i, bits})),
];
const ids = [-1n, ...kinds.keys().map(BigInt), BigInt(kinds.length)];
const cases = [];
for (const serial of [-max - 1n, 0n, 100n, max - 1n]) {
  for (const channels of [[], [[5n, 8n], [4n, 0n], [4n, 7n]], [[4n, -1n], [max, 9n]]]) {
    for (const value of [4n, -1n, max]) for (const id of ids) cases.push({serial, value, channels, id, rowsOf: kinds});
  }
}
const run = writer(raw);
const seen = new Set(), cached = new Set();
for (const item of cases) for (const prefix of [0, 17]) {
  const [image, changed] = run(item, prefix);
  seen.add(image);
  cached.add(image + ":" + changed);
}
for (const image of [0, 1]) assert(seen.has(image), `no reply ${image}`);
assert(cached.has("0:true") || cached.has("1:true"), "no query filled the cache");
console.log(name, "ran", 2 * cases.length, "queries, each before one of two writers");

// Each listed change runs and gives another result for some input.
for (const [label, offset, bytes] of changes) {
  const alternate = Buffer.from(raw);
  alternate.set(Buffer.from(bytes, "hex"), start + offset);
  const other = writer(alternate);
  assert(cases.some((item) => { try { other(item, 17); return false; } catch { return true; } }), label);
}
console.log("Observed", changes.length, "changed bodies");
