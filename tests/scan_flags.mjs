import assert from "node:assert/strict";
import { checkStores } from "../tools/receiver.mjs";

// A worker records a patch in the scan state. Any other caller sets bits
// in one row of the program's table. Compare all of memory after a call,
// so a write to the wrong record or a lost write cannot pass.
export function scanFlags(name, call, memory, signature, wasm) {
  const symbols = name === "cg_scan_symbol_flag";
  const {stride, flags, owner, field} = symbols
    ? {stride: 112, flags: 40, owner: 56, field: 48} : {stride: 64, flags: 8, field: 16};
  const p = 111, ps = 611, header = 811, rows = 907, patches = 1403;
  const bytes = Buffer.from(memory.buffer, 0, 1536);
  assert.deepEqual(signature.stores, [0, 1]);
  const addresses = [{[symbols ? "symbols" : "nodes"]: rows}, {patches}];
  const verify = (pointers = [p, ps]) => checkStores({signature, wasm}, memory, pointers, {addresses});
  const tags = symbols ? [0n, 4n, 5n, 6n, (1n << 32n) + 4n] : [0n, 1n, 4n, 1n << 32n];
  const ids = [0n, 1n, 2n, 3n, 4n, -1n, -(1n << 63n), 1n << 32n];
  const masks = [0n, 1n, 1n << 40n, -(1n << 63n), -1n];
  const counts = {patched: 0, full: 0, marked: 0, traps: 0, raised: 0};
  for (const size of [0, 1, 4]) for (const [len, at, cap] of [[2, 1n, 2n], [2, 1n, 1n], [1, 1n, 2n]]) {
    for (const worker of [0, 1]) for (const old of [0, 1]) for (const cur of symbols ? [0n, 7n] : [7n]) {
      for (const id of ids) for (const tag of tags) for (const mask of worker ? [5n] : masks) {
        bytes.fill(0x67);
        bytes.writeUInt32LE(header, p + field);
        bytes.fill(0, header, header + 24);
        bytes.writeUInt32LE(rows, header);
        bytes.writeUInt32LE(size, header + 4);
        // Rows alternate between the current function and another one.
        if (symbols) for (let i = 0; i < size; i++) bytes.writeBigInt64LE(BigInt(i % 2) * 7n, rows + i * stride + owner);
        bytes.writeUInt32LE(patches, ps + 76);
        bytes.writeUInt32LE(len, ps + 80);
        bytes.writeBigInt64LE(cap, ps + 84);
        bytes.writeBigInt64LE(at, ps + 92);
        for (const flag of [108, 114, 115, 116]) bytes[ps + flag] = old;
        bytes[ps + 110] = worker;
        bytes.writeBigInt64LE(cur, ps + 129);
        const tables = verify();
        assert.deepEqual(tables.map(t => [t.rows, t.writable]), [[size, true], [len, true]]);

        const expected = Buffer.from(bytes);
        const inside = id >= 0n && id < size;
        if (symbols) {
          const foreign = inside && BigInt(id % 2n) * 7n !== cur;
          if (foreign && tag === 4n) { expected[ps + 115] = 1; counts.raised++; }
          if (foreign && tag === 5n) { expected[ps + 116] = 1; counts.raised++; }
        } else if (tag === 0n) { expected[ps + 114] = 1; counts.raised++; }
        const run = () => call(p, ps, id, tag, mask);
        if (worker ? at !== cap && at >= len : !inside) {
          // A trap keeps the flags raised before it and changes nothing else.
          assert.throws(run, /unreachable|unexpected import call/);
          counts.traps++;
        } else {
          if (!worker) {
            const cell = rows + Number(id) * stride + flags;
            expected.writeBigInt64LE(BigInt.asIntN(64, expected.readBigInt64LE(cell) | mask), cell);
            counts.marked++;
          } else if (at === cap) {
            expected[ps + 108] = 1;
            counts.full++;
          } else {
            expected.writeBigInt64LE(BigInt.asIntN(64, (id << 4n) | tag), patches + Number(at) * 8);
            expected.writeBigInt64LE(at + 1n, ps + 92);
            counts.patched++;
          }
          run();
        }
        assert.deepEqual(bytes, expected);
      }
    }
  }
  bytes.writeUInt32LE(1, header + 4);
  assert.throws(() => verify([p, p + 8]), /overlaps/);
  assert.throws(() => verify([ps, p]), RangeError);
  bytes.writeUInt32LE(rows, ps + 76);
  assert.throws(() => checkStores({signature, wasm}, memory, [p, ps]), /patches payload overlaps/);
  bytes.writeUInt32LE(patches, ps + 76);
  bytes.writeUInt32LE(ps + 92, p + field);
  assert.throws(verify, /header overlaps/);
  bytes.writeUInt32LE(header, p + field);
  // A byte slice argument may alias another slice, but no record or table.
  const text = {...signature, parameters: [...signature.parameters, 12, 12]};
  const slices = list => checkStores({signature: text, wasm}, memory, [p, ps], {addresses, slices: list});
  const free = {data: 1500, length: 8};
  slices([free, free]);
  assert.throws(() => slices([free]), /one range for each byte slice/);
  assert.throws(() => slices([free, {data: ps + 92, length: 1}]), /slice 1 overlaps record 1/);
  assert.throws(() => slices([{data: patches, length: 4}, free]), /slice 0 overlaps patches payload/);
  assert.throws(() => checkStores({signature: {...text, parameters: [...signature.parameters, 13]}, wasm}, memory, [p, ps]),
    /unsupported argument type/);
  for (const count of Object.values(counts)) assert(count > 0);
  console.log(name, "passed", JSON.stringify(counts), "and eight bad frames");
}

// The example reads a flag at the start of an unaligned row and writes its
// value. It may change one scalar of either record as well.
// A byte array is written next to a record. Copy also reads one of the same type.
export function storeByte(name, call, memory, signature, wasm) {
  const log = 111, memo = 211, source = 251, headers = [311, 351], rows = [407, 431], sizes = [5, 3];
  const bytes = Buffer.from(memory.buffer, 0, 512);
  const pointers = name === "copy" ? [log, memo, source] : [log, memo];
  const addresses = [undefined, {bytes: rows[0]}, {bytes: rows[1]}].slice(0, pointers.length);
  let calls = 0, traps = 0;
  for (const seed of [0, 0x67, 0xff]) for (const id of [0n, 1n, 2n, 3n, 4n, 5n, -1n, 1n << 32n]) {
    bytes.fill(seed);
    for (const [i, record] of [memo, source].entries()) {
      bytes.writeUInt32LE(headers[i], record);
      bytes.fill(0, headers[i], headers[i] + 24);
      bytes.writeUInt32LE(rows[i], headers[i]);
      bytes.writeUInt32LE(sizes[i], headers[i] + 4);
    }
    for (let i = 0; i < sizes[1]; i++) bytes[rows[1] + i] = 91 * i + 200;
    checkStores({signature, wasm}, memory, pointers, {addresses});
    const expected = Buffer.from(bytes);
    const size = name === "copy" ? Math.min(...sizes) : sizes[0];
    if (id < 0n || id >= size) {
      assert.throws(() => call(...pointers, id), /unexpected import call abort/);
      traps++;
    } else {
      expected[rows[0] + Number(id)] = name === "clear" ? 0 : name === "fill" ? 255 : bytes[rows[1] + Number(id)];
      expected.writeBigInt64LE(id, log);
      call(...pointers, id);
      assert.deepEqual(bytes, expected);
      calls++;
    }
  }
  console.log(name, "passed", calls, "calls and", traps, "traps");
}

export function chooseRecord(name, call, memory, signature, wasm) {
  const log = 111, items = 211, header = 311, rows = 407, size = 3, stride = 9;
  const bytes = Buffer.from(memory.buffer, 0, 512);
  const verify = slices => checkStores({signature, wasm}, memory, [log, items], {addresses: [undefined, {items: rows}], slices});
  let calls = 0, traps = 0;
  for (const on of [0, 1]) for (const full of [0, 1]) for (const id of [0n, 1n, 2n, 3n, -1n, 1n << 32n]) {
    bytes.fill(0x67);
    bytes[log + 8] = full;
    bytes.writeUInt32LE(header, items);
    bytes.fill(0, header, header + 24);
    bytes.writeUInt32LE(rows, header);
    bytes.writeUInt32LE(size, header + 4);
    for (let i = 0; i < size; i++) bytes[rows + i * stride] = i === Number(id) ? on : 1 - on;
    verify();
    const expected = Buffer.from(bytes);
    if (id < 0n || id >= size) {
      assert.throws(() => call(log, items, id), /unexpected import call abort/);
      traps++;
    } else {
      if (on) expected.writeBigInt64LE(1n, log);
      else if (full) expected.writeBigInt64LE(1n, items + 4);
      expected.writeBigInt64LE(2n, rows + Number(id) * stride + 1);
      call(log, items, id);
      assert.deepEqual(bytes, expected);
      calls++;
    }
  }
  assert.throws(() => verify([{data: 500, length: 1}]), /one range for each byte slice/);
  assert.throws(() => checkStores({signature, wasm}, memory, [log, log + 8]), /overlaps/);
  console.log(name, "passed", calls, "calls and", traps, "traps");
}
