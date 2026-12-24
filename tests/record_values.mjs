import assert from "node:assert/strict";

// Records passed by value arrive as the address of a whole record. These
// layouts are written out here, independently of the captured ones.
const names = ["weight", "tail", "first", "level", "heavy", "same",
               "life_place_holds", "life_is_global_bound", "check_constant_fits"];
// These write the last field of the record into another place. The record comes first or second.
const writers = {put: true, late: false, behind: false};
const words = [0n, 1n, 2n, -1n, 127n, 128n, -128n, -129n, 255n, 256n, 32767n, 32768n, -32768n, -32769n, 65535n, 65536n,
               (1n << 31n) - 1n, 1n << 31n, -(1n << 31n), -(1n << 31n) - 1n, (1n << 32n) - 1n, 1n << 32n,
               (1n << 63n) - 1n, -(1n << 63n)];

export function byValue(name, signature) {
  const record = signature.projected;
  return (names.includes(name) || name in writers) && signature.memory && record &&
    [record, ...(record.others ?? [])].some(r => r.id === r.element);
}

export function recordValues(name, call, memory) {
  const bytes = Buffer.from(memory.buffer);
  const a = 1011, b = 1111, t = 1211, header = 1311, data = 2003;
  let calls = 0;
  // No byte may change. The record can be the caller's own row.
  const check = (args, expected) => {
    const before = Buffer.from(bytes);
    assert.equal(call(...args), expected);
    assert(bytes.equals(before));
    calls++;
  };
  const table = (at, start, count) => {
    bytes.writeUInt32LE(start, at);
    bytes.writeUInt32LE(count, at + 4);
    bytes.writeUInt32LE(0, at + 20);
  };
  bytes.fill(0x67, a, 9000);

  if (name in writers) {
    // Item keeps its weight nine bytes in, and the written number comes first.
    for (const x of words) {
      const [value, place] = writers[name] ? [a, b] : [b, a];
      bytes.writeBigInt64LE(x, value + 9);
      bytes.writeBigInt64LE(~x, place);
      const after = Buffer.from(bytes);
      after.writeBigInt64LE(x, place);
      assert.equal(call(a, b), 1);
      assert(bytes.equals(after), `${name}(${x}) left other memory`);
      calls++;
    }
  } else if (["weight", "tail", "first", "level", "heavy", "same"].includes(name)) {
    const item = (at, on, row, weight) => {
      bytes[at] = on;
      bytes.writeBigInt64LE(row, at + 1);
      bytes.writeBigInt64LE(weight, at + 9);
    };
    const depths = [0, 1, -1, 2, 257, -32768, 32767];
    bytes.writeUInt32LE(header, t);
    table(header, data, depths.length);
    depths.forEach((d, i) => {
      bytes.writeInt16LE(d, data + 10 * i);
      bytes.writeBigInt64LE(words[i] * 3n, data + 10 * i + 2);
    });
    for (const on of [0, 1]) for (const x of words) for (const y of [0n, 5n, -1n]) {
      bytes.writeBigInt64LE(y, t + 4);
      if (name === "weight") { item(a, on, 3n, x); check([a, y], on ? x : y); }
      if (name === "tail") { item(a, on, 3n, x); check([y, a], on ? x : y); }
      if (name === "first") { item(a, on, 3n, x); check([a, t], on ? x : y); }
      if (name === "same") {
        for (const [r, w] of [[y, x], [y, x + 1n], [y + 1n, x]]) {
          item(a, on, y, x); item(b, 1 - on, BigInt.asIntN(64, r), BigInt.asIntN(64, w));
          check([a, b], Number(r === y && w === x));
          // Both values can be the same record.
          check([a, a], 1);
        }
      }
      if (name === "level" || name === "heavy") {
        // Without the flag any row number is allowed.
        const rows = on ? depths.map((_, i) => BigInt(i)) : words;
        for (const row of rows) {
          item(a, on, row, x);
          if (name === "level") check([t, a], Number(on && depths[row] === 1));
          else check([t, a], on ? words[row] * 3n : x);
        }
      }
    }
  } else if (name === "check_constant_fits") {
    const range = {2: [8n, true], 3: [16n, true], 4: [32n, true], 5: [64n, true],
                   6: [8n, false], 7: [16n, false], 8: [32n, false], 9: [64n, false]};
    for (const own of [0n, 5n, 6n, 9n, -1n]) for (const value of words) {
      bytes.writeBigInt64LE(value, a + 1);
      bytes.writeBigInt64LE(own, a + 9);
      const number = own === 9n ? BigInt.asUintN(64, value) : value;
      for (const type of [...Array(14).keys(), -1]) {
        const [bits, signed] = range[type] ?? [64n, true];
        const low = signed ? -(1n << (bits - 1n)) : 0n, high = signed ? (1n << (bits - 1n)) - 1n : (1n << bits) - 1n;
        check([a, BigInt(type)], Number(number >= low && number <= high));
      }
    }
  } else {
    const l = 10011, p = 20011, types = 21011;
    bytes.fill(0x67, a, 30000);
    const roots = data, stride = 63, x = a;
    const root = (i, fields) => Object.entries(fields).forEach(([at, v]) =>
      Number(at) === 60 ? bytes.writeInt16LE(v, roots + stride * i + 60) : bytes.writeInt32LE(v, roots + stride * i + Number(at)));
    if (name === "life_is_global_bound") {
      const shapes = [];
      for (const frame of [0, 1, -1]) for (const depth of [0, 1, -1, 256]) for (const owner of [-1, 0, 7]) shapes.push([frame, depth, owner]);
      table(l + 64, roots, shapes.length);
      shapes.forEach(([frame, depth, owner], i) => root(i, {4: frame, 52: owner, 60: depth}));
      for (const [i, [frame, depth, owner]] of shapes.entries()) for (const exact of [0, 1]) for (const global of [BigInt(i), -5n]) {
        bytes.writeInt32LE(i, x);
        bytes[x + 24] = exact;
        bytes.writeBigInt64LE(global, l + 2808);
        check([l, x], Number(global === BigInt(i) || !exact && i !== 0 && frame === 0 && depth === 0 && owner < 0));
      }
      // A root outside the table is never read when it is the global one.
      bytes.writeInt32LE(-3, x);
      bytes[x + 24] = 0;
      bytes.writeBigInt64LE(-3n, l + 2808);
      check([l, x], 1);
    } else {
      const kinds = [6n, 7n, 5n, 8n], classes = 5003, frames = 7003;
      bytes.writeUInt32LE(types, p + 20);
      table(types, 22003, kinds.length);
      kinds.forEach((k, i) => bytes.writeBigInt64LE(k, 22003 + 180 * i));
      const parents = [[-1, 3], [-1, 9], [2, 3]];
      table(l + 88, classes, parents.length);
      parents.forEach(([parent, index], i) => [[0, index], [4, parent], [8, 40 + i], [52, 50 + i]].forEach(
        ([at, v]) => bytes.writeInt32LE(v, classes + 80 * i + at)));
      table(l + 256, frames, 1);
      bytes.writeBigInt64LE(5n, frames + 358);
      const shapes = [[-1, 0, 0], [-1, 1, 0], [-1, 2, 0], [-1, 3, 0], [-1, -4, 0], [0, 2, 0], [0, 2, 1], [0, 2, 2]];
      table(l + 64, roots, shapes.length + 1);
      root(0, {12: 77, 52: -1, 56: 0});
      shapes.forEach(([owner, type, cls], i) => root(i + 1, {12: type, 52: owner, 56: cls}));
      for (let i = 0; i <= shapes.length; i++) for (const target of [-1, 0, 12]) for (const exact of [0, 1]) for (const view of [0, 1]) {
        bytes.writeInt32LE(i, x);
        bytes.writeInt32LE(target, x + 8);
        bytes[x + 24] = exact;
        bytes[x + 26] = view;
        const [owner, type, cls] = shapes[i - 1] ?? [];
        const [parent, index] = parents[cls] ?? [];
        const answer = view || i === 0 ? -1 : target >= 0 ? target : !exact ? -1
          : owner < 0 ? (type >= 0 && [6n, 7n].includes(kinds[type]) ? -1 : type)
          : parent >= 0 ? 40 + cls : index < 5 ? 50 + cls : -1;
        check([p, l, x], BigInt(answer));
      }
    }
  }
  assert(calls);
  console.log(name, "passed", calls, "calls with a record passed by value");
}
