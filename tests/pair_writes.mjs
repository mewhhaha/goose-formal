import assert from "node:assert/strict";
import { checkReceiver } from "../tools/receiver.mjs";

// Two arrays belong to one record. Check the entire memory after each
// call, so a store through the wrong header cannot go unnoticed.
export function pairWrites(name, call, memory, signature) {
  const body = Buffer.from(memory.buffer);
  const {projected, keyed} = signature;
  assert.deepEqual(keyed, [0, 1]);
  const at = Object.fromEntries(projected.observed.map(f => [f.name, f]));
  const owner = 256, words = 4096, groups = 8192, keys = 12288, count = 130;
  const mask = 0xffffffffffffffffn;
  const samples = [0n, 1n, 3n, 1n << 63n, mask, 0x829e5174f0a3bc6dn];
  // release also borrows a key. Only the middle one is global.
  const release = name === "release";
  const flags = [0, 1, 0], cells = release ? [0n, 1n, 2n, 3n, -1n, 1n << 32n] : [0n];
  const header = (field, data, length) => {
    const start = owner + field.offset;
    body.fill(0, start, start + 24);
    body.writeUInt32LE(data, start);
    body.writeUInt32LE(length, start + 4);
  };
  const saved = Buffer.from(body);
  const receipt = {signature, wasm: {}};
  let updates = 0, kept = 0, shared = 0, faults = 0;
  for (const cell of cells) for (const [n, m] of [[count, 3], [count, 1], [2, 1], [1, 0], [0, 1]]) {
    for (const word of [0n, 1n, 63n, 64n, 129n, 130n, -1n, 1n << 32n, -(1n << 63n)]) for (const old of samples) {
      for (const bit of samples) {
        body.set(saved);
        body.fill(0x5a, owner - 8, owner + projected.bytes + 8);
        body.fill(0xa5, words - 8, keys + 64);
        header(at.words, words, n);
        header(at.groups, groups, m);
        if (release) {
          const {stride, columns} = at.keys.table;
          header(at.keys, keys, flags.length);
          flags.forEach((flag, k) => body.writeUInt8(flag, keys + stride * k + columns[0].offset));
        }
        const i = Number(word), j = Number(word >> 6n), group = 1n << (word & 63n);
        for (let k = 0; k < n; ++k) body.writeBigUInt64LE(old ^ BigInt(k === i ? 0 : k), words + 8 * k);
        for (let k = 0; k < m; ++k) body.writeBigUInt64LE(mask ^ BigInt(k), groups + 8 * k);
        const masks = [word, BigInt.asIntN(64, bit), BigInt.asIntN(64, group)];
        const invoke = () => release ? call(owner, cell, ...masks) : call(owner, ...masks);
        const inside = word >= 0n && i < n && cell >= 0n && cell < flags.length;
        const next = name === "mark" ? old | bit : old & ~bit;
        const global = release && flags[Number(cell)] === 1;
        const touched = name === "mark" || next === 0n && !global;
        if (!inside || touched && j >= m) {
          assert.throws(invoke, /unreachable|unexpected import call/);
          ++faults;
          continue;
        }
        const expected = Buffer.from(body);
        if (release) expected.writeBigInt64LE(word, owner + at.last.offset);
        expected.writeBigUInt64LE(next, words + 8 * i);
        if (touched) {
          const prior = expected.readBigUInt64LE(groups + 8 * j);
          expected.writeBigUInt64LE(name === "mark" ? prior | group : prior & ~group & mask, groups + 8 * j);
        } else ++kept;
        if (next === 0n && global) ++shared;
        checkReceiver(receipt, memory, owner, {addresses: {words, groups, keys}});
        assert.equal(invoke(), undefined);
        assert(body.equals(expected));
        ++updates;
      }
    }
  }
  // Overlapping payloads would break the disjointness the proof assumes.
  header(at.words, words, 4);
  header(at.groups, words + 24, 1);
  assert.throws(() => checkReceiver(receipt, memory, owner), /groups payload overlaps words payload/);
  assert(updates && faults && (name === "mark" || kept) && (!release || shared));
  console.log(`${name} passed ${updates} paired updates, ${kept} with the summary kept, and ${faults} bound faults.`);
}

// A cell's flag, its bit and the summary bit change together. Setting a
// flag to its current value must leave all of memory alone, even if the
// word disagrees with the flag.
export function liveCell(name, call, memory, signature) {
  const body = Buffer.from(memory.buffer);
  const {projected, keyed} = signature;
  assert.deepEqual(keyed, [0, 1, 2]);
  const at = Object.fromEntries(projected.observed.map(f => [f.name, f]));
  const owner = 256, words = 4096, groups = 8192, cells = 12288, count = 130;
  const {stride, columns: [column]} = at.cells.table;
  assert(stride === 10 && column.name === "live" && column.offset === 8);
  const receipt = {signature, wasm: {}};
  const samples = [0n, 1n, 5n, 1n << 63n, 0xffffffffffffffffn];
  const saved = Buffer.from(body);
  let updates = 0, same = 0, faults = 0;
  for (const [n, m] of [[count, 3], [count, 2], [2, 1], [1, 0]]) for (const cell of [0n, 1n, 6n, 7n, -1n, 1n << 32n]) {
    for (const word of [0n, 1n, 64n, 129n, 130n, -1n]) for (const old of samples) for (const bit of samples) {
      for (const [before, live] of [[0, 0], [0, 1], [1, 0], [1, 1]]) for (const clock of [0n, -1n, (1n << 63n) - 1n]) {
        body.set(saved);
        body.fill(0x5a, owner - 8, owner + projected.bytes + 8);
        body.fill(0xa5, words - 8, cells + 128);
        for (const [field, data, length] of [[at.words, words, n], [at.groups, groups, m], [at.cells, cells, 7]]) {
          body.fill(0, owner + field.offset, owner + field.offset + 24);
          body.writeUInt32LE(data, owner + field.offset);
          body.writeUInt32LE(length, owner + field.offset + 4);
        }
        body.writeBigInt64LE(clock, owner + at.clock.offset);
        for (let k = 0; k < 7; ++k) body.writeUInt8(k === Number(cell) ? before : 1 - before, cells + stride * k + 8);
        const i = Number(word), j = Number(word >> 6n), group = 1n << (word & 63n);
        for (let k = 0; k < n; ++k) body.writeBigUInt64LE(old ^ BigInt(k === i ? 0 : k), words + 8 * k);
        for (let k = 0; k < m; ++k) body.writeBigUInt64LE(~BigInt(k) & 0xffffffffffffffffn, groups + 8 * k);
        const invoke = () => call(owner, cell, word, BigInt.asIntN(64, bit), BigInt.asIntN(64, group), live);
        const next = live ? old | bit : old & ~bit;
        const touched = live || next === 0n;
        const valid = cell >= 0n && cell < 7n;
        if (!valid || before !== live && (word < 0n || i >= n || touched && j >= m)) {
          assert.throws(invoke, /unreachable|unexpected import call/);
          ++faults;
          continue;
        }
        const expected = Buffer.from(body);
        if (before === live) ++same;
        else {
          expected.writeBigInt64LE(BigInt.asIntN(64, clock + 1n), owner + at.clock.offset);
          expected.writeUInt8(live, cells + stride * Number(cell) + 8);
          expected.writeBigUInt64LE(next, words + 8 * i);
          if (touched) {
            const prior = expected.readBigUInt64LE(groups + 8 * j);
            expected.writeBigUInt64LE(live ? prior | group : prior & BigInt.asUintN(64, ~group), groups + 8 * j);
          }
          ++updates;
        }
        checkReceiver(receipt, memory, owner, {addresses: {words, groups, cells}});
        assert.equal(invoke(), undefined);
        assert(body.equals(expected));
      }
    }
  }
  body.writeUInt8(2, cells + 8);
  assert.throws(() => checkReceiver(receipt, memory, owner), /invalid boolean in cells.live/);
  assert(updates && same && faults);
  console.log(`${name} passed ${updates} updates, ${same} unchanged flags and ${faults} bound faults.`);
}

// The function derives the word, the group and both masks. Recompute them
// here from the cell with exact integers and compare all of memory.
export function cellMasks(name, call, memory, signature) {
  const body = Buffer.from(memory.buffer);
  const {projected, keyed} = signature;
  assert.deepEqual(keyed, [0, 1, 2]);
  const at = Object.fromEntries(projected.observed.map(f => [f.name, f]));
  const owner = 256, words = 4096, groups = 8192, cells = 12288, count = 4200, mask = 0xffffffffffffffffn;
  const {stride} = at.cells.table;
  const receipt = {signature, wasm: {}};
  const saved = Buffer.from(body);
  let updates = 0, same = 0, faults = 0;
  for (const [n, m] of [[66, 2], [66, 1], [2, 1]]) {
    for (const cell of [0, 1, 5, 6, 62, 63, 64, 127, 128, 4095, 4096, 4159, 4199, 4200, -1, 2 ** 32]) {
      const word = Math.floor(cell / 64), group = Math.floor(word / 64);
      const bit = 1n << BigInt(cell - 64 * word), groupBit = 1n << BigInt(word - 64 * group);
      for (const old of [0n, bit, bit | 1n, mask, mask ^ bit]) for (const [before, live] of [[0, 0], [0, 1], [1, 0], [1, 1]]) {
        body.set(saved);
        body.fill(0x5a, owner - 8, owner + projected.bytes + 8);
        body.fill(0xa5, words - 8, words + 8 * 70);
        body.fill(0xa5, groups - 8, groups + 32);
        body.fill(0, cells, cells + stride * count);
        for (const [field, data, length] of [[at.words, words, n], [at.groups, groups, m], [at.cells, cells, count]]) {
          body.fill(0, owner + field.offset, owner + field.offset + 24);
          body.writeUInt32LE(data, owner + field.offset);
          body.writeUInt32LE(length, owner + field.offset + 4);
        }
        body.writeBigInt64LE(41n, owner + at.clock.offset);
        const valid = cell >= 0 && cell < count;
        if (valid) body.writeUInt8(before, cells + stride * cell + 8);
        for (let k = 0; k < n; ++k) body.writeBigUInt64LE(k === word ? old : BigInt(k), words + 8 * k);
        for (let k = 0; k < m; ++k) body.writeBigUInt64LE(live ? BigInt(k) << 7n : mask, groups + 8 * k);
        const next = live ? old | bit : old & (mask ^ bit);
        const touched = live || next === 0n;
        const invoke = () => call(owner, BigInt(cell), live);
        if (!valid || before !== live && (word >= n || touched && group >= m)) {
          assert.throws(invoke, /unreachable|unexpected import call/);
          ++faults;
          continue;
        }
        const expected = Buffer.from(body);
        if (before === live) ++same;
        else {
          expected.writeBigInt64LE(42n, owner + at.clock.offset);
          expected.writeUInt8(live, cells + stride * cell + 8);
          expected.writeBigUInt64LE(next, words + 8 * word);
          if (touched) {
            const prior = expected.readBigUInt64LE(groups + 8 * group);
            expected.writeBigUInt64LE(live ? prior | groupBit : prior & (mask ^ groupBit), groups + 8 * group);
          }
          ++updates;
        }
        checkReceiver(receipt, memory, owner, {addresses: {words, groups, cells}});
        assert.equal(invoke(), undefined);
        assert(body.equals(expected));
      }
    }
  }
  assert(updates && same && faults);

  // From empty tables, every call leaves each summary bit equal to whether
  // its word is nonzero. The last group is partial.
  const n = 66, m = 2, live = new Set();
  body.fill(0, words, words + 8 * n);
  body.fill(0, groups, groups + 8 * m);
  body.fill(0, cells, cells + stride * count);
  for (const [field, data, length] of [[at.words, words, n], [at.groups, groups, m], [at.cells, cells, count]]) {
    body.fill(0, owner + field.offset, owner + field.offset + 24);
    body.writeUInt32LE(data, owner + field.offset);
    body.writeUInt32LE(length, owner + field.offset + 4);
  }
  body.writeBigInt64LE(0n, owner + at.clock.offset);
  let seed = 1, cleared = 0;
  for (let turn = 0; turn < 4000; ++turn) {
    seed = Math.imul(seed, 48271) >>> 0;
    // Few distinct words, so that many of them lose their last bit.
    const word = [0, 1, 63, 64, 65][(seed >>> 8) % 5], cell = 64 * word + [0, 7, 63][(seed >>> 16) % 3];
    if (cell >= count) continue;
    const on = seed >>> 31, before = body.readBigUInt64LE(words + 8 * word);
    call(owner, BigInt(cell), on);
    if (on) live.add(cell); else live.delete(cell);
    for (let g = 0; g < m; ++g) {
      let expected = 0n;
      for (let k = 0; k < 64 && 64 * g + k < n; ++k) {
        let bits = 0n;
        for (const c of live) if (Math.floor(c / 64) === 64 * g + k) bits |= 1n << BigInt(c % 64);
        assert.equal(body.readBigUInt64LE(words + 8 * (64 * g + k)), bits);
        if (bits) expected |= 1n << BigInt(k);
      }
      assert.equal(body.readBigUInt64LE(groups + 8 * g), expected);
    }
    if (before && body.readBigUInt64LE(words + 8 * word) === 0n) ++cleared;
  }
  assert(cleared);
  console.log(`${name} passed ${updates} updates, ${same} unchanged flags, ${faults} bound faults and a sequence with an exact summary.`);
}

// Neither array is short, so the growth loops test their guards and leave.
// A push would move an array or change a header.
export function idleGrowth(name, call, memory, signature) {
  const body = Buffer.from(memory.buffer);
  const {projected, keyed} = signature;
  assert.deepEqual(keyed, [0, 1]);
  const at = Object.fromEntries(projected.observed.map(f => [f.name, f]));
  const owner = 256, words = 4096, groups = 8192, mask = 0xffffffffffffffffn;
  const receipt = {signature, wasm: {}};
  const saved = Buffer.from(body);
  let updates = 0;
  for (const n of [1, 2, 63, 64, 65, 128, 129]) for (const spare of [0, 1]) {
    const m = Math.ceil(n / 64) + spare;
    for (const word of new Set([0, 1, 62, 63, 64, n - 1])) for (const old of [0n, 6n, mask]) for (const bit of [0n, 1n, 1n << 63n, mask]) {
      if (word >= n) continue;
      const group = Math.floor(word / 64), groupBit = 1n << BigInt(word % 64);
      body.set(saved);
      body.fill(0x5a, owner - 8, owner + projected.bytes + 8);
      body.fill(0xa5, words - 8, groups + 64);
      for (const [field, data, length] of [[at.words, words, n], [at.groups, groups, m]]) {
        body.fill(0, owner + field.offset, owner + field.offset + 24);
        body.writeUInt32LE(data, owner + field.offset);
        body.writeUInt32LE(length, owner + field.offset + 4);
      }
      for (let k = 0; k < n; ++k) body.writeBigUInt64LE(old ^ BigInt(k), words + 8 * k);
      for (let k = 0; k < m; ++k) body.writeBigUInt64LE(BigInt(k), groups + 8 * k);
      const expected = Buffer.from(body);
      expected.writeBigUInt64LE(old ^ BigInt(word) | bit, words + 8 * word);
      expected.writeBigUInt64LE(BigInt(group) | groupBit, groups + 8 * group);
      checkReceiver(receipt, memory, owner, {addresses: {words, groups}});
      assert.equal(call(owner, BigInt(word), BigInt.asIntN(64, bit), BigInt.asIntN(64, groupBit)), undefined);
      assert(body.equals(expected));
      ++updates;
    }
  }
  assert(updates);
  console.log(`${name} passed ${updates} updates without growth.`);
}

// The slot table is found through an address stored inside the receiver.
// Another table of the same embedded record must not be read.
export function innerRead(name, call, memory, signature) {
  const body = Buffer.from(memory.buffer);
  const {projected, keyed} = signature;
  assert.deepEqual(keyed, [1]);
  const at = Object.fromEntries(projected.observed.map(f => [f.name, f]));
  const owner = 256, headers = 1024, bits = 4096, slots = 8192, mask = 0xffffffffffffffffn;
  const receipt = {signature, wasm: {}};
  const saved = Buffer.from(body);
  const values = [0, 5, 63, 64, 127, 128, -1, -(2 ** 31), 2 ** 31 - 1];
  let updates = 0, kept = 0, faults = 0;
  for (const n of [1, 2]) for (const m of [0, 1, values.length]) {
    for (const symbol of [-1n, 1n << 32n, ...values.map((_, i) => BigInt(i))]) for (const live of [0, 1]) for (const old of [0n, 1n << 5n, mask]) {
      body.set(saved);
      body.fill(0x5a, owner - 8, owner + projected.bytes + 8);
      body.fill(0xa5, bits - 8, slots + 64);
      body.fill(0, headers, headers + 24);
      body.writeUInt32LE(slots, headers);
      body.writeUInt32LE(m, headers + 4);
      body.writeUInt32LE(headers, owner + at["fixed.slots"].offset);
      body.fill(0, owner + at.bits.offset, owner + at.bits.offset + 24);
      body.writeUInt32LE(bits, owner + at.bits.offset);
      body.writeUInt32LE(n, owner + at.bits.offset + 4);
      for (let k = 0; k < n; ++k) body.writeBigUInt64LE(old, bits + 8 * k);
      for (let k = 0; k < m; ++k) body.writeInt32LE(values[k], slots + 4 * k);
      const slot = symbol >= 0n && symbol < BigInt(m) ? values[Number(symbol)] : -1;
      if (slot >= 64 * n) {
        assert.throws(() => call(owner, symbol, live), /unreachable|unexpected import call/);
        ++faults;
        continue;
      }
      const expected = Buffer.from(body);
      expected.writeBigInt64LE(symbol, owner + at.last.offset);
      if (slot >= 0) {
        const bit = 1n << BigInt(slot % 64);
        expected.writeBigUInt64LE(live ? old | bit : old & (mask ^ bit), bits + 8 * Math.floor(slot / 64));
        ++updates;
      } else ++kept;
      checkReceiver(receipt, memory, owner, {addresses: {bits, "fixed.slots": slots}});
      assert.equal(call(owner, symbol, live), undefined);
      assert(body.equals(expected));
    }
  }
  assert(updates && kept && faults);
  console.log(`${name} passed ${updates} updates, ${kept} calls without a slot and ${faults} bound faults.`);
}

// A change counts in the record, and also in the frame of the current
// island. The selected row can be outside the table, which must trap.
export function islandCount(name, call, memory, signature) {
  const body = Buffer.from(memory.buffer);
  const {projected, keyed} = signature;
  assert.deepEqual(keyed, [0, 1]);
  const at = Object.fromEntries(projected.observed.map(f => [f.name, f]));
  const owner = 256, roots = 4096, frames = 8192, stride = 12;
  const receipt = {signature, wasm: {}};
  const saved = Buffer.from(body);
  const values = [0n, 1n, -1n, 1n << 40n];
  let counts = {same: 0, grown: 0, local: 0, killed: 0, faults: 0};
  for (const n of [1, 3]) for (const m of [1, 3]) for (let root = 0; root <= n; ++root) {
    for (const island of [-1n, 0n, 1n, 2n, 3n]) for (const value of values) for (const shift of [0, 1]) {
      body.set(saved);
      body.fill(0x5a, owner - 8, owner + projected.bytes + 8);
      body.fill(0xa5, roots - 8, frames + 64);
      for (const [field, data, length] of [[at.roots, roots, n], [at.frames, frames, m]]) {
        body.fill(0, owner + field.offset, owner + field.offset + 24);
        body.writeUInt32LE(data, owner + field.offset);
        body.writeUInt32LE(length, owner + field.offset + 4);
      }
      for (let k = 0; k < n; ++k) body.writeBigInt64LE(values[(k + shift) % values.length], roots + stride * k);
      for (let k = 0; k < m; ++k) body.writeBigInt64LE(BigInt(10 * k + 7), frames + stride * k + 4);
      body.writeBigInt64LE(20n, owner + at.grown.offset);
      body.writeBigInt64LE(30n, owner + at.killed.offset);
      body.writeBigInt64LE(island, owner + at.island.offset);
      const same = root < n && values[(root + shift) % values.length] === value;
      const local = value !== 0n && island > 0n;
      if (root >= n || !same && local && island >= BigInt(m)) {
        assert.throws(() => call(owner, BigInt(root), value), /unreachable|unexpected import call/);
        ++counts.faults;
        continue;
      }
      const expected = Buffer.from(body);
      if (same) ++counts.same;
      else {
        expected.writeBigInt64LE(value, roots + stride * root);
        if (value === 0n) expected.writeBigInt64LE(31n, owner + at.killed.offset);
        else expected.writeBigInt64LE(21n, owner + at.grown.offset);
        if (local) expected.writeBigInt64LE(10n * island + 8n, frames + stride * Number(island) + 4);
        ++counts[local ? "local" : value ? "grown" : "killed"];
      }
      checkReceiver(receipt, memory, owner, {addresses: {roots, frames}});
      assert.equal(call(owner, BigInt(root), value), undefined);
      assert(body.equals(expected));
    }
  }
  assert(Object.values(counts).every(n => n));
  console.log(`${name} passed`, counts);
}

// A row joins a list at most once. The free row holds a pattern, so the
// comparison of all memory shows the element, the length and the flag as
// the only changes. A full array would move, which the proof excludes.
// The compiler's own lists live in an arena, whose cursor moves too.
export function dirtyList(name, call, memory, signature, wasm) {
  const body = Buffer.from(memory.buffer);
  const {projected, keyed} = signature;
  const at = Object.fromEntries(projected.observed.map(f => [f.name, f]));
  const arena = name.startsWith("life_"), cells = name.endsWith("cell");
  assert.equal(wasm.push_arena, arena);
  const pushes = projected.observed.filter(f => f.table?.push).map(f => f.ordinal);
  const table = cells ? at.cells : at.roots, prefix = arena ? "dirty_g" : "dirty_";
  const list = at[prefix + (cells ? "cells" : "roots")];
  assert.deepEqual([keyed, pushes], [[table.ordinal, list.ordinal], [list.ordinal]]);
  const owner = 256, rows = 8192, items = 12288, control = 12544, count = 3, {stride} = table.table;
  assert(stride === (arena ? cells ? 59 : 63 : 13) && list.table.stride === 4 && list.table.push === true);
  const column = Object.fromEntries(table.table.columns.map(c => [c.name, c.offset]));
  const held = column.refs ?? column.held ?? column.contents, live = column.live ?? column.live_refs ?? column.live_contents;
  const mark = column.dirty ?? column.dirty_g ?? column.flags;
  const receipt = {signature, wasm};
  const addresses = {[table.name]: rows, [list.name]: items};
  const saved = Buffer.from(body);
  const flags = cells ? [0, 1] : [0, 1, 2, 3, 0xfc, 0xff];
  const header = (field, data, length, capacity) => {
    const start = owner + field.offset;
    body.fill(0, start, start + 24);
    body.writeUInt32LE(data, start);
    body.writeUInt32LE(length, start + 4);
    body.writeUInt32LE(arena ? control : capacity, start + (arena ? 8 : 12));
  };
  const frames = [[0, -1], [1, -1], [-1, -1]];
  if (column.class_frame) frames.push([0, 0], [0, 1], [0, -(2 ** 31)]);
  let listed = 0, kept = 0, faults = 0;
  for (const length of [0, 1, 5]) for (const spare of [1, 4]) for (const off of [0, 1]) {
    for (const i of [0n, 1n, 2n, 3n, -1n, 1n << 32n]) for (const flag of flags) {
      for (const [frame, outer] of frames) for (const [now, before] of [[1, 1], [1, 0], [-1, 0], [0, 256]]) {
        body.set(saved);
        body.fill(0x5a, owner - 8, owner + projected.bytes + 8);
        body.fill(0xa5, rows - 8, rows + 256);
        body.fill(0xa5, items - 8, control + 64);
        const end = items + 4 * length, block = end + 4 * spare;
        header(table, rows, count, count);
        header(list, items, length, length + spare);
        if (arena) {
          // The block comes right after the free rows.
          body.writeUInt32LE(block, owner + list.offset + 8);
          body.writeUInt32LE(end, block);
          body.writeUInt32LE(items, block + 8);
        }
        body.writeUInt8(off, owner + at.discovery.offset);
        for (let k = 0; k < count; ++k) {
          // Every other row would be listed.
          const row = rows + stride * k, here = BigInt(k) === i;
          body.writeInt32LE(here ? frame : 0, row + column.frame);
          body.writeInt32LE(here ? before : 1, row + held);
          body.writeInt32LE(here ? now : 2, row + live);
          body.writeUInt8(here ? flag : 0, row + mark);
          if (column.class_frame) body.writeInt32LE(here ? outer : -1, row + column.class_frame);
        }
        checkReceiver(receipt, memory, owner, {addresses});
        const valid = i >= 0n && i < BigInt(count);
        if (!valid && !off) {
          assert.throws(() => call(owner, i), /unreachable|unexpected import call/);
          ++faults;
          continue;
        }
        const expected = Buffer.from(body);
        if (!off && frame === 0 && outer < 0 && now !== before && !(cells ? flag : flag & 2)) {
          expected.writeUInt8(cells ? 1 : flag | 2, rows + stride * Number(i) + mark);
          expected.writeInt32LE(Number(i), end);
          if (arena) expected.writeUInt32LE(end + 4, block);
          expected.writeUInt32LE(length + 1, owner + list.offset + 4);
          ++listed;
        } else ++kept;
        assert.equal(call(owner, i), undefined);
        assert(body.equals(expected));
      }
    }
  }
  header(list, items, 5, 5);
  const allot = (block, cursor, floor) => {
    if (!arena) return;
    body.writeUInt32LE(block, owner + list.offset + 8);
    body.writeUInt32LE(cursor, block);
    body.writeUInt32LE(floor, block + 8);
  };
  allot(items + 20, items + 20, items);
  assert.throws(() => checkReceiver(receipt, memory, owner), /no free row in dirty_/);
  if (arena) {
    allot(control, items + 24, items);
    assert.throws(() => checkReceiver(receipt, memory, owner), /wrong arena cursor for dirty_/);
    allot(control, items + 20, items + 24);
    assert.throws(() => checkReceiver(receipt, memory, owner), /no free row in dirty_/);
  }
  header(list, rows - 4 * 5, 5, 6);
  allot(control, rows, rows - 4 * 5);
  assert.throws(() => checkReceiver(receipt, memory, owner), /payload overlaps/);
  assert(listed && kept && faults);
  console.log(`${name} passed ${listed} pushes, ${kept} unchanged records and ${faults} bound faults.`);
}

// The helper sees the updated reference count. Exercise both directions of
// the comparison with the live count, independently of the epoch updates.
export function setRefs(name, call, memory, signature, wasm) {
  const page = memory.grow(1) * 65536, owner = page + 256;
  const body = Buffer.from(memory.buffer), expected = Buffer.from(body);
  const fields = Object.fromEntries(signature.projected.observed.map(f => [f.name, f]));
  const field = key => owner + fields[key].offset;
  const addresses = {cells: page + 8192, frames: page + 8704, cell_keys: page + 11264,
    cell_read_act: page + 11520, dirty_gcells: page + 11776};
  const table = (key, length) => {
    const base = field(key);
    body.fill(0, base, base + 24);
    body.writeUInt32LE(addresses[key], base);
    body.writeUInt32LE(length, base + 4);
  };
  assert.equal(name, "life_set_refs");
  assert.deepEqual(signature.keyed, [7, 9, 248]);
  assert.equal(wasm.push_arena, true);
  assert.deepEqual(Object.keys(addresses).map(k => fields[k].table.stride), [59, 704, 21, 4, 4]);
  const max = (1n << 63n) - 1n, min32 = -(2 ** 31), max32 = 2 ** 31 - 1;
  const counts = [[1, 0, 2, 0], [0, 7, 7, 8], [2, min32, min32, 0], [2, 0, 2, 2],
    [0, -1, max32, 0], [2, 3, min32, 3]];
  let marked = 0, observed = 0;
  for (const [i, old, refs, live] of counts) for (let bits = 0; bits < 64; ++bits) {
    const global = bits & 1, parameter = bits >> 1 & 1, frame = bits & 4 ? 2 : 0;
    const dirty = bits >> 3 & 1, observerDirty = bits >> 4 & 1;
    for (const [discovery, active, read, reads] of [[0, 3, 3, 3], [1, 3, 3, 3], [1, 3, 4, 3],
      [1, 0, 0, 3], [1, -1, -1, 3], [1, 3, 3, i]]) {
      body.fill(0xa5, page);
      // The list position and the cell index stored there can differ.
      const changed = old !== refs, length = bits & 32 ? i : (i + 1) % 3;
      const end = addresses.dirty_gcells + 4 * length;
      const block = end + (global ? 4 : 12);
      table("cells", 3);
      table("frames", changed && parameter ? 3 : 0);
      table("cell_keys", changed ? 3 : 0);
      table("cell_read_act", reads);
      table("dirty_gcells", length);
      body.writeUInt32LE(block, field("dirty_gcells") + 8);
      body.writeUInt32LE(end, block);
      body.writeUInt32LE(addresses.dirty_gcells, block + 8);
      body.writeUInt8(discovery, field("discovery"));
      body.writeInt32LE(active, field("cls_act"));
      body.writeUInt8(observerDirty, field("cls_self_dirty"));
      body.writeBigInt64LE(changed ? max - 1n : max, field("cell_clock"));
      body.writeBigInt64LE(changed && global ? -1n : max, field("global_epoch"));
      body.writeBigInt64LE(changed && global ? 4294967295n : max, field("global_refs_epoch"));
      for (let j = 0; j < 3; ++j) {
        const row = addresses.cells + 59 * j;
        body.writeInt32LE(j === i ? frame : 1, row + 4);
        body.writeUInt8(j === i ? parameter : 1, row + 12);
        body.writeInt32LE(j === i ? old : 42, row + 13);
        body.writeInt32LE(j === i ? live : 0, row + 17);
        body.writeUInt8(j === i ? dirty : 0, row + 38);
        body.writeBigInt64LE(j === frame ? -max - 1n : max, addresses.frames + 704 * j + 326);
        body.writeUInt8(j === i ? global : 0, addresses.cell_keys + 21 * j + 20);
        body.writeInt32LE(j === i ? read : -1, addresses.cell_read_act + 4 * j);
      }
      checkReceiver({signature, wasm}, memory, owner, {addresses});
      body.copy(expected, page, page);
      if (changed) {
        const here = addresses.cells + 59 * i;
        expected.writeBigInt64LE(max, field("cell_clock"));
        expected.writeInt32LE(refs, here + 13);
        if (global) {
          expected.writeBigInt64LE(0n, field("global_epoch"));
          expected.writeBigInt64LE(4294967296n, field("global_refs_epoch"));
        }
        if (parameter) expected.writeBigInt64LE(-max, addresses.frames + 704 * frame + 326);
        if (discovery && active > 0 && i < reads && read === active) {
          expected.writeUInt8(1, field("cls_self_dirty"));
          ++observed;
        }
        if (!discovery && frame === 0 && !dirty && live !== refs) {
          expected.writeUInt8(1, here + 38);
          expected.writeInt32LE(i, end);
          expected.writeUInt32LE(length + 1, field("dirty_gcells") + 4);
          expected.writeUInt32LE(end + 4, block);
          ++marked;
        }
      }
      assert.equal(call(owner, BigInt(i), BigInt(refs)), undefined);
      assert(body.equals(expected), `${name}(${[i, old, refs, live, bits, discovery, active, read, reads]}) changed memory`);
    }
  }
  assert.deepEqual([marked, observed], [48, 256]);
  const header = field("dirty_gcells"), control = body.readUInt32LE(header + 8);
  body.writeUInt32LE(addresses.cells, field("cell_keys"));
  assert.throws(() => checkReceiver({signature, wasm}, memory, owner), /overlap/);
  body.writeUInt32LE(addresses.cell_keys, field("cell_keys"));
  body.writeUInt32LE(control, control);
  assert.throws(() => checkReceiver({signature, wasm}, memory, owner), /wrong arena cursor/);
  body.writeUInt32LE((control - addresses.dirty_gcells) / 4, header + 4);
  assert.throws(() => checkReceiver({signature, wasm}, memory, owner), /no free row in dirty_gcells/);
  console.log(`${name} passed ${marked} dirty-list pushes and ${observed} observer updates.`);
}

// The compiler's life_set_live, run on random states against a model
// written from the source. The model keeps sets of cells and derives every
// bitmap and summary from them, so it has no masks to get wrong.
export function setLive(name, call, memory, signature, wasm) {
  const start = memory.grow(8) * 65536;
  const body = Buffer.from(memory.buffer);
  const {projected} = signature;
  const at = Object.fromEntries(projected.observed.map(f => [f.name, f]));
  const pushes = projected.observed.filter(f => f.table?.push).map(f => f.ordinal);
  assert.equal(name, "life_set_live");
  assert.deepEqual(pushes, [at.dirty_gcells.ordinal, at.dirty_groots.ordinal]);
  const owner = start + 256, count = 4200, words = 66, groups = 2, slots = 130, free = 4;
  const column = (table, key) => at[table].table.columns.find(c => c.name === key).offset;
  const lengths = {
    roots: 3, cells: count, frames: 3, cell_keys: count, live_bits: words, live_words: groups, holder_bits: words,
    live_holder_bits: words, live_holder_words: groups, local_holder_bits: words, local_holder_words: groups,
    live_glob_holder_bits: 3, "ro.holder_glob_idx": 5, dirty_gcells: 2, dirty_groots: 1,
  };
  // Arrays lie one after another with a gap that no call may touch. Each
  // list has free rows and then the arena block that holds its cursor.
  const address = {}, block = {}, shared = owner + projected.bytes + 16;
  let end = shared + 48;
  for (const [key, length] of Object.entries(lengths)) {
    address[key] = end;
    end += at[key].table.stride * length;
    if (at[key].table.push) { block[key] = end + 4 * free; end = block[key] + 16; }
    end = (end + 23) & ~7;
  }
  assert(end <= body.length, `the state needs ${end} bytes`);
  const receipt = {signature, wasm};
  const saved = Buffer.from(body.subarray(0, end + 64));
  const row = (table, i) => address[table] + at[table].table.stride * i;
  const field = key => owner + at[key].offset;
  const i32 = (table, i, key) => row(table, i) + column(table, key);
  let seed = 12345;
  const random = n => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return (seed >>> 8) % n; };
  const picked = [0, 1, 7, 63, 64, 130, 4095, 4096, 4159, 4199];

  // Write a table and its summary from the set of its cells.
  function bitmap(target, bits, summary, cells) {
    const full = Array(words).fill(0n);
    for (const cell of cells) full[Math.floor(cell / 64)] += 2n ** BigInt(cell % 64);
    full.forEach((x, i) => target.writeBigUInt64LE(x, row(bits, i)));
    if (summary) for (let g = 0; g < groups; ++g) {
      let sum = 0n;
      for (let k = 0; k < 64 && 64 * g + k < words; ++k) if (full[64 * g + k]) sum += 2n ** BigInt(k);
      target.writeBigUInt64LE(sum, row(summary, g));
    }
  }
  const state = {live: new Set(), held: new Set(), local: new Set(), holders: new Set(), slots: new Set()};
  const pairs = [["live_bits", "live_words", "live"], ["live_holder_bits", "live_holder_words", "held"],
                 ["local_holder_bits", "local_holder_words", "local"]];
  const plus = (target, place, n = 1n) => target.writeBigInt64LE(BigInt.asIntN(64, target.readBigInt64LE(place) + n), place);

  function reset() {
    body.set(saved);
    body.fill(0x5a, owner - 8, owner + projected.bytes + 8);
    body.fill(0xa5, address.roots - 8, end);
    for (const [key, length] of Object.entries(lengths)) {
      // The shared part of the receiver points to its array header.
      const header = at[key].table.mode === "dynamic" ? shared : field(key);
      if (header === shared) body.writeUInt32LE(shared, field(key));
      body.fill(0, header, header + 24);
      body.writeUInt32LE(address[key], header);
      body.writeUInt32LE(length, header + 4);
      if (!block[key]) { body.fill(0, address[key], row(key, length)); continue; }
      body.writeUInt32LE(block[key], field(key) + 8);
      body.writeUInt32LE(row(key, length), block[key]);
      body.writeUInt32LE(address[key], block[key] + 8);
    }
    for (const key of ["cell_clock", "global_epoch", "holder_grow_epoch", "global_live_epoch", "par_groot_mutated"]) {
      body.writeBigInt64LE(BigInt(random(1000)), field(key));
    }
    body.writeUInt8(random(4) ? 0 : 1, field("discovery"));
    body.writeUInt8(random(2), field("par_val_worker"));
    body.writeBigInt64LE([0n, 1n, 2n, -1n][random(4)], field("island"));
    [-1, 0, 63, 64, 129].forEach((x, i) => body.writeInt32LE(x, row("ro.holder_glob_idx", i)));
    for (let i = 0; i < 3; ++i) {
      body.writeInt32LE(random(2), i32("roots", i, "frame"));
      body.writeInt32LE(random(2) - 1, i32("roots", i, "class_frame"));
      body.writeInt32LE(random(2), i32("roots", i, "contents"));
      body.writeInt32LE(random(2), i32("roots", i, "live_contents"));
      body.writeUInt8([0, 1, 2, 0xff][random(4)], i32("roots", i, "flags"));
    }
    for (const set of Object.values(state)) set.clear();
    const plain = random(3) === 0;
    for (const cell of picked) {
      const global = plain ? 0 : random(2), on = random(2);
      body.writeUInt8(global, i32("cell_keys", cell, "global"));
      body.writeInt32LE([-1, 0, 1, 2, 3, 4, 5][random(7)], i32("cells", cell, "symbol"));
      body.writeInt32LE(random(2), i32("cells", cell, "frame"));
      body.writeInt32LE(random(3), i32("cells", cell, "root"));
      body.writeInt32LE(random(2), i32("cells", cell, "refs"));
      body.writeInt32LE(random(2), i32("cells", cell, "live_refs"));
      body.writeUInt8(on, i32("cells", cell, "live"));
      body.writeUInt8(random(2), i32("cells", cell, "dirty_g"));
      if (random(4)) state.holders.add(cell);
      if (!on) continue;
      state.live.add(cell);
      if (state.holders.has(cell)) { state.held.add(cell); if (!global) state.local.add(cell); }
    }
    for (let i = 0; i < 129; i += 1 + random(40)) state.slots.add(i);
    // Often zero, as in a module without live globals.
    const shown = [...state.live].filter(cell => body.readUInt8(i32("cell_keys", cell, "global"))).length;
    body.writeBigInt64LE(BigInt(shown), field("global_live_count"));
    draw(body);
  }
  function draw(target) {
    for (const [bits, summary, key] of pairs) bitmap(target, bits, summary, state[key]);
    bitmap(target, "holder_bits", null, state.holders);
    for (let w = 0; w < 3; ++w) {
      let full = 0n;
      for (const i of state.slots) if (Math.floor(i / 64) === w) full += 2n ** BigInt(i % 64);
      target.writeBigUInt64LE(full, row("live_glob_holder_bits", w));
    }
  }
  function push(target, key, value) {
    const length = target.readUInt32LE(field(key) + 4), place = row(key, length);
    target.writeInt32LE(value, place);
    target.writeUInt32LE(place + 4, block[key]);
    target.writeUInt32LE(length + 1, field(key) + 4);
  }
  // The effects in the order of the source.
  const seen = {unchanged: 0, set: 0, cleared: 0, summaries: 0, islands: 0, cells: 0, roots: 0};
  function step(old, target, cell, live) {
    const get = (table, i, key) => old.readInt32LE(i32(table, i, key));
    const flag = (table, i, key) => old.readUInt8(i32(table, i, key));
    if (flag("cells", cell, "live") === live) { ++seen.unchanged; return; }
    const outer = get("cells", cell, "frame") === 0, discovery = old.readUInt8(field("discovery"));
    const global = flag("cell_keys", cell, "global"), change = key => live ? state[key].add(cell) : state[key].delete(cell);
    if (old.readUInt8(field("par_val_worker")) && outer) plus(target, field("par_groot_mutated"));
    if (global) {
      plus(target, field("global_epoch"));
      plus(target, field("global_live_count"), live ? 1n : -1n);
      const symbol = get("cells", cell, "symbol");
      const slot = symbol >= 0 && symbol < lengths["ro.holder_glob_idx"] ? old.readInt32LE(row("ro.holder_glob_idx", symbol)) : -1;
      if (slot >= 0) live ? state.slots.add(slot) : state.slots.delete(slot);
    }
    if (!discovery && outer) plus(target, field("global_live_epoch"));
    plus(target, field("cell_clock"));
    target.writeUInt8(live, i32("cells", cell, "live"));
    change("live");
    const word = Math.floor(cell / 64);
    if (![...state.live].some(c => Math.floor(c / 64) === word)) ++seen.summaries;
    if (state.holders.has(cell)) {
      change("held");
      if (!global) change("local");
      if (live && !discovery) {
        plus(target, field("holder_grow_epoch"));
        const island = Number(old.readBigInt64LE(field("island")));
        if (island > 0) { plus(target, i32("frames", island, "local_grow_epoch")); ++seen.islands; }
        if (outer) {
          plus(target, field("global_live_epoch"));
          if (!flag("cells", cell, "dirty_g") && get("cells", cell, "live_refs") !== get("cells", cell, "refs")) {
            target.writeUInt8(1, i32("cells", cell, "dirty_g"));
            push(target, "dirty_gcells", cell);
            ++seen.cells;
          }
          const root = get("cells", cell, "root"), flags = flag("roots", root, "flags");
          if (get("roots", root, "frame") === 0 && get("roots", root, "class_frame") < 0 && !(flags & 2)
              && get("roots", root, "live_contents") !== get("roots", root, "contents")) {
            target.writeUInt8(flags + 2, i32("roots", root, "flags"));
            push(target, "dirty_groots", root);
            ++seen.roots;
          }
        }
      }
    }
    draw(target);
    ++seen[live ? "set" : "cleared"];
  }
  const compare = (cell, live) => {
    const old = Buffer.from(body), expected = Buffer.from(body);
    step(old, expected, cell, live);
    assert.equal(call(owner, BigInt(cell), live), undefined);
    if (body.equals(expected)) return;
    // Identify the six omissions that change exactly one summary word.
    // A missing bit store or an unrelated difference cannot count here.
    const message = `cell ${cell} set to ${live}`;
    for (const [, summary] of pairs) {
      const location = row(summary, Math.floor(cell / 4096));
      const stale = Buffer.from(expected);
      old.copy(stale, location, location, location + 8);
      assert(!body.equals(stale), `${message}, stale ${summary}`);
    }
    assert.fail(message);
  };
  for (let turn = 0; turn < 600; ++turn) {
    reset();
    checkReceiver(receipt, memory, owner, {addresses: address});
    // A few calls in a row, so that words lose their last bit.
    for (let k = 0; k < 3; ++k) compare(picked[random(picked.length)], random(2));
  }
  assert(Object.values(seen).every(n => n), JSON.stringify(seen));
  // Outside the tables the call traps.
  let faults = 0;
  for (const cell of [BigInt(count), -1n, 1n << 32n]) {
    reset();
    assert.throws(() => call(owner, cell, 1), /unreachable|unexpected import call/);
    ++faults;
  }
  body.set(saved);
  console.log(`${name} passed`, seen, `and ${faults} bound faults`);
}
