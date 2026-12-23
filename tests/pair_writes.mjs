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
