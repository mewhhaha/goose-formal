import assert from "node:assert/strict";

// Rotate a fixed-width sequence of digits, independent of the two Wasm
// shifts and the compiler's truncation of the shift count.
function rotate(x, count) {
  const bits = x.toString(2).padStart(64, "0");
  return BigInt("0b" + bits.slice(count) + bits.slice(0, count));
}

function round(a, b, c, d) {
  const ab = BigInt.asUintN(64, a + b);
  const cd = BigInt.asUintN(64, c + d);
  const y = rotate(b, 13) ^ ab;
  const w = rotate(d, 16) ^ cd;
  const x = BigInt.asUintN(64, rotate(ab, 32) + w);
  const z = BigInt.asUintN(64, cd + y);
  return [x, rotate(y, 17) ^ z, rotate(z, 32), rotate(w, 21) ^ x];
}

function absorb([a, b, c, d, count], word) {
  const next = round(a, b, c, d ^ word);
  next[0] ^= word;
  return [...next, BigInt.asUintN(64, count + 1n)];
}

// The length comes first, then each block of eight bytes as a little-endian
// word. What is left is one more word, unless nothing is left.
function absorbBytes(state, bytes) {
  let next = absorb(state, BigInt(bytes.length));
  for (let at = 0; at < bytes.length; at += 8) {
    const digits = [...bytes.slice(at, at + 8)].reverse().map(b => b.toString(16).padStart(2, "0"));
    next = absorb(next, BigInt("0x" + digits.join("")));
  }
  return next;
}

function cacheBytes(call, memory, signature) {
  const max = (1n << 64n) - 1n;
  const body = Buffer.from(memory.buffer, 0, 1024);
  const address = 123;
  assert.equal(signature.projected.bytes, 40);
  const states = [
    [0n, 0n, 0n, 0n, 0n], [max, max, max, max, max],
    [0x736f6d6570736575n, 0x646f72616e646f6dn, 0x6c7967656e657261n, 0x7465646279746573n, max - 1n],
  ];
  let cases = 0;
  for (const base of [512, 513, 517, 519]) {
    for (const length of [...Array(18).keys(), 23, 24, 25, 63, 64, 65, 200]) {
      const texts = [
        Uint8Array.from({length}, (_, n) => (37 * n + 11) & 255),
        new Uint8Array(length).fill(0), new Uint8Array(length).fill(255),
      ];
      for (const state of states) for (const text of texts) {
        // The bytes around the text and the record must neither count nor change.
        body.fill(0xa5);
        state.forEach((v, k) => body.writeBigUInt64LE(v, address + 8 * k));
        body.set(text, base);
        const expected = Buffer.from(body);
        absorbBytes(state, text).forEach((v, k) => expected.writeBigUInt64LE(v, address + 8 * k));
        assert.equal(call(address, BigInt.asIntN(64, BigInt(length) << 32n | BigInt(base))), undefined);
        assert.deepEqual(body, expected, `${length} bytes at ${base}`);
        ++cases;
      }
    }
  }
  console.log(`cache_sp_bytes absorbed ${cases} texts and kept the bytes around the record.`);
}

export function cacheRound(name, call, memory, signature) {
  if (name === "cache_sp_bytes") return cacheBytes(call, memory, signature);
  const top = 1n << 63n;
  const max = 2n * top - 1n;
  const words = [0n, 1n, top - 1n, top, max - 1n, max, 0x829e5174f0a3bc6dn];
  const body = Buffer.from(memory.buffer, 0, 512);
  const address = 123;
  assert.equal(signature.projected.bytes, 40);
  const direct = name === "cache_sip_round";
  const byte = name === "cache_sp_u8";
  const values = direct ? [null] : byte ? Array.from({length: 256}, (_, n) => n) : words;
  assert.deepEqual(signature.projected.observed.map(f => f.offset), direct ? [0, 8, 16, 24] : [0, 8, 16, 24, 32]);
  let cases = 0;
  for (const [i, a] of words.entries()) for (const [j, b] of words.entries()) {
    const c = words[(i + 2 * j) % words.length];
    const d = words[(2 * i + j) % words.length];
    for (const count of words) for (const value of values) {
      body.fill(0xa5);
      [a, b, c, d, count].forEach((v, k) => body.writeBigUInt64LE(v, address + 8 * k));
      const expected = Buffer.from(body);
      const input = direct ? 0n : byte ? BigInt(256 + value) : value;
      const fields = round(a, b, c, d ^ input);
      fields[0] ^= input;
      if (!direct) fields.push(BigInt.asUintN(64, count + 1n));
      fields.forEach((v, k) => expected.writeBigUInt64LE(v, address + 8 * k));
      const args = direct ? [] : [byte ? value : BigInt.asIntN(64, value)];
      assert.equal(call(address, ...args), undefined);
      assert.deepEqual(body, expected);
      ++cases;
    }
  }
  console.log(`${name} passed ${cases} state updates including the record frame.`);
}

// The hash is a record inside the worker. Both type tables are borrowed
// slices, so check the whole memory after every call.
export function typeHash(name, call, memory, signature) {
  const {projected} = signature;
  const [worker] = projected.others;
  const [{ordinal, offset, record}] = worker.observed;
  assert.deepEqual([worker.bytes, worker.observed.length, ordinal, record.bytes], [119, 1, 0, 40]);
  assert.deepEqual(record.observed.map(f => f.offset), [0, 8, 16, 24, 32]);
  const [first, second] = projected.observed.map(f => f.offset);
  const mask = 0xffffffffffffffffn;
  const words = [0n, 1n, 1n << 63n, mask, 0x829e5174f0a3bc6dn, 0x7a00000000000000n];
  const body = Buffer.from(memory.buffer);
  const context = 211, owner = 503, left = body.length - 128, right = left - 72;
  const slice = (at, data, length) => {
    body.writeUInt32LE(data, at);
    body.writeUInt32LE(length, at + 4);
  };
  const absorb = ([a, b, c, d, count], value) => {
    const [x, ...rest] = round(a, b, c, d ^ value);
    return [x ^ value, ...rest, BigInt.asUintN(64, count + 1n)];
  };
  let absorbed = 0, markers = 0, faults = 0;
  const saved = Buffer.from(body);
  for (const [n, m] of [[0, 0], [4, 4], [4, 2], [2, 4]]) for (let salt = 0; salt < words.length; ++salt) {
    for (const id of [-(1n << 63n), -1n, 0n, 1n, 2n, 3n, 4n, 1n << 32n, (1n << 63n) - 1n]) {
      body.set(saved);
      body.fill(0xa5, context, owner + worker.bytes + 32);
      body.fill(0x5a, right - 8);
      slice(context + first, left, n);
      slice(context + second, right, m);
      const h0 = Array.from({length: n}, (_, i) => words[(i + salt) % words.length]);
      const h1 = Array.from({length: m}, (_, i) => words[(3 * i + salt + 1) % words.length] ^ BigInt(i));
      h0.forEach((v, i) => body.writeBigUInt64LE(v, left + 8 * i));
      h1.forEach((v, i) => body.writeBigUInt64LE(v, right + 8 * i));
      let state = Array.from({length: 5}, (_, i) => words[(i * salt + i) % words.length]);
      state.forEach((v, i) => body.writeBigUInt64LE(v, owner + offset + 8 * i));
      const i = Number(id), known = id >= 0n && id < BigInt(n);
      const invoke = () => call(context, owner, id);
      if (known && i >= m) {
        assert.throws(invoke, /unreachable|unexpected import call/);
        ++faults;
        continue;
      }
      state = known ? absorb(absorb(state, h0[i]), h1[i]) : absorb(state, 0x7an << 56n);
      const expected = Buffer.from(body);
      state.forEach((v, k) => expected.writeBigUInt64LE(v, owner + offset + 8 * k));
      assert.equal(invoke(), undefined);
      assert(body.equals(expected));
      if (known) ++absorbed; else ++markers;
    }
  }
  assert(absorbed && markers && faults);
  console.log(`${name} passed ${absorbed} table hashes, ${markers} markers and ${faults} read faults.`);
}

// A field with a number of its own adds that number. Any other field adds the
// text of its name as well, which the token of its declaration marks.
export function fieldOrd(name, call, memory, signature) {
  const {projected} = signature;
  const [worker] = projected.others;
  const [{offset, record}] = worker.observed;
  assert.deepEqual([worker.bytes, worker.observed.length, offset, record.bytes], [119, 1, 0, 40]);
  const at = Object.fromEntries(projected.observed.map(f => [f.name, f]));
  assert.deepEqual(projected.observed.map(f => f.name), ["nodes", "tokens", "text", "global_node_canon"]);
  const column = (table, key) => table.table.columns.find(c => c.name === key).offset;
  const token = column(at.nodes, "token"), start = column(at.tokens, "start"), end = column(at.tokens, "end");
  const body = Buffer.from(memory.buffer);
  const context = 211, owner = 503, texts = body.length - 131, canons = texts - 45, tokens = canons - 260, nodes = tokens - 410;
  const slice = (field, data, length) => {
    body.writeUInt32LE(data, context + field.offset);
    body.writeUInt32LE(length, context + field.offset + 4);
  };
  const mask = (1n << 64n) - 1n, low = -(2 ** 31), high = 2 ** 31 - 1;
  const states = [[0n, 0n, 0n, 0n, 0n], [mask, mask, mask, mask, mask],
    [0x736f6d6570736575n, 0x646f72616e646f6dn, 0x6c7967656e657261n, 0x7465646279746573n, 41n]];
  const text = Uint8Array.from({length: 40}, (_, n) => (37 * n + 200) & 255);
  // Empty, within a word, whole words, a rest, and the four ways to leave the text.
  const spans = [[0, 0], [40, 40], [3, 4], [5, 13], [1, 17], [0, 40], [7, 26], [6, 5], [0, 41], [-1, 4], [low, low], [2, -1]];
  const count = {missing: 0, numbered: 0, unnamed: 0, named: 0, empty: 0, trapped: 0};
  const saved = Buffer.from(body);

  const check = (kind, state, id, wanted) => {
    state.forEach((v, k) => body.writeBigUInt64LE(v, owner + offset + 8 * k));
    const expected = Buffer.from(body);
    const invoke = () => call(context, owner, id);
    if (wanted === null) {
      assert.throws(invoke, /unreachable|unexpected import call/);
      ++count.trapped;
    } else {
      wanted.forEach((v, k) => expected.writeBigUInt64LE(v, owner + offset + 8 * k));
      assert.equal(invoke(), undefined);
      assert(body.equals(expected), `${kind} ${id}`);
      ++count[kind];
    }
  };
  const place = (lengths, canon, names, ranges) => {
    body.set(saved);
    body.fill(0xa5, context, owner + worker.bytes + 32);
    body.fill(0x5a, nodes - 8);
    [[at.nodes, nodes], [at.tokens, tokens], [at.text, texts], [at.global_node_canon, canons]]
      .forEach(([field, data], k) => slice(field, data, lengths[k]));
    body.set(text, texts);
    canon.forEach((v, k) => body.writeInt32LE(v, canons + 4 * k));
    names.forEach((v, k) => body.writeInt32LE(v, nodes + at.nodes.table.stride * k + token));
    ranges.forEach(([a, b], k) => {
      body.writeInt32LE(a, tokens + at.tokens.table.stride * k + start);
      body.writeInt32LE(b, tokens + at.tokens.table.stride * k + end);
    });
  };

  for (const state of states) {
    place([3, 2, 40, 4], [0, 1, high, 77], [0, 1, 0], [[0, 1], [1, 2]]);
    for (const id of [-(1n << 63n), -1n, 4n, 1n << 32n, (1n << 63n) - 1n]) check("missing", state, id, absorb(state, mask));
    [0n, 1n, BigInt(high), 77n].forEach((v, k) => check("numbered", state, BigInt(k), absorb(state, v)));
    for (const ord of [-1, -2, low]) {
      const first = absorb(state, BigInt.asUintN(64, BigInt(ord)));
      // The token is absent, or the table of nodes ends before the field.
      place([5, 2, 40, 6], [ord, ord, ord, ord, ord, ord], [-1, 2, low, high, 3], [[0, 1], [1, 2]]);
      for (let k = 0; k < 5; ++k) check("unnamed", state, BigInt(k), first);
      check("unnamed", state, 5n, null);
      for (let from = 0; from < spans.length; from += 4) {
        place([4, 4, 40, 4], [ord, ord, ord, ord], [2, 0, 3, 1], spans.slice(from, from + 4));
        [2, 0, 3, 1].forEach((k, i) => {
          const [a, b] = spans[from + k];
          const known = 0 <= a && a <= b && b <= 40;
          check(a === b ? "empty" : "named", state, BigInt(i), known ? absorbBytes(first, text.slice(a, b)) : null);
        });
      }
    }
  }
  assert(Object.values(count).every(n => n > 0));
  console.log(`${name} passed ${JSON.stringify(count)}`);
}
