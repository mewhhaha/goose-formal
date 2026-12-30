import assert from "node:assert/strict";

// Decide each result from the text itself with unbounded integers. The
// reader keeps every digit whose value still fits in an i64.
const TOP = (1n << 63n) - 1n;

function read(bytes, start) {
  let at = start, value = 0n;
  while (at < bytes.length && bytes[at] >= 0x30 && bytes[at] <= 0x39) {
    const next = BigInt(String(value) + String.fromCharCode(bytes[at]));
    if (next > TOP) return [0n, 0, at];
    value = next;
    at++;
  }
  return at === start ? [0n, 0, at] : [value, 1, at];
}

function whole(bytes) {
  const [value, ok, at] = read(bytes, 0);
  return [value, Number(ok === 1 && at === bytes.length)];
}

// One B may follow the unit, and at most 18 bytes are left for the digits.
const UNITS = { K: 10n, M: 20n, G: 30n, T: 40n };

function size(bytes) {
  const word = Buffer.from(bytes).toString("latin1").replace(/[Bb]$/, "");
  const parts = /^([0-9]{1,18})([KMGTkmgt]?)$/.exec(word);
  if (!parts) return [0n, 0];
  const value = BigInt(parts[1]) << (UNITS[parts[2].toUpperCase()] ?? 0n);
  return value > TOP ? [0n, 0] : [value, 1];
}

function sizes() {
  const numbers = ["", "0", "7", "007", "64", "1x", "x1", " 1", "-1", "9".repeat(17), "9".repeat(18), "9".repeat(19),
                   "0".repeat(18), "0".repeat(19)];
  // The largest number that fits below each unit, and the ones around it.
  for (const shift of Object.values(UNITS)) {
    for (let d = -2n; d <= 2n; d++) numbers.push(String((TOP >> shift) + d));
  }
  const ends = ["", ..."BbKkMmGgTt", "BB", "bB", "KB", "kb", "Mb", "mB", "GB", "gb", "TB", "tb", "BK", "KK", "MK", "KBB", "K "];
  const bytes = numbers.flatMap(number => ends.map(end => [...Buffer.from(number + end)]));
  for (let b = 0; b < 256; b++) bytes.push([b], [0x34, b], [0x34, b, 0x42], [0x34, b, 0x4b], [b, 0x35, 0x74, 0x62]);
  return bytes;
}

function texts() {
  const words = ["", "0", "7", "00", "0012", "12x", "x12", " 1", "1 ", "+1", "-1", "1/2", "1:2", "/", ":",
                 "9".repeat(18), "9".repeat(19), "9".repeat(40), "0".repeat(40), "0".repeat(30) + "5",
                 "0".repeat(25) + String(TOP), String(TOP) + "x", String(TOP) + "0"];
  for (let d = -12n; d <= 12n; d++) {
    words.push(String(TOP + d), String(TOP / 10n + d), String((1n << 64n) + d));
  }
  for (let k = 0n; k <= 20n; k++) words.push(String(10n ** k), String(10n ** k - 1n));
  const bytes = words.map(word => [...Buffer.from(word)]);
  for (let b = 0; b < 256; b++) bytes.push([b], [0x34, b], [0x34, b, 0x35]);
  return bytes;
}

export function decimal(name, call, memory) {
  const data = 1031, cell = 613;
  const body = Buffer.from(memory.buffer, 0, 2048);
  const view = new DataView(memory.buffer, 0, 2048);
  const pack = size => BigInt.asIntN(64, BigInt(size) << 32n | BigInt(data));
  let good = 0, bad = 0;
  for (const text of name === "driver_size" ? sizes() : texts()) {
    body.fill(0xa5);
    body.set(text, data);
    // A digit just past the end must never be read.
    body[data + text.length] = 0x31;
    if (name !== "cache_parse_uint") {
      const expected = name === "driver_size" ? size(text) : whole(text);
      const before = Buffer.from(body);
      assert.deepEqual(call(pack(text.length)), expected, `${name} of ${Buffer.from(text)}`);
      assert.deepEqual(body, before);
      expected[1] ? good++ : bad++;
      continue;
    }
    const far = [1n << 32n, TOP];
    for (const pos of [...Array(text.length + 2).keys()].map(BigInt).concat(far)) {
      view.setBigInt64(cell, pos, true);
      const [value, ok, at] = pos < BigInt(text.length) ? read(text, Number(pos)) : [0n, 0, pos];
      const expected = Buffer.from(body);
      expected.writeBigInt64LE(BigInt(at), cell);
      assert.deepEqual(call(pack(text.length), cell), [value, ok], `${Buffer.from(text)} at ${pos}`);
      assert.deepEqual(body, expected);
      ok ? good++ : bad++;
    }
  }
  assert(good > 100 && bad > 100);
  if (name === "cache_parse_uint") {
    // The entry condition excludes negative positions. The bounds check still aborts.
    view.setBigInt64(cell, -1n, true);
    assert.throws(() => call(pack(16), cell), /unexpected import call abort/);
    assert.equal(view.getBigInt64(cell, true), -1n);
  }
  console.log(`${name} read ${good} numbers and rejected ${bad} texts.`);
}

// Parse the whole digit run using unbounded integers, independently of
// the optimized accumulator stopping once it reaches the limit.
export function helperId(call, memory) {
  function expected(text, at, to, limit) {
    if (at >= to) return -1n;
    if (at < 0n || at >= BigInt(text.length)) return null;
    const slice = text.subarray(Number(at), Number(to)).toString("latin1");
    const digits = /^[0-9]+/.exec(slice)?.[0];
    if (!digits) return -1n;
    if (digits.length === slice.length && to > BigInt(text.length)) return null;
    if (/^[A-Za-z_]/.test(slice.slice(digits.length))) return -1n;
    const value = BigInt(digits);
    return value < limit ? value : -1n;
  }

  const bytes = Buffer.from(memory.buffer, 0, 2048);
  let accepted = 0, refused = 0, traps = 0;
  function trial(raw, start, end, cap) {
    const text = Buffer.from(raw);
    const at = BigInt(start), to = BigInt(end), limit = BigInt(cap);
    const value = expected(text, at, to, limit);
    for (const data of [83, 1031]) {
      bytes.fill(0xa5);
      bytes.set(text, data);
      bytes[data + text.length] = 0x31;
      const before = Buffer.from(bytes);
      const packed = BigInt(text.length) << 32n | BigInt(data);
      const run = () => call(packed, at, to, limit);
      if (value === null) {
        assert.throws(run, {message: "unexpected import call abort"});
        traps++;
      } else {
        assert.equal(run(), value, [text.toString("hex"), at, to, limit].join(" "));
        if (value >= 0n) accepted++;
        else refused++;
      }
      assert.deepEqual(bytes, before);
    }
  }

  const large = 1n << 59n;
  for (let b = 0; b < 256; b++) {
    trial([b], 0, 1, 100);
    trial([55, b], 0, 2, 100);
    trial([55, b], 0, 1, 8);
    trial([55, b, 48], 0, 3, 7);
    trial([b, 57, 57, 33], 1, 4, 100);
  }
  for (const text of ["", "0", "9", "19", "123", "00017_", "7a", "7 ", "17:3",
                      String(large - 2n), String(large - 1n), "9".repeat(80), "0".repeat(80) + "7"]) {
    for (const limit of [-1, 0, 1, 9, 10, 17, 18, 123, 124, large - 1n]) {
      trial(text, 0, text.length, limit);
      trial(text, 0, text.length + 1, limit);
      trial(text, -1, text.length, limit);
      trial(text, text.length, text.length, limit);
      if (text.length) trial(text, 0, text.length - 1, limit);
    }
  }
  trial("9", 0, 1, -(1n << 63n));
  trial("7", 1n << 32n, TOP, 2);
  trial("78", -(1n << 63n), -1, 9);
  trial("78", -1, -1, 9);
  assert(accepted > 500 && refused > 500 && traps > 100);
  console.log("cc_parse_helper_id", accepted, "ids,", refused, "refusals,", traps, "traps");
}
