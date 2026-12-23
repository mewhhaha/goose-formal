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
  for (const text of texts()) {
    body.fill(0xa5);
    body.set(text, data);
    // A digit just past the end must never be read.
    body[data + text.length] = 0x31;
    if (name === "driver_number") {
      const [value, ok, at] = read(text, 0);
      const whole = Number(ok === 1 && at === text.length);
      const before = Buffer.from(body);
      assert.deepEqual(call(pack(text.length)), [value, whole], `driver_number of ${Buffer.from(text)}`);
      assert.deepEqual(body, before);
      whole ? good++ : bad++;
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
