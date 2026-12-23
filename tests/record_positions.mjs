import assert from "node:assert/strict";

// Each entry lists the declared parameters and the expected effect. L is
// the log, S the state, v a value and b a flag.
const cases = {
  total: ["vLbS", (r, v, b) => b ? r.extra : r.full ? r.last : v],
  note: ["vLS", (r, v) => { if (r.full) r.current = v; r.extra = r.last; }],
  relay: ["SvL", (r, v) => { if (r.full) r.current = v; r.extra = r.last; }],
  both: ["vLbS", (r, v, b) => { r.last = v; if (!b) { r.current = v; r.full = 0; } }],
  settle: ["vLS", (r, v) => { if (r.full) return 0; r.current = v; return 1; }],
};

export function placed(name, signature) {
  return name in cases && Boolean(signature.projected?.others) && signature.memory;
}

export function recordPositions(name, call, memory) {
  const [order, effect] = cases[name];
  const log = 111, state = 211;
  const bytes = Buffer.from(memory.buffer, 0, 512);
  const words = [0n, 1n, -1n, -(1n << 63n), 1n << 32n];
  const write = r => {
    bytes.writeBigInt64LE(r.last, log);
    bytes[log + 8] = r.full;
    bytes.writeBigInt64LE(r.current, state);
    bytes.writeBigInt64LE(r.extra, state + 8);
  };
  let calls = 0;
  for (const last of words) for (const full of [0, 1]) for (const value of words) for (const flag of [0, 1]) {
    const record = {last, full, current: 17n, extra: 23n};
    bytes.fill(0x67);
    write(record);
    const actual = call(...[...order].map(c => ({v: value, b: flag, L: log, S: state})[c]));
    const got = Buffer.from(bytes);
    const answer = effect(record, value, flag);
    write(record);
    assert.deepEqual(got, bytes);
    assert.equal(actual, answer);
    calls++;
  }
  console.log(name, "passed", calls, "calls with its records behind other parameters");
}
