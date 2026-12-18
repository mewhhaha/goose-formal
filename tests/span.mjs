import assert from "node:assert/strict";

export const spans = ["ws_specs_same_order", "cc_match_bytes", "cc_split_match"];

export function compareSlices(name, call, globals, wasm) {
  const {memory, a, p: stack} = globals;
  const bytes = Buffer.from(memory.buffer);
  const packed = (ptr, length) => BigInt(ptr) | BigInt(length) << 32n;
  const sp = stack.value;
  assert(wasm.empty_channels);
  let returns = 0, faults = 0;
  function expect(result, ...args) {
    const before = Buffer.from(bytes);
    if (result === null) {
      assert.throws(() => call(...args), /unreachable|unexpected import call abort/);
      faults++;
    } else {
      assert.equal(call(...args), Number(result));
      returns++;
    }
    assert.equal(stack.value, sp);
    assert.equal(a.value, 0);
    assert.equal(memory.buffer, bytes.buffer);
    assert(bytes.equals(before));
  }
  const specs = name === "ws_specs_same_order";
  const stride = specs ? 4 : 1;
  for (const n of [0, 1, 2, 5, 127, 128, 257, 4097]) {
    const p = 131, q = bytes.length - stride * n;
    assert(p + stride * (n + 4) < q);
    for (let i = 0; i < (n + 4) * stride; i++) bytes[p + i] = 181 * i + 137;
    const start = specs ? 0 : 3;
    bytes.copy(bytes, q, p + start, p + start + stride * n);
    const pat = packed(q, n);
    const end = BigInt(start + n);
    const buf = packed(p, n + start);
    function compare(same) {
      if (specs) {
        expect(same, buf, pat);
        expect(same, pat, buf);
      } else {
        expect(same, buf, 3n, end, pat);
        expect(same, buf, 3n, (1n << 63n) - 1n, pat);
      }
    }
    compare(true);
    if (specs) {
      expect(true, buf, buf);
      expect(false, packed(p, n + 1), pat);
    } else {
      expect(true, pat, 0n, BigInt(n), pat);
      expect(false, buf, 3n, end - 1n, pat);
      expect(false, buf, 3n, -1n, pat);
      if (n) {
        expect(false, packed(p, 0), 0n, 0n, pat);
        expect(null, packed(p, start + n - 1), 3n, end, pat);
        expect(null, buf, -1n, end, pat);
        expect(null, buf, (1n << 63n) - 1n, end, pat);
      }
    }
    if (n) for (const k of new Set([0, (n >> 1) * stride, n * stride - 1])) {
      bytes[q + k] ^= 128;
      compare(false);
      // The first mismatch wins even when a later read would trap.
      if (!specs && !k && n > 1) expect(false, packed(p, start + 1), 3n, end, pat);
      bytes[q + k] ^= 128;
    }
  }
  console.log(name, "passed", returns, "comparisons and", faults, "out-of-range traps");
}
