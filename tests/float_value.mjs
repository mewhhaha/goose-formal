import assert from "node:assert/strict";

// Math.fround is an independent conversion to binary32 and back.
export function floatValue(call, programTables) {
  const view = new DataView(new ArrayBuffer(8));
  function double(bits) {
    view.setBigUint64(0, bits);
    return view.getFloat64(0);
  }
  function bits(value) {
    view.setFloat64(0, value);
    return view.getBigUint64(0);
  }
  const min = -(1n << 63n), last = 1n << 28n, sign = 1n << 63n;
  const values = [];
  for (const exponent of [0n, 1n, 872n, 873n, 874n, 895n, 896n, 897n, 1023n, 1150n, 1151n, 2046n]) {
    for (const fraction of [0n, 1n, last - 1n, last, last + 1n, 3n * last, (1n << 52n) - last - 1n, (1n << 52n) - last, (1n << 52n) - 1n]) {
      values.push(exponent << 52n | fraction, sign | exponent << 52n | fraction);
    }
  }
  values.push(2047n << 52n, sign | 2047n << 52n);
  const types = [...Array(12)].map(() => ({}));
  types.push({kind: 4, count: 32n}, {kind: 4, count: 64n}, {kind: 7, count: 32n}, {kind: 3, count: 8n});
  const single = new Set([10n, 12n]);
  let rounded = 0, kept = 0, faults = 0;
  const {p, readOnly} = programTables([], types, []);
  readOnly(() => {
    for (const x of values) {
      for (const ty of [min, -1n, 0n, 5n, 10n, 11n, 12n, 13n, 14n, 15n]) {
        const wanted = single.has(ty) ? bits(Math.fround(double(x))) : x;
        assert.equal(bits(call(p, ty, double(x))), wanted, `type ${ty}, bits ${x.toString(16)}`);
        if (single.has(ty)) rounded++; else kept++;
      }
    }
    for (const ty of [10n, 12n]) assert(Number.isNaN(call(p, ty, NaN)));
    for (const ty of [16n, 1n << 32n]) {
      assert.throws(() => call(p, ty, 1), /unreachable|unexpected import call/);
      faults++;
    }
  });
  console.log("opt_float_value", rounded, "rounded and", kept, "unchanged values,", faults, "out-of-range traps");
}
