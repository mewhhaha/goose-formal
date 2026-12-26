// Feed both operands as integers, reinterpreting their bits inside Wasm
// so the host cannot change a NaN payload before the comparison.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

function adapter(call, wide) {
  const section = (id, bytes) => [id, bytes.length, ...bytes];
  const type = t => [0x60, 2, t, t, 1, 0x7f];
  const cast = wide ? 0xbf : 0xbe;
  const body = [0, 0x20, 0, cast, 0x20, 1, cast, 0x10, 0, 0x0b];
  const module = new WebAssembly.Module(Uint8Array.of(
    0, 97, 115, 109, 1, 0, 0, 0,
    ...section(1, [2, ...type(wide ? 0x7c : 0x7d), ...type(wide ? 0x7e : 0x7f)]),
    ...section(2, [1, 1, 109, 1, 102, 0, 0]),
    ...section(3, [1, 1]),
    ...section(7, [1, 1, 120, 0, 1]),
    ...section(10, [1, body.length, ...body]),
  ));
  return new WebAssembly.Instance(module, { m: { f: call } }).exports.x;
}

const comparisons = {
  eq: (a, b) => a === b, ne: (a, b) => a !== b,
  lt: (a, b) => a < b, gt: (a, b) => a > b, le: (a, b) => a <= b, ge: (a, b) => a >= b,
};

function inputs(wide) {
  const sign = 1n << (wide ? 63n : 31n);
  const fraction = 1n << (wide ? 52n : 23n);
  const maxExponent = wide ? 2047n : 255n;
  const bias = maxExponent / 2n;
  const view = new DataView(new ArrayBuffer(8));
  const result = [];
  // Zero and subnormals, the smallest normal, values on either side of
  // one, the largest finite values, infinities and both classes of NaNs.
  for (const exponent of [0n, 1n, bias - 1n, bias, bias + 1n, maxExponent - 1n, maxExponent]) {
    for (const payload of [0n, 1n, 2n, fraction / 2n - 1n, fraction / 2n, fraction / 2n + 1n, fraction - 1n]) {
      for (const s of [0n, sign]) {
        const bits = s + exponent * fraction + payload;
        if (wide) view.setBigUint64(0, bits);
        else view.setUint32(0, Number(bits));
        // Conversion to a JS number is exact for every ordered f32 and f64.
        result.push([wide ? bits : Number(bits), wide ? view.getFloat64(0) : view.getFloat32(0)]);
      }
    }
  }
  return result;
}

const dir = process.argv[2];
const { function: name, wasm } = JSON.parse(readFileSync(join(dir, "receipt.json")));
const module = new WebAssembly.Module(expose(readFileSync(join(dir, "Module.wasm")), wasm.function_index));
const imports = {};
for (const item of WebAssembly.Module.imports(module)) {
  assert.equal(item.kind, "function");
  (imports[item.module] ??= {})[item.name] = () => assert.fail("comparison called the runtime");
}
const [op, width] = name.split("_");
const wide = width === "f64";
const compare = adapter(new WebAssembly.Instance(module, imports).exports.x, wide);
const values = inputs(wide);
for (const [a, x] of values)
  for (const [b, y] of values)
    assert.equal(compare(a, b), Number(comparisons[op](x, y)), `${name}(0x${a.toString(16)},0x${b.toString(16)})`);
console.log(`${name}: ${values.length ** 2} comparisons match`);
