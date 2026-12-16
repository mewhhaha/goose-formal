// Use exact dyadic distances. Converting i64 via Number before rounding
// to f32 would introduce a second rounding at carefully chosen midpoints.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const module = new WebAssembly.Module(readFileSync(process.argv[2]));
const imports = {};
for (const dep of WebAssembly.Module.imports(module)) {
  (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
let checks = 0;
function check(name, input, expected) {
  assert.equal(api[name](input), expected, name + " at " + input);
  checks++;
}

function nearest(n, drop) {
  if (drop <= 0) return n;
  const unit = 1n << BigInt(drop);
  const a = n / unit, r = n % unit;
  return r < unit-r || (r === unit-r && !(a & 1n)) ? a : a+1n;
}

for (const [precision, kind] of [[24, "single"], [53, "double"]]) {
  const values = new Set([0n, 1n, (1n<<63n)-1n, 1n<<63n, (1n<<64n)-1n]);
  for (let bits = precision+1; bits <= 64; bits++) {
    const unit = 1n << BigInt(bits-precision);
    const base = 1n << BigInt(bits-1);
    for (const q of [base, base+unit, 2n*base-unit]) {
      for (const d of [-1n, 0n, 1n]) values.add(q+unit/2n+d);
    }
  }
  for (const n of values) {
    if (n >= (1n<<64n)) continue;
    const drop = Math.max(0, n.toString(2).length-precision);
    const value = Number(nearest(n, drop)) * 2**drop;
    check("unsigned_"+kind, BigInt.asIntN(64, n), value);
    if (n < (1n<<63n)) check("signed_"+kind, n, value);
    if (n > 0n && n <= (1n<<63n)) check("signed_"+kind, -n, -value);
  }
}

// Decode binary64 as an integer times 2^scale. Select a binary32
// step no smaller than 2^-149 and handle carry into infinity.
const raw = Buffer.alloc(8);
function narrow(x) {
  if (!Number.isFinite(x) || !x) return x;
  raw.writeDoubleLE(Math.abs(x));
  const bits = raw.readBigUInt64LE();
  const e = Number(bits >> 52n);
  const m = (bits & ((1n<<52n)-1n)) + (e ? 1n<<52n : 0n);
  const scale = (e || 1)-1023-52;
  const step = Math.max(-149, scale+29);
  const y = Number(nearest(m, step-scale)) * 2**step;
  return Math.sign(x) * (y >= 2**128 ? Infinity : y);
}

const inputs = [0, NaN, Infinity, Number.MAX_VALUE, Number.MIN_VALUE, 2**-150, 3*2**-150];
for (let exponent = -126; exponent <= 127; exponent++) {
  for (const low of [0, 1, 2**23-1]) {
    const midpoint = (2**23+low+0.5) * 2**(exponent-23);
    for (const d of [-1, 0, 1]) inputs.push(midpoint + d * 2**(exponent-52));
  }
}
for (const x of inputs) {
  for (const v of [x, -x]) {
    const y = narrow(v);
    check("narrow", v, y);
    check("demote", v, y);
    check("promote", y, y);
  }
}
console.log("Passed", checks, "floating conversion checks.");
