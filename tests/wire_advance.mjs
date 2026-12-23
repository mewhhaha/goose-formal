// Compare the actual optimized caller and the same four direct calls
// with an independent byte and event oracle. No allocator growth here.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {expose} from "./expose.mjs";

let raw = readFileSync(0);
for (const [i, key] of [[2159,"x"], [1893,"r"], [1898,"c"], [1899,"o"], [1894,"w"]]) {
  raw = expose(raw, i, 0, key);
}
for (const [i, key] of [[0,"s"], [1,"g"], [10,"l"], [11,"a"]]) raw = expose(raw, i, 3, key);
const module = new WebAssembly.Module(raw), imports = {};
for (const {module: mod, name} of WebAssembly.Module.imports(module)) {
  (imports[mod] ??= {})[name] = () => { throw Error("unexpected host call " + name); };
}
const {x,r,c,o,w,memory,s,g,l,a} = new WebAssembly.Instance(module, imports).exports;
const base = memory.grow(1) * 65536;
const f = base + 31, events = base + 1024, code = base + 1072, other = base + 1120;
const top = base + 60000, mem = Buffer.from(memory.buffer);
s.value = top;
l.value = top + 56;
const global = g.value;
assert.equal(a.value, 0);

// The one-byte positive slots here deliberately include 127, the last
// one-byte unsigned LEB. The signed constants can require more bytes.
function signed(x) {
  const bytes = [];
  for (;;) {
    const digit = Number(x & 127n);
    x >>= 7n;
    if (x === (digit & 64 ? -1n : 0n)) return [...bytes, digit];
    bytes.push(digit | 128);
  }
}

function array(header, start, prior, stride, capacity) {
  const end = start + prior.length, pool = end + capacity;
  mem.fill(0, header, header + 24);
  mem.writeUInt32LE(start, header);
  mem.writeUInt32LE(prior.length / stride, header + 4);
  mem.writeUInt32LE(pool, header + 8);
  mem.fill(0, pool, pool + 16);
  mem.writeUInt32LE(end, pool);
  mem.writeUInt32LE(start, pool + 8);
  mem.set(prior, start);
  return (wanted, bytes) => {
    assert(bytes.length <= capacity);
    wanted.set(bytes, end);
    wanted.writeUInt32LE((prior.length + bytes.length) / stride, header + 4);
    wanted.writeUInt32LE(end + bytes.length, pool);
  };
}

function check(wide, enabled, slot, amount) {
  mem.fill(0xb7, base);
  mem[23118] = Number(wide);
  mem.writeUInt32LE(events, f);
  mem[f+4] = Number(enabled);
  mem.writeUInt32LE(code, f+5);
  mem.writeBigInt64LE(5n, f+115);
  const event = array(events, base+4097, [0,0,0,0,5,0,0,0,32], 9, 18);
  const write = array(code, base+8195, [32,5], 1, 34);
  array(other, base+16389, [19], 1, 34);
  const before = Buffer.from(mem), wanted = Buffer.from(mem);
  const cursor = BigInt(slot);
  const bytes = [32,slot,wide ? 66 : 65,...signed(BigInt.asIntN(wide ? 64 : 32, amount)),wide ? 124 : 106];
  if (enabled && slot >= 5) {
    event(wanted, [2,0,0,0,slot,0,0,0,32, 2+bytes.length,0,0,0,slot,0,0,0,33]);
  }
  write(wanted, [...bytes,33,slot]);
  function run(call) {
    before.copy(mem);
    call();
    assert.equal(s.value, top);
    assert.equal(l.value, top+56);
    assert.equal(g.value, global);
    assert.equal(a.value, 0);
    assert.equal(memory.buffer, mem.buffer);
    // Only the dead scratch reservation may have different contents.
    assert(mem.subarray(0,top).equals(wanted.subarray(0,top)) &&
           mem.subarray(top+56).equals(wanted.subarray(top+56)),
           `memory mismatch wide=${wide} record=${enabled} slot=${slot} amount=${amount}`);
  }
  run(() => x(f,cursor,amount));
  run(() => { r(f,cursor); c(code,amount); o(code,106n); w(f,cursor); });
  if (slot === 7 && amount === 64n) {
    // Same typed calls on disjoint buffers or in the wrong order.
    assert.throws(() => run(() => { r(f,cursor); c(other,amount); o(code,106n); w(f,cursor); }),
                  /memory mismatch/);
    assert.throws(() => run(() => { r(f,cursor); o(code,106n); c(code,amount); w(f,cursor); }),
                  /memory mismatch/);
    assert.throws(() => run(() => { w(f,cursor); c(code,amount); o(code,106n); r(f,cursor); }),
                  /memory mismatch/);
  }
}

let cases = 0;
for (const wide of [false,true]) for (const enabled of [false,true]) {
  for (const slot of [4,5,7,127]) for (const amount of [0n,64n,-65n,4294967297n]) {
    check(wide,enabled,slot,amount);
    cases++;
  }
}
console.log(cases, "caller and direct comparisons, 12 rejected destination and ordering changes");
