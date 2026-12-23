// Compare src/FlatMemory.bend, compiled to JavaScript, with this engine.
// The model's list is the last part of the engine's memory, so that both
// end at the same byte. Numbers stay below 2^48, a limit of the output.
import assert from "node:assert";
import { pathToFileURL } from "node:url";

const model = (await import(pathToFileURL(process.argv[2]))).default;
const widths = [["One", 1, 0x2d, 0x3a], ["Two", 2, 0x2f, 0x3b], ["Four", 4, 0x28, 0x36], ["Eight", 8, 0x29, 0x37]];
const body = code => [code.length + 2, 0, ...code, 0x0b];
const section = (id, bytes) => [id, bytes.length, ...bytes];
const wide = name => name === "Eight";
const functions = widths.flatMap(([name, , load, store]) => [
  { type: wide(name) ? 1 : 0, code: body([0x20, 0, load, 0, 0]) },
  { type: wide(name) ? 3 : 2, code: body([0x20, 0, 0x20, 1, store, 0, 0]) },
]);
functions.push({ type: 0, code: body([0x20, 0, 0x40, 0]) });
const module = new WebAssembly.Module(Uint8Array.from([
  0, 0x61, 0x73, 0x6d, 1, 0, 0, 0,
  ...section(1, [4, 0x60, 1, 0x7f, 1, 0x7f, 0x60, 1, 0x7f, 1, 0x7e, 0x60, 2, 0x7f, 0x7f, 0, 0x60, 2, 0x7f, 0x7e, 0]),
  ...section(3, [functions.length, ...functions.map(f => f.type)]),
  ...section(5, [1, 1, 1, 2]),
  ...section(7, [functions.length + 1, 1, 0x6d, 2, 0, ...functions.flatMap((_, i) => [1, 0x61 + i, 0, i])]),
  ...section(10, [functions.length, ...functions.flatMap(f => f.code)]),
]));

const list = xs => xs.reduceRight((tail, head) => ({ $: "Con", head, tail }), { $: "Nil" });
const array = xs => { const out = []; for (; xs.$ === "Con"; xs = xs.tail) out.push(xs.head); return out; };
let seed = 1;
const random = n => { seed = (Math.imul(seed, 48271) >>> 0) % 0x7fffffff; return seed % n; };
const attempt = run => { try { return run(); } catch (error) { assert(error instanceof WebAssembly.RuntimeError); return null; } };

let loads = 0, stores = 0, traps = 0;
for (let round = 0; round < 60; round++) {
  const { exports } = new WebAssembly.Instance(module);
  const size = random(30), start = 65536 - size;
  const window = () => new Uint8Array(exports.m.buffer, start, size);
  window().forEach((_, i, bytes) => { bytes[i] = random(256); });
  for (let turn = 0; turn < 40; turn++) {
    const [name, n] = widths[random(4)], w = { $: name }, at = random(size + 10);
    const [load, store] = [0, 1].map(k => exports[String.fromCharCode(0x61 + 2 * widths.findIndex(x => x[0] === name) + k)]);
    if (random(2)) {
      if (wide(name)) window().fill(0, at + 6, at + 8);
      const got = attempt(() => load(start + at));
      const want = model.load(w, at, list([...window()]));
      assert.equal(want.$, got === null ? "Trapped" : "Loaded");
      if (got === null) traps++;
      else assert.equal(want.value, wide(name) ? Number(got) : got >>> 0);
      loads++;
    } else {
      const x = Number(BigInt.asUintN(48, BigInt(random(0x7fffffff)) * 131071n));
      const before = list([...window()]);
      const got = attempt(() => { store(start + at, wide(name) ? BigInt(x) : x); return true; });
      const want = model.store(w, at, x, before);
      assert.equal(want.$, got === null ? "Trapped" : "Stored");
      assert.deepEqual([...window()], array(got === null ? before : want.memory));
      if (got === null) traps++;
      stores++;
    }
  }
  const old = [...window()];
  assert.equal(exports.i(1), 1);
  assert.deepEqual([...window()], old);
  assert(new Uint8Array(exports.m.buffer, 65536).every(x => x === 0));
  assert.equal(exports.i(1), -1);
  assert.equal(exports.m.buffer.byteLength, 131072);
}
assert(traps > 200 && loads > 1000 && stores > 1000);
console.log(`Compared ${loads} loads and ${stores} stores with the engine, ${traps} of them traps.`);
