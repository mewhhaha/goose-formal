// The ordinary writer may overwrite an initialization error. In addition
// to running the complete body, observe its prefix at two instruction
// boundaries by returning through the existing outer block and epilogue.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(process.argv[2]);
const start = Number(process.argv[3]);
const edits = JSON.parse(process.argv[4]);

function observe(bytes, name, stop) {
  const input = Buffer.from(bytes);
  if (stop) {
    const at = start + stop;
    // Only the shortened loop changes the first i64.const 20 to 19.
    assert.equal(input.readUInt16BE(at), stop === 320 && name === "count" ? 0x4213 : 0x4214);
    input.writeUInt16BE(0x0c00, at); // br 0 after the observed prefix
    assert(input.subarray(0, at).equals(bytes.subarray(0, at)));
  }
  const mod = new WebAssembly.Module(
    expose(expose(expose(expose(input, 2582), 0, 3, "s"), 10, 3, "l"), 11, 3, "a"));
  const imports = {};
  for (const {module, name} of WebAssembly.Module.imports(mod)) {
    (imports[module] ??= {})[name] = () => { throw Error("unexpected import " + name); };
  }
  const { x, s, l, a, memory } = new WebAssembly.Instance(mod, imports).exports;
  const page = memory.grow(1) * 65536;
  const sp = page + 64, h = page + 257, data = page + 513, pool = data + 20;
  s.value = sp;
  l.value = sp + 40;
  const mem = Buffer.from(memory.buffer);
  mem.fill(0xa5, page);
  mem.fill(0, h, h + 24);
  mem.writeUInt32LE(data, h);
  mem.writeUInt32LE(pool, h + 8);
  mem.writeUInt32LE(data, pool);
  mem.writeUInt32LE(data, pool + 8);
  const expected = Buffer.from(mem);
  if (stop === 320) {
    expected.fill(0, sp + 20, sp + (name === "fill" ? 39 : 40));
  } else {
    // A count of 19 leaves the last byte zero from the preceding fill.
    expected.fill(name === "setup" || name === "operand" ? 1 : 0, sp, sp + 40);
    if (name === "copy") expected.fill(0xa5, sp + 16, sp + 20);
    if (!stop) {
      expected.write("10", sp + 18);
      expected.write("10", data);
      expected.writeUInt32LE(2, h + 4);
      expected.writeUInt32LE(data + 2, pool);
    }
  }
  assert.equal(a.value, 0);
  assert.equal(x(h, 10n), undefined);
  assert.equal(a.value, 0);
  assert.equal(s.value, sp);
  assert.equal(l.value, sp + 40);
  assert.equal(memory.buffer, mem.buffer);
  assert(mem.equals(expected), `${name} at ${stop || "return"}`);
}

for (const [name, edit] of Object.entries({original: null, ...edits})) {
  const bytes = Buffer.from(raw);
  if (edit) bytes.set(edit[1], start + edit[0]);
  for (const stop of [320, 440, 0]) observe(bytes, name, stop);
}
console.log("Node matched all", 3 * (1 + Object.keys(edits).length),
            "memory images after fill, after copy and on complete return");
