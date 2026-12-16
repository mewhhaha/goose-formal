// Exercise the real optimized functions with an ordinary reserved node
// array. Only the private scratch frame may change outside the model.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const original = readFileSync(process.argv[2]);
const targets = JSON.parse(process.argv[3]);

function compile(code, index) {
  code = expose(code, index);
  code = expose(code, 0, 3, "s");
  return new WebAssembly.Module(expose(code, 10, 3, "l"));
}

function exercise(module, used, room, growStack = false) {
  const stop = new Error("region exhausted");
  const imports = {};
  for (const {module: namespace, name} of WebAssembly.Module.imports(module)) {
    (imports[namespace] ??= {})[name] = () => { throw Error(name); };
  }
  let reason;
  imports.goose.abort = (address, length) => {
    reason = Buffer.from(api.memory.buffer, address, length).toString();
    throw stop;
  };
  const api = new WebAssembly.Instance(module, imports).exports;
  const start = api.memory.grow(1) * 65536;
  const frame = start + (growStack ? 65536 : 60000);
  api.s.value = frame;
  api.l.value = frame + 4096;

  const page = Buffer.from(api.memory.buffer, start, 65536);
  const header = 512, base = 1024, cursor = base + 64 * used, pool = cursor + room;
  // Program.nodes is a reference in the fifth pointer-sized field.
  page.writeUInt32LE(start + header, 16);
  page.writeUInt32LE(start + base, header);
  page.writeUInt32LE(used, header + 4);
  page.writeUInt32LE(start + pool, header + 8);
  page.writeUInt32LE(start + cursor, pool);
  page.writeUInt32LE(start + base, pool + 8);
  for (let i = base; i < pool; ++i) page[i] = (i * 13 + 19) & 255;
  const expected = Buffer.from(page);
  const kind = 37n, token = 101n;
  const call = () => api.x(start, kind, token);
  if (room < 64) {
    assert.throws(call, error => error === stop);
    assert.equal(reason, "data region exhausted");
  } else {
    assert.equal(call(), BigInt(used), "saved index");
    assert.equal(api.s.value, frame);
    expected.writeUInt32LE(used + 1, header + 4);
    expected.writeUInt32LE(start + cursor + 64, pool);
    // Node.integer and flags default to zero. Ten trailing i32 fields
    // default to -1. Check the entire row, including those defaults.
    expected.fill(0, cursor, cursor + 16);
    expected.writeInt32LE(Number(kind), cursor + 16);
    expected.writeInt32LE(Number(token), cursor + 20);
    expected.fill(255, cursor + 24, cursor + 64);
  }
  const after = Buffer.from(api.memory.buffer, start, 65536);
  if (growStack) assert.ok(api.memory.buffer.byteLength > start + 65536);
  else expected.set(after.subarray(frame - start, frame - start + 64), frame - start);
  assert.ok(after.equals(expected), "node array or surrounding memory differs");
}

for (const [name, {index, start, end}] of Object.entries(targets)) {
  const module = compile(original, index);
  for (const used of [0, 3]) {
    for (const room of [0, 63, 64, 256]) exercise(module, used, room);
  }
  exercise(module, 3, 64, true);

  // Compile each edited body before checking for the expected failure.
  function reject(changes, reason) {
    const changed = Buffer.from(original);
    const body = changed.subarray(start, end);
    for (const [before, after] of changes) {
      const pattern = Buffer.from(before, "hex");
      const replacement = Buffer.from(after, "hex");
      assert.equal(pattern.length, replacement.length);
      const pos = body.indexOf(pattern);
      assert.ok(pos >= 0 && pos === body.lastIndexOf(pattern), "unexpected " + name + " code");
      body.set(replacement, pos);
    }
    const mutant = compile(changed, index);
    assert.throws(() => exercise(mutant, 3, 64), reason);
  }
  // Return the new i32 length in local 9 instead of the saved i64 in local 4.
  reject([["200421030c00", "2009ad210301"]], /saved index/);
  // Use cursor - 64 as the copy destination, overwriting the previous row.
  reject([["200b41c00010fd17", "200b41c0006b0101"]], /node array or surrounding memory differs/);
  // Exchange kind and token in the record initializer.
  reject([["41106a21092001a7", "41106a21092002a7"],
          ["41146a21092002a7", "41146a21092001a7"]], /node array or surrounding memory differs/);
  console.log(name + " passed 9 runtime cases and rejected 3 incorrect Wasm bodies.");
}
