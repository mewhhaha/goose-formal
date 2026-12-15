// Exercise the actual growth bodies. Allocate fresh pages so that scratch
// and sentinel bytes cannot overlap the module's static initializers.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { expose } from "./expose.mjs";

const path = process.argv[2];
const report = JSON.parse(readFileSync(path));
let code = readFileSync(join(dirname(path), "Module.wasm"));
assert.equal(createHash("sha256").update(code).digest("hex"), report.wasm_sha256);
const loops = report.wasm.growth;
assert.equal(loops.length, 21);
assert.equal(loops.filter(x => x.record).length, 14);
for (const [i, loop] of loops.entries()) {
  code = expose(code, loop.function_index, 0, String.fromCharCode(65 + i));
}
for (const [i, name] of [[0, "s"], [10, "l"], [11, "a"]]) code = expose(code, i, 3, name);
const module = new WebAssembly.Module(code);
const imports = {};
for (const dep of WebAssembly.Module.imports(module)) {
  (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
const start = api.memory.grow(1) * 65536;
const memory = Buffer.from(api.memory.buffer);
const frame = start + 60000;
api.s.value = frame;
api.l.value = frame + 4096;
assert.equal(api.a.value, 0);

let checks = 0;
for (const [i, loop] of loops.entries()) {
  const grow = api[String.fromCharCode(65 + i)];
  const payload = Buffer.from(loop.source, "hex");
  for (const [used, target] of [[0, 0n], [3, -(1n << 63n)], [4, -1n], [2, 1n],
                                [5, 5n], [0, 1n], [7, 10n], [1, 258n]]) {
    for (const spare of [0, 23]) {
      const length = Math.max(used, Number(target));
      const base = start + 257;
      const cursor = base + used * payload.length;
      const next = base + length * payload.length;
      const pool = next + spare;
      const header = start + (spare ? 3 : 50003);
      memory.fill(0xa5, start);
      memory.fill(0, header, header + 24);
      memory.writeUInt32LE(base, header);
      memory.writeUInt32LE(used, header + 4);
      memory.writeUInt32LE(pool, header + 8);
      memory.writeUInt32LE(cursor, pool);
      memory.writeUInt32LE(base, pool + 8);
      for (let j = base; j < cursor; j++) memory[j] = 37 * j + 1;
      const expected = Buffer.from(memory.subarray(start));
      for (let j = cursor; j < next; j += payload.length) expected.set(payload, j - start);
      expected.writeUInt32LE(next, pool - start);
      expected.writeUInt32LE(length, header + 4 - start);

      assert.equal(grow(header, target), undefined);
      assert.equal(api.s.value, frame);
      assert.equal(api.a.value, 0);
      assert.equal(api.memory.buffer, memory.buffer);
      // A record constructor may overwrite its scratch frame.
      if (next > cursor && loop.frame)
        expected.set(memory.subarray(frame, frame + loop.frame), frame - start);
      assert.ok(memory.subarray(start).equals(expected), loop.name + " request " + target);
      checks++;
    }
  }
}
console.log("Passed " + checks + " reserved growth calls across " + loops.length + " Wasm bodies.");

// Observe the state at goose.abort, before any host recovery or cleanup.
// Discard each failed instance. Its stack frame can still be active.
let failed = 0;
for (const [i, loop] of loops.entries()) {
  const payload = Buffer.from(loop.source, "hex");
  const width = payload.length;
  for (const slots of [0, 3]) {
    for (const tail of new Set([0, width - 1])) {
      const stop = new Error("region exhausted");
      let args;
      const host = { ...imports, goose: { ...imports.goose, abort(...values) {
        args = values;
        throw stop;
      } } };
      const instance = new WebAssembly.Instance(module, host).exports;
      const start = instance.memory.grow(1) * 65536;
      const memory = Buffer.from(instance.memory.buffer);
      const frame = start + 60000;
      instance.s.value = frame;
      instance.l.value = frame + 4096;
      const header = start + 3;
      const base = start + 257;
      const cursor = base + 2 * width;
      const end = cursor + slots * width;
      const pool = end + tail;
      memory.fill(0xa5, start);
      memory.fill(0, header, header + 24);
      memory.writeUInt32LE(base, header);
      memory.writeUInt32LE(2, header + 4);
      memory.writeUInt32LE(pool, header + 8);
      memory.writeUInt32LE(cursor, pool);
      memory.writeUInt32LE(base, pool + 8);
      const expected = Buffer.from(memory.subarray(start));
      for (let j = cursor; j < end; j += width) expected.set(payload, j - start);
      expected.writeUInt32LE(end, pool - start);
      expected.writeUInt32LE(2 + slots, header + 4 - start);

      const grow = instance[String.fromCharCode(65 + i)];
      assert.throws(() => grow(header, BigInt(3 + slots)), err => err === stop);
      assert.deepEqual(args, [loop.exhaustion.message.address, 21, loop.exhaustion.line]);
      assert.equal(memory.toString("utf8", args[0], args[0] + args[1]), "data region exhausted");
      assert.equal(instance.memory.buffer, memory.buffer);
      assert.equal(instance.s.value, frame + loop.frame);
      expected.set(memory.subarray(frame, frame + loop.frame), frame - start);
      assert.ok(memory.subarray(start).equals(expected), loop.name + " allocation failure");
      failed++;
    }
  }
}
console.log("Passed " + failed + " pool exhaustion checks across " + loops.length + " Wasm bodies.");
