// A growing byte array is passed as the address of its 24-byte header.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

let code = expose(readFileSync(process.argv[2]), Number(process.argv[3]));
for (const [slot, name] of [[0, "s"], [1, "g"], [11, "a"]]) code = expose(code, slot, 3, name);
const module = new WebAssembly.Module(code), imports = {};
for (const dep of WebAssembly.Module.imports(module)) {
  (imports[dep.module] ??= {})[dep.name] = () => { throw Error("unexpected host call " + dep.name); };
}
const {x, memory, s, g, a} = new WebAssembly.Instance(module, imports).exports;
const page = memory.grow(1) * 65536, bytes = Buffer.from(memory.buffer);
const globals = [s.value, g.value, a.value];
const min = -(1n << 63n), max = (1n << 63n) - 1n;
let runs = 0;
for (const marks of [[], [0], [1], [0, 1, 0, 255, 128], Array.from({length: 300}, (_, i) => i % 3)]) {
  for (const header of [page + 64, page + 1032]) {
    // Surround the live bytes and the header with nonzero data.
    bytes.fill(0xa5, page);
    const data = page + 4099;
    bytes.set(marks, data);
    bytes.fill(0, header, header + 24);
    bytes.writeUInt32LE(data, header);
    bytes.writeUInt32LE(marks.length, header + 4);
    bytes.writeUInt32LE(marks.length + 7, header + 8);
    const before = Buffer.from(bytes);
    const n = BigInt(marks.length);
    for (const set of [min, -(1n << 32n), -1n, 0n, 1n, 2n, 3n, 4n, n - 1n, n, n + 1n, (1n << 32n) + 1n, max]) {
      const wanted = set <= 0n || (set < n && marks[Number(set)] !== 0);
      assert.equal(x(header, set), Number(wanted), `life_set_kept(${marks.length} marks, ${set})`);
      runs++;
    }
    assert.equal(memory.buffer, bytes.buffer);
    assert(bytes.equals(before));
    assert.deepEqual([s.value, g.value, a.value], globals);
  }
}
console.log("life_set_kept", runs, "read-only comparisons");
