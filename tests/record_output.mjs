// The record and its table are read. Only the byte buffer and its cursor change.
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
const ROW = 180, SPARE = 3;
const program = page + 512, types = page + 1024, header = page + 1200, rows = page + 4096, data = page + 40000;
// Arrays, records, enums and tuples start with an opening brace of their own.
const aggregate = new Set([5n, 8n, 9n, 13n]);
const min = -(1n << 63n), max = (1n << 63n) - 1n;
let runs = 0;
for (const kinds of [[], [5n], [...Array(24).keys()].map(BigInt), [min, -1n, 5n + (1n << 32n), 8n, max]]) {
  for (const prefix of ["", "static int g_value=", "\0{".repeat(130)]) {
    for (const id of [min, -(1n << 32n), -1n, ...kinds.map((_, i) => BigInt(i)), BigInt(kinds.length), 1n << 32n, max]) {
      // Surround the live bytes with nonzero data.
      bytes.fill(0xa5, page);
      bytes.writeUInt32LE(types, program + 20);
      bytes.fill(0, types, types + 24);
      bytes.writeUInt32LE(rows, types);
      bytes.writeUInt32LE(kinds.length, types + 4);
      kinds.forEach((kind, i) => bytes.writeBigInt64LE(kind, rows + ROW * i));
      const end = data + prefix.length, control = end + SPARE;
      bytes.write(prefix, data, "latin1");
      bytes.fill(0, header, header + 24);
      bytes.writeUInt32LE(data, header);
      bytes.writeUInt32LE(prefix.length, header + 4);
      bytes.writeUInt32LE(control, header + 8);
      bytes.writeUInt32LE(end, control);
      bytes.writeUInt32LE(data, control + 8);
      const wanted = Buffer.from(bytes);
      const text = id >= 0n && id < kinds.length && aggregate.has(kinds[Number(id)]) ? "{}" : "{0}";
      wanted.write(text, end, "latin1");
      wanted.writeUInt32LE(end + text.length, control);
      wanted.writeUInt32LE(prefix.length + text.length, header + 4);
      assert.equal(x(program, header, id), undefined);
      assert.equal(memory.buffer, bytes.buffer);
      assert(bytes.equals(wanted), `cc_zero_initializer(${kinds.length} types, ${id})`);
      assert.deepEqual([s.value, g.value, a.value], globals);
      runs++;
    }
  }
}
console.log("cc_zero_initializer", runs, "comparisons with the record unchanged");
