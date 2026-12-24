// The type table is read. Only the byte buffer and its cursor change.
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
const page = memory.grow(4) * 65536, bytes = Buffer.from(memory.buffer);
const globals = [s.value, g.value, a.value];
const ROW = 180, SPARE = 24;
const program = page + 512, types = page + 1024, header = page + 1200, rows = page + 4096, data = page + 200000;
const min = -(1n << 63n), max = (1n << 63n) - 1n;
// A Boolean is tested twice. Narrow integers are masked or sign-extended.
const wanted_code = ([kind, width, flags]) =>
  kind === 2n ? [0x45, 0x45]
  : kind !== 3n || (width !== 8n && width !== 16n) ? []
  : flags & 1n ? (width === 8n ? [0x41, 0xff, 1, 0x71] : [0x41, 0xff, 0xff, 3, 0x71])
  : [width === 8n ? 0xc0 : 0xc1];
const row = (kind, width = 8n, flags = 0n) => [kind, width, flags];
const every = [];
for (const kind of [0n, 1n, 2n, 3n, 4n, 7n, 3n + (1n << 32n), min]) {
  for (const width of [0n, 8n, 16n, 32n, 64n, 8n + (1n << 32n), -8n]) {
    for (const flags of [0n, 1n, 2n, 3n, 1n << 32n, max, min]) every.push(row(kind, width, flags));
  }
}
let runs = 0;
for (const table of [[], [row(2n)], [row(3n, 16n, 1n)], every]) {
  for (const prefix of table === every ? ["\0a"] : ["", "\0a", "~".repeat(130)]) {
    for (const id of [min, -(1n << 32n), -1n, ...table.map((_, i) => BigInt(i)), BigInt(table.length), 1n << 32n, max]) {
      // Surround the live bytes with nonzero data.
      bytes.fill(0xa5, page);
      bytes.writeUInt32LE(types, program + 20);
      bytes.fill(0, types, types + 24);
      bytes.writeUInt32LE(rows, types);
      bytes.writeUInt32LE(table.length, types + 4);
      table.forEach(([kind, width, flags], i) => {
        bytes.writeBigInt64LE(kind, rows + ROW * i);
        bytes.writeBigInt64LE(width, rows + ROW * i + 16);
        bytes.writeBigInt64LE(flags, rows + ROW * i + 40);
      });
      const end = data + prefix.length, control = end + SPARE;
      bytes.write(prefix, data, "latin1");
      bytes.fill(0, header, header + 24);
      bytes.writeUInt32LE(data, header);
      bytes.writeUInt32LE(prefix.length, header + 4);
      bytes.writeUInt32LE(control, header + 8);
      bytes.writeUInt32LE(end, control);
      bytes.writeUInt32LE(data, control + 8);
      const wanted = Buffer.from(bytes);
      const code = id >= 0n && id < table.length ? wanted_code(table[Number(id)]) : [];
      Buffer.from(code).copy(wanted, end);
      wanted.writeUInt32LE(end + code.length, control);
      wanted.writeUInt32LE(prefix.length + code.length, header + 4);
      assert.equal(x(program, header, id), undefined);
      assert.equal(memory.buffer, bytes.buffer);
      // The scratch bytes under the shadow stack are free to change.
      assert(bytes.subarray(page).equals(wanted.subarray(page)), `cg_normalize(${table.length} types, ${id})`);
      assert.deepEqual([s.value, g.value, a.value], globals);
      runs++;
    }
  }
}
console.log("cg_normalize", runs, "comparisons with the type table unchanged");
