// Run record_diagnostic from the compiler module and compare the complete
// memory with the source rule. Only the export table changes.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const original = readFileSync(process.argv[2]);
const {index, start, changes} = JSON.parse(readFileSync(0));
const stride = 64, sourceSize = 65;
const text = Buffer.from("ab\ncd\n\nefg\nh");
const bytes = Buffer.from("same text same texu other");
const sources = [0, 3, 7];
const row = (source, start, at, size, tag) => [source, start, start + 1, tag, tag + 1, at, size, tag + 2].map(BigInt);

function load(module) {
  const wasm = new WebAssembly.Module(expose(expose(expose(module, 11, 3, "a"), 0, 3, "s"), index));
  const imports = {};
  for (const dep of WebAssembly.Module.imports(wasm)) {
    (imports[dep.module] ??= {})[dep.name] = () => { throw Error("import " + dep.name); };
  }
  return new WebAssembly.Instance(wasm, imports).exports;
}

// The source rule on arrays. It returns null for an abort.
function rule({table, spare, slots}, [source, start, end, message, severity]) {
  for (const d of table) {
    if (d[0] !== source || d[1] !== start) continue;
    const from = d[5], to = BigInt.asIntN(64, d[5] + d[6]);
    if (from < 0n || to < from || to > bytes.length) return null;
    if (bytes.subarray(Number(from), Number(to)).equals(message)) return {added: Buffer.alloc(0), rows: []};
  }
  let line = 1n, column = 1n;
  if (source >= 0n && source < sources.length) {
    for (let i = BigInt(sources[Number(source)]); i < start; i++) {
      if (i < 0n || i >= text.length) return null;
      if (text[Number(i)] === 10) {
        line++;
        column = 1n;
      } else column++;
    }
  }
  if (message.length > spare || slots === 0) return null;
  return {added: message, rows: [[source, start, end, line, column, BigInt(bytes.length), BigInt(message.length), severity]]};
}

function run(api, page, test, args) {
  const [source, start, end, message, severity] = args;
  const memory = Buffer.from(api.memory.buffer, page, 65536);
  memory.fill(0x56);
  const program = 64, headers = 256, regions = 4096;

  // A growing table: a header, its bytes and the descriptor behind them.
  function table(i, content, spare, next = Buffer.alloc(0)) {
    const header = headers + 32 * i, data = regions + 4096 * i, end = data + content.length + spare;
    content.copy(memory, data);
    // Data behind the last entry must not be read.
    next.subarray(0, spare).copy(memory, data + content.length);
    [page + data, 0, page + end].forEach((v, j) => memory.writeUInt32LE(v, header + 4 * j));
    memory.writeUInt32LE(0, header + 20);
    [page + data + content.length, 0, page + data].forEach((v, j) => memory.writeUInt32LE(v, end + 4 * j));
    return {header, data, end, count: n => memory.writeUInt32LE(n, header + 4)};
  }
  const packed = rows => Buffer.concat(rows.map(r => Buffer.from(BigInt64Array.from(r).buffer)));
  const files = Buffer.alloc(sources.length * sourceSize, 0x33);
  sources.forEach((at, i) => files.writeBigInt64LE(BigInt(at), i * sourceSize + 16));
  const decoy = packed([[source, start, 0n, 0n, 0n, 0n, 0n, 0n]]);
  const tables = [table(0, text, 0), table(1, bytes, test.spare, Buffer.from("!!!!")), table(2, files, 0),
                  table(3, packed(test.table), test.slots * stride, decoy)];
  [text.length, bytes.length, sources.length, test.table.length].forEach((n, i) => tables[i].count(n));
  tables.slice(0, 3).forEach((t, i) => memory.writeUInt32LE(page + t.header, program + 4 * i));
  const argument = 60000;
  message.copy(memory, argument);

  const expected = rule(test, args);
  const want = Buffer.from(memory);
  if (expected) {
    const append = (t, data, count) => {
      if (!data.length) return;
      const top = want.readUInt32LE(t.end) - page;
      data.copy(want, top);
      want.writeUInt32LE(page + top + data.length, t.end);
      want.writeUInt32LE(count, t.header + 4);
    };
    append(tables[1], expected.added, bytes.length + expected.added.length);
    append(tables[3], packed(expected.rows), test.table.length + 1);
  }
  const frame = api.s.value;
  const call = () => api.x(page + program, page + tables[3].header, source, start, end,
                           BigInt(page + argument) | BigInt(message.length) << 32n, severity);
  if (expected === null) {
    assert.throws(call, /import abort|unreachable/);
    api.s.value = frame;
    return "aborted";
  }
  call();
  assert.equal(api.s.value, frame, "stack pointer");
  assert.equal(api.a.value, 0, "alias list");
  assert(want.equals(memory), "memory");
  return expected.rows.length ? "added" : "kept";
}

const tables = [
  [],
  [row(1, 5, 0, 9, 11)],
  [row(0, 5, 0, 9, 21), row(1, 5, 10, 9, 31), row(1, 5, 0, 4, 41), row(1, 5, 20, 5, 51), row(2, 12, 7, 0, 61)],
  [row(1, 5, 20, 6, 71)],
  [row(1, 5, 9, -1, 81), row(0, 0, 0, 1, 91)],
];

function checkAll(module) {
  const api = load(module);
  const page = api.memory.grow(1) * 65536;
  const seen = {added: 0, kept: 0, aborted: 0};
  const min = -(1n << 63n), max = (1n << 63n) - 1n;
  const positions = [[0n, 0n], [0n, 5n], [0n, 12n], [0n, 13n], [1n, 5n], [1n, 3n], [1n, 2n], [2n, 12n],
                     [3n, 5n], [-1n, 5n], [min, 0n], [max, 9n], [1n << 32n, 7n]];
  for (const rows of tables) {
    for (const [source, start] of positions) {
      for (const message of ["", "s", "same", "same text", "same texu", "sbme text", "other", "same text and more"]) {
        const sent = Buffer.from(message);
        const room = [[sent.length, 1], [sent.length + 7, 3]];
        if (sent.length) room.push([sent.length - 1, 1]);
        if (sent.length === 4) room.push([4, 0]);
        for (const [spare, slots] of room) {
          seen[run(api, page, {table: rows, spare, slots}, [source, start, 99n, sent, -2n])]++;
        }
      }
    }
  }
  return seen;
}

const {added, kept, aborted} = checkAll(original);
assert(added && kept && aborted);
console.log(`record_diagnostic runtime: ${added} calls added a row, ${kept} kept the table and ${aborted} aborted`);
for (const [label, position, value] of changes) {
  const changed = Buffer.from(original);
  assert.notEqual(changed[start + position], value);
  changed[start + position] = value;
  assert(WebAssembly.validate(changed), label);
  assert.throws(() => checkAll(changed), undefined, label);
}
console.log("record_diagnostic runtime: observed", changes.length, "changed bodies");
