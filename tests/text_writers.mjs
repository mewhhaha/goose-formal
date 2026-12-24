// Append several texts and numbers with the compiled writer and compare all of memory.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(0);
const name = process.argv[2];
const [index, start] = [Number(process.argv[3]), Number(process.argv[4])];
const changes = JSON.parse(process.argv[5]);
const min = -(1n << 63n), max = -min - 1n;
const numbers = [min, min + 1n, -10n, -1n, 0n, 9n, 10n, 4096n, max];
const words = ["", "f", "(a, b)", "x\u00ff".repeat(60)];

// Each argument is a number, a text, or the record with its table of rows.
// The expected text is written without any part of the model.
const TABLES = {
  cc_relative_origin: { field: 20, stride: 180, column: 104 },
  cc_alias_symbol: { field: 48, stride: 112, column: 8 },
};
const calls = {
  *driver_link_flags() {
    yield [[1, 0], " -lm"];
    yield [[1, 1], " -lm"];
    yield [[0, 1], " -lm -lpthread"];
    yield [[0, 0], " -lm -ldl -pthread"];
  },
  *driver_opt_flag() {
    for (const level of [...numbers, 1n, 2n, 3n, 1n << 32n]) yield [[level], level === 0n ? " -O0" : level === 1n ? " -O1" : " -O2"];
  },
  *diag_append_did_you_mean() {
    for (const word of words) yield [[word], "; did you mean `" + word + "`?"];
  },
  *cc_emit_indirect_wrap() {
    for (const id of numbers) {
      for (const [i, prefix] of words.entries()) {
        const params = words[(i + 1) % 4], args = words[(i + 2) % 4];
        yield [[prefix, id, params, args], `#define ${prefix}${id}${params} ${prefix}value_${id}${args}\n`];
      }
    }
  },
  *cc_relative_origin() {
    for (const row of numbers.keys()) {
      const pool = numbers[row];
      yield [[numbers, BigInt(row)], pool < 0n ? "0" : `g_pool_origin_${pool}()`];
    }
  },
  *cc_alias_symbol() {
    for (const row of numbers.keys()) {
      for (const target of numbers) {
        yield [[numbers, BigInt(row), target], `#undef g_s${row}\n#define g_s${row} (*(g_t${numbers[row]}*)g_address(g_v${target}))\n`];
      }
    }
  },
}[name];

function writer(bytes) {
  const mod = new WebAssembly.Module(
    expose(expose(expose(expose(bytes, index), 0, 3, "s"), 10, 3, "l"), 11, 3, "a"));
  const imports = {};
  for (const {module, name} of WebAssembly.Module.imports(mod)) {
    (imports[module] ??= {})[name] = () => { throw Error("unexpected import " + name); };
  }
  const { x: write, memory, s, l, a } = new WebAssembly.Instance(mod, imports).exports;
  const page = memory.grow(1) * 65536;
  const sp = page + 64, header = page + 256, program = page + 512, types = page + 1024;
  const rows = page + 2048, text = page + 8192, data = page + 16384;
  const mem = Buffer.from(memory.buffer), expected = Buffer.alloc(mem.length);
  s.value = sp;
  l.value = sp + 72;
  assert.equal(a.value, 0);

  return ([args, wanted], prefix) => {
    const bytes = Buffer.from(wanted, "latin1");
    const dst = data + prefix, pool = dst + bytes.length + 96, end = dst + bytes.length;
    mem.fill(0xa5, page);
    mem.fill(0, header, header + 24);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(prefix, header + 4);
    mem.writeUInt32LE(pool, header + 8);
    mem.writeUInt32LE(dst, pool);
    mem.writeUInt32LE(data, pool + 8);
    for (let i = 0; i < prefix; ++i) mem[data + i] = 17 + 53 * i;
    let next = text;
    const passed = args.map(arg => {
      if (typeof arg === "string") {
        // Free bytes stand between the texts, so extra copies show.
        const at = next;
        mem.write(arg, at, "latin1");
        next += arg.length + 32;
        return BigInt(at) | BigInt(arg.length) << 32n;
      }
      if (!Array.isArray(arg)) return arg;
      const { field, stride, column } = TABLES[name];
      mem.writeUInt32LE(types, program + field);
      mem.fill(0, types, types + 24);
      mem.writeUInt32LE(rows, types);
      mem.writeUInt32LE(arg.length, types + 4);
      arg.forEach((cell, i) => mem.writeBigInt64LE(cell, rows + stride * i + column));
      return program;
    });
    passed.splice(Array.isArray(args[0]) ? 1 : 0, 0, header);
    mem.copy(expected);
    expected.set(bytes, dst);
    expected.writeUInt32LE(end, pool);
    expected.writeUInt32LE(end - data, header + 4);
    assert.equal(write(...passed), undefined);
    assert.equal(memory.buffer, mem.buffer);
    assert.equal(s.value, sp);
    // The contents of the released frame are outside this output check.
    assert(mem.subarray(0, sp).equals(expected.subarray(0, sp)));
    assert(mem.subarray(sp + 72).equals(expected.subarray(sp + 72)));
  };
}

const cases = [...calls()].flatMap(call => [0, 17].map(prefix => [call, prefix]));
const run = writer(raw);
for (const item of cases) run(...item);
console.log(name, "matched", cases.length, "appends");

for (const [label, offset, bytes] of changes) {
  const alternate = Buffer.from(raw);
  alternate.set(Buffer.from(bytes, "hex"), start + offset);
  const other = writer(alternate);
  assert(cases.some((item) => { try { other(...item); return false; } catch { return true; } }), label);
}
console.log("Observed", changes.length, "changed bodies");
