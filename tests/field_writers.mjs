// Compare compiled appends through CcBody.out with the expected C text.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(0);
const [name, index, start] = [process.argv[2], Number(process.argv[3]), Number(process.argv[4])];
const changes = JSON.parse(process.argv[5]);
const min = -(1n << 63n), max = -min - 1n;

function writer(bytes) {
  const mod = new WebAssembly.Module(
    expose(expose(expose(expose(bytes, index), 0, 3, "s"), 10, 3, "l"), 11, 3, "a"));
  const imports = {};
  for (const {module, name} of WebAssembly.Module.imports(mod)) {
    (imports[module] ??= {})[name] = () => { throw Error("unexpected import " + name); };
  }
  const { x: write, memory, s, l, a } = new WebAssembly.Instance(mod, imports).exports;
  const page = memory.grow(1) * 65536;
  const sp = page + 64, record = page + 259, header = page + 513, view = page + 577, data = page + 1025;
  const mem = Buffer.from(memory.buffer), expected = Buffer.alloc(mem.length);
  s.value = sp;
  // The called number writer takes its frame from the same stack.
  l.value = sp + 128;
  assert.equal(a.value, 0);

  return ({ live = 0n, text = "", args }, prefix) => {
    const input = Buffer.from(text, "ascii"), output = Buffer.from(expect[name]({ live, text, args }), "ascii");
    const dst = data + prefix, pool = data + 2048, end = dst + output.length;
    mem.fill(0xa5, page);
    mem.writeUInt32LE(header, record);
    mem.writeBigInt64LE(live, record + 42);
    mem.fill(0, header, header + 24);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(prefix, header + 4);
    mem.writeUInt32LE(pool, header + 8);
    mem.writeUInt32LE(dst, pool);
    mem.writeUInt32LE(data, pool + 8);
    input.copy(mem, view);
    for (let i = 0; i < prefix; ++i) mem[data + i] = 17 + 53 * i;
    mem.copy(expected);
    expected.set(output, dst);
    expected.writeUInt32LE(end, pool);
    expected.writeUInt32LE(prefix + output.length, header + 4);
    const packed = BigInt(input.length) << 32n | BigInt(view);
    assert.equal(write(record, ...args.map((x) => x === "text" ? packed : x)), undefined);
    assert.equal(memory.buffer, mem.buffer);
    assert.equal(s.value, sp);
    assert.deepEqual(mem.toString("latin1", dst, end), output.toString("latin1"));
    // The contents of released frames are outside this output check.
    assert(mem.subarray(0, sp).equals(expected.subarray(0, sp)));
    assert(mem.subarray(sp + 128).equals(expected.subarray(sp + 128)));
  };
}

const expect = {
  cc_region_argument: ({ args: [slot] }) => `g_base+${slot}`,
  cc_set: ({ args: [id] }) => `g_v${id}=`,
  cc_restore: ({ live, args: [mark] }) => live <= mark ? "" :
    `g_restore_regions(g_base+${mark},${live - mark},g_watermarks+${mark});\n`,
  cc_emit_local_field_store: ({ text, args: [, object, packed, field, offset, value] }) => packed ?
    `${text}${object}.f${field}=g_v${value};\n` :
    `memcpy((unsigned char*)&${text}${object}${offset > 0n ? "+" + offset : ""},&g_v${value},sizeof g_v${value});\n`,
};

const words = [min, -101n, -1n, 0n, 1n, 9n, 10n, 99n, 100n, 12345n, max];
const cases = {
  cc_region_argument: words.map((slot) => ({ args: [slot] })),
  cc_set: words.map((id) => ({ args: [id] })),
  // Exactly the pairs whose difference is an i64, or that write nothing.
  cc_restore: words.flatMap((live) => words.filter((mark) => live <= mark || live - mark <= max)
    .map((mark) => ({ live, args: [mark] }))),
  cc_emit_local_field_store: ["", "g_v", "a".repeat(200)].flatMap((text) => [0, 1].flatMap((packed) =>
    words.map((x, i) => ({ text, args: ["text", x, packed, words[(i + 3) % 11], words[(i + 5) % 11], words[(i + 7) % 11]] })))),
};

const run = writer(raw);
for (const item of cases[name]) for (const prefix of [0, 17]) run(item, prefix);
console.log(name, "matched", 2 * cases[name].length, "appends");

// Each listed change runs and gives other output for some input.
for (const [label, offset, bytes] of changes) {
  const alternate = Buffer.from(raw);
  alternate.set(Buffer.from(bytes, "hex"), start + offset);
  const other = writer(alternate);
  assert(cases[name].some((item) => { try { other(item, 17); return false; } catch { return true; } }), label);
}
console.log("Observed", changes.length, "changed bodies");
