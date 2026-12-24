// Append a name and a number with the compiled writer and compare all of memory.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(0);
const name = process.argv[2];
const [index, start] = [Number(process.argv[3]), Number(process.argv[4])];
const changes = JSON.parse(process.argv[5]);
const min = -(1n << 63n), max = -min - 1n;
const wanted = {
  cc_id: (text, x) => text + x,
  cc_type: (text, x) => "g_t" + x,
  cc_undef: (text, x) => "#undef " + text + x + "\n",
  // The type's number is taken from the other end, so swapped numbers show.
  cc_fixed: (text, x, zero) => "GFixed g_fixed_" + text + x +
    " __attribute__((cleanup(g_fixed_release)))=g_fixed_begin(sizeof(g_t" + ~x + ")," + zero +
    ");\n#define " + text + x + " (*(g_t" + ~x + "*)g_fixed_" + text + x + ".data)\n",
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
  const sp = page + 64, header = page + 257, text = page + 385, data = page + 1025;
  const mem = Buffer.from(memory.buffer), expected = Buffer.alloc(mem.length);
  s.value = sp;
  l.value = sp + 72;
  assert.equal(a.value, 0);

  return (label, value, prefix, zero) => {
    const bytes = Buffer.from(wanted(label, value, zero), "latin1");
    const dst = data + prefix, pool = dst + 3 * label.length + 512, end = dst + bytes.length;
    mem.fill(0xa5, page);
    // Bytes after the name differ from the free ones, so extra copies show.
    mem.fill(0x3c, text, data);
    mem.write(label, text, "latin1");
    mem.fill(0, header, header + 24);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(prefix, header + 4);
    mem.writeUInt32LE(pool, header + 8);
    mem.writeUInt32LE(dst, pool);
    mem.writeUInt32LE(data, pool + 8);
    for (let i = 0; i < prefix; ++i) mem[data + i] = 17 + 53 * i;
    mem.copy(expected);
    expected.set(bytes, dst);
    expected.writeUInt32LE(end, pool);
    expected.writeUInt32LE(end - data, header + 4);
    const view = BigInt(text) | BigInt(label.length) << 32n;
    assert.equal(name === "cc_type" ? write(header, value)
      : name === "cc_fixed" ? write(header, ~value, view, value, zero) : write(header, view, value), undefined);
    assert.equal(memory.buffer, mem.buffer);
    assert.equal(s.value, sp);
    // The contents of the released frame are outside this output check.
    assert(mem.subarray(0, sp).equals(expected.subarray(0, sp)));
    assert(mem.subarray(sp + 72).equals(expected.subarray(sp + 72)));
  };
}

const cases = [];
for (const value of [min, min + 1n, -10n, -1n, 0n, 9n, 10n, 4096n, max]) {
  for (const label of name === "cc_type" ? [""] : ["", "f", "GOOSE_LOCAL_", "x\u00ff".repeat(100)]) {
    for (const prefix of [0, 17]) {
      for (const zero of name === "cc_fixed" ? [0, 1] : [0]) cases.push([label, value, prefix, zero]);
    }
  }
}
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
