import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

// Use exactly the verified bytes supplied by the driver. Add test exports only.
const raw = readFileSync(0);
let bytes = expose(expose(expose(raw, 2067), 1901, 0, "y"), 2505, 0, "z");
for (const [index, name] of [[0, "s"], [1, "g"], [10, "l"], [11, "a"]]) {
  bytes = expose(bytes, index, 3, name);
}
const mod = new WebAssembly.Module(bytes);

function run(kind, wide, limit, offset, abort) {
  const imports = {}, failures = [];
  for (const {module, name} of WebAssembly.Module.imports(mod)) {
    (imports[module] ??= {})[name] = () => { throw Error("unexpected host call " + name); };
  }
  imports.goose.abort = (_p, _n, line) => {
    failures.push([line, s.value - base]);
    throw Error("frame guard");
  };
  const {memory, s, g, l, a, x, y, z} = new WebAssembly.Instance(mod, imports).exports;
  const page = memory.grow(1) * 65536;
  const base = page + 64, header = page + 320, data = page + 512, pool = data + 512;
  const mem = Buffer.from(memory.buffer);
  mem[23118] = Number(wide);
  mem.fill(0xa5, page);
  mem.fill(0, header, header + 24);
  mem.writeUInt32LE(data, header);
  mem.writeUInt32LE(3, header + 4);
  mem.writeUInt32LE(pool, header + 8);
  mem.writeUInt32LE(data + 3, pool);
  mem.writeUInt32LE(data, pool + 8);
  mem.set([0x19, 0x21, 0x43], data);

  // For standalone helpers the first 160 bytes model a live caller.
  // Require the entire region below the incoming top to remain unchanged.
  const sp = base + (kind === "root" ? 0 : 160);
  s.value = sp;
  l.value = base + limit;
  assert.equal(a.value, 0);
  const global1 = g.value, before = Buffer.from(mem);
  const call = () => kind === "root" ? x(header) : kind === "load" ? y(header, BigInt(offset)) : z(header, 1n);
  if (abort) {
    assert.throws(call, /^Error: frame guard$/);
    assert.deepEqual(failures, [abort]);
  } else {
    assert.equal(call(), undefined);
    assert.equal(s.value, sp);
    assert.equal(a.value, 0);
    assert.equal(g.value, global1);
    const size = mem.readUInt32LE(header + 4) - 3;
    assert.equal(mem.readUInt32LE(pool), data + 3 + size);
    if (kind === "root") {
      assert.equal(size, wide ? 88 : 90);
    } else {
      const expected = kind === "load"
        ? [...(wide ? [41, 3] : [40, 2]), ...(offset === 128 ? [128, 1] : [offset])]
        : [1];
      assert.deepEqual([...mem.subarray(data + 3, data + 3 + size)], expected);
    }
    assert(mem.subarray(header + 8, data + 3).equals(before.subarray(header + 8, data + 3)));
    assert(mem.subarray(data + 3 + size, pool).equals(before.subarray(data + 3 + size, pool)));
    assert(mem.subarray(pool + 4).equals(before.subarray(pool + 4)));
  }
  assert.equal(l.value, base + limit);
  assert.equal(mem.buffer, memory.buffer);
  assert(mem.subarray(0, sp).equals(before.subarray(0, sp)));
  assert(mem.subarray(base + limit, header + 4).equals(before.subarray(base + limit, header + 4)));
}

for (const wide of [false, true]) {
  // The stock writer never needs the long immediate in wa_load.
  for (const budget of [192, 191, 184]) run("root", wide, budget);
  run("root", wide, 183, 0, [361, 160]);
  run("root", wide, 167, 0, [7, 160]);
  run("direct", wide, 168, 1);
  run("direct", wide, 167, 1, [7, 160]);
  run("load", wide, 184, wide ? 24 : 12);

  // Synthetic long offset within the same wa_load body.
  run("load", wide, 192, 128);
  run("load", wide, 191, 128, [7, 184]);
}
console.log("20 Node cases passed. Both stock widths fit at 191. Only offset 128 requires 192.");
