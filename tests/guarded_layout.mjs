// Export one optimized predicate at a time. Leave its recursive calls and
// cache helpers linked to the other bodies in the same compiler module.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

const [path, dir] = process.argv.slice(2);
const {bodies, wasm_sha256, plans} = JSON.parse(readFileSync(0));
const original = readFileSync(path);
assert.equal(createHash("sha256").update(original).digest("hex"), wasm_sha256);
const tables = {
  types: readFileSync(join(dir, "types.bin")),
  nodes: readFileSync(join(dir, "nodes.bin")),
};

function exercise(wasm, index, cases, {types, nodes} = tables) {
  const bytes = expose(expose(expose(wasm, index), 11, 3, "a"), 1, 3, "s");
  const module = new WebAssembly.Module(bytes);
  const imports = {};
  for (const dep of WebAssembly.Module.imports(module)) {
    (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
  }
  const {x, a, s, memory} = new WebAssembly.Instance(module, imports).exports;
  const stack = s.value;
  assert.equal(a.value, 0);
  const p = memory.grow(Math.ceil((types.length + nodes.length + 2048) / 65536)) * 65536 + 31;
  const mem = Buffer.from(memory.buffer);
  mem.fill(0x5b, p);
  const start = p + 1001;
  function table(offset, header, data, rows, stride) {
    mem.writeUInt32LE(header, p + offset);
    mem.writeUInt32LE(data, header);
    mem.writeUInt32LE(rows.length / stride, header + 4);
    mem.writeUInt32LE(0, header + 20);
    rows.copy(mem, data);
  }
  table(16, p + 733, start + types.length + 53, nodes, 64);
  table(20, p + 830, start, types, 180);
  const baseline = Buffer.from(mem);
  const expected = Buffer.from(mem);
  function update(changes) {
    for (const [i, tag, flags, frame, width] of changes) {
      const at = start + 180 * i;
      expected.writeInt32LE(tag, at + 160);
      expected.writeUInt32LE(flags, at + 164);
      expected.writeBigInt64LE(BigInt(frame), at + 168);
      expected.writeInt32LE(width, at + 176);
    }
  }
  for (const [name, {key, initial, result, writes, element}] of Object.entries(cases)) {
    baseline.copy(expected);
    if (element !== undefined) expected.writeBigInt64LE(BigInt(element), start + 180 * Number(key) + 8);
    update(initial);
    expected.copy(mem);
    update(writes);
    // The second query must leave the entire first result untouched.
    for (let pass = 0; pass < 2; pass++) {
      assert.equal(x(p, BigInt(key)), result, "wrong result " + name);
      assert.equal(a.value, 0);
      assert.equal(s.value, stack);
      assert.equal(memory.buffer, mem.buffer);
      if (!mem.equals(expected)) {
        const offset = mem.findIndex((v, i) => v !== expected[i]) - start;
        assert.fail(`wrong write ${name} at byte ${offset}`);
      }
    }
  }
}

// Locate the assignment immediately before a break, the saved stack
// local and the target label in each actual -O2 scan.
const exits = {
  cc_self_relative_image: [0, 7, 8, 4],
  cc_flat_relative_image: [0, 7, 8, 3],
  cc_relative_tail_struct: [0, 8, 10, 3],
  cc_variable_prefix_frame: [1, 3, 6, 2],
};
for (const [name, body] of Object.entries(bodies)) {
  const suite = plans[name];
  exercise(original, body.function_index, suite);
  function reject(which, from, to, failure, test = suite[which], rows = tables) {
    const changed = Buffer.from(original);
    const instructions = changed.subarray(body.instruction_offset, body.end_offset);
    const at = instructions.indexOf(from);
    assert(at >= 0 && at === instructions.lastIndexOf(from) && from.length === to.length);
    instructions.set(to, at);
    // Each edited copy must validate and run. A trap is not evidence of
    // a wrong decision or an omitted publication.
    assert.throws(() => exercise(changed, body.function_index, {[which]: test}, rows),
      {name: "AssertionError", message: failure});
  }
  const hex = x => Buffer.from(x, "hex");
  if (name === "cc_flat_relative_image") {
    // Both branches reject on an empty table, even when the key is 0.
    const empty = {types: Buffer.alloc(0), nodes: Buffer.alloc(0)};
    const boundary = {key: "0", result: 0, initial: [], writes: []};
    exercise(original, body.function_index, {boundary, negative: {...boundary, key: "-1"}}, empty);
    reject("boundary", hex("88590b450d00410021020c01"), hex("88590b450d00410121020c01"),
      /^wrong result boundary/, boundary, empty);
    // Exercise every matching nonzero memo code at fresh memory addresses.
    // FlatScanCached has no nodes. FlatScanColdSource has a struct
    // and a leaf, with two fields in order 1, 0 under declaration 2.
    const warm = {types: Buffer.alloc(180), nodes: Buffer.alloc(0)};
    warm.types.writeBigInt64LE(8n, 0);
    const cold = {types: Buffer.alloc(360), nodes: Buffer.alloc(192)};
    cold.types.writeBigInt64LE(8n, 0);
    cold.types.writeBigInt64LE(2n, 24);
    cold.types.writeBigInt64LE(1n, 32);
    cold.types.writeBigInt64LE(4n, 180);
    cold.types.writeUInt32LE(1, 180 + 160);
    for (const field of [0, 64]) {
      cold.nodes.writeUInt32LE(4, field + 16);
      cold.nodes.writeUInt32LE(1, field + 48);
    }
    cold.nodes.writeInt32LE(-1, 32);
    cold.nodes.writeUInt32LE(5, 128 + 16);
    cold.nodes.writeUInt32LE(1, 128 + 24);
    const hit = {key: "0", result: 1, initial: [[0, 0, 130, 0, 0]], writes: []};
    const miss = {key: "0", result: 0, initial: [[0, 0, 2, 0, 0]], writes: [[0, 0, 66, 0, 0]]};
    // With no node table the struct scan cannot succeed. All three
    // matching codes must return before scanning and preserve unrelated
    // flags, the cached frame and region width.
    const rejected = {key: "0", result: 0, initial: [[0, 0, 0x8000006f, -39, 27]], writes: []};
    const reserved = {...rejected, initial: [[0, 0, 0x800000ef, -39, 27]]};
    exercise(original, body.function_index, {hit, rejected, reserved}, warm);
    exercise(original, body.function_index, {miss}, cold);
    // A cached class-one guard reaches the declaration in row 2.
    // Test an empty list, then padding followed by a scalar at index 0.
    // The complete surrounding record, high flags and width survive.
    const emptyFields = {types: cold.types, nodes: Buffer.from(cold.nodes)};
    emptyFields.nodes.writeInt32LE(-1, 128 + 24);
    const plain = {types: Buffer.from(cold.types), nodes: Buffer.from(cold.nodes)};
    plain.types.writeBigInt64LE(3n, 180);
    plain.nodes.writeBigInt64LE(1n << 19n, 64 + 8);
    const walked = {key: "0", result: 0, initial: [[0, 0, 0x80000026, -39, 27]],
      writes: [[0, 0, 0x80000066, -39, 27]]};
    exercise(original, body.function_index, {emptyFields: walked}, emptyFields);
    exercise(original, body.function_index, {walked}, plain);
    // Two references point to a four-byte scalar. The first visit
    // writes image, fixed storage, region, tail and frame bits. The
    // second must preserve all five results on the returned rows.
    const refs = {types: Buffer.alloc(540), nodes: cold.nodes};
    cold.types.copy(refs.types);
    refs.types.writeBigInt64LE(7n, 180);
    refs.types.writeBigInt64LE(2n, 180 + 8);
    refs.types.writeBigInt64LE(1n, 180 + 104);
    refs.types.writeBigInt64LE(3n, 360);
    refs.types.writeBigInt64LE(4n, 360 + 56);
    const regionBits = (1 << 20) | (2 << 12) | (1 << 2);
    const frameBits = (1 << 24) | (1 << 21) | regionBits;
    const through = {...hit, initial: miss.initial, writes: [[0, 0, 130, 0, 0], [2, 2, frameBits, 4, 0]]};
    // A cached nonzero region skips the frame call.
    const region = {...miss, initial: [...miss.initial, [2, 2, regionBits, -1, 1]]};
    exercise(original, body.function_index, {through, region}, refs);
    // Keep the writes of the first visit. The second reference now
    // points to another scalar. Its cached frame width of five differs
    // from four, so the break must clear ok after relative is set.
    const distinct = {types: Buffer.concat([refs.types, refs.types.subarray(180)]),
      nodes: Buffer.from(refs.nodes)};
    distinct.types.writeBigInt64LE(4n, 540 + 8);
    distinct.nodes.writeUInt32LE(3, 48);
    const mismatch = {...miss, initial: [...miss.initial, [4, 4, frameBits, 5, 0]],
      writes: [...miss.writes, [2, 2, frameBits, 4, 0]]};
    exercise(original, body.function_index, {mismatch}, distinct);
    reject("mismatch", hex("410041ff017121072008240b0c04"), hex("410141ff017121072008240b0c04"),
      /^wrong result mismatch/, mismatch, distinct);
    reject("through", hex("290300520b0541000b450d00"), hex("290300510b0541000b450d00"),
      /^wrong result through/, through, refs);
    reject("through", hex("410141ff017121060c01"), hex("410041ff017121060c01"),
      /^wrong result through/, through, refs);
    // With no cached size the recursive query writes class zero for
    // both types. The flat setter must merge its bit into those rows.
    const emptySize = {key: "0", result: 0, initial: [[0, 0, 0x80000024, -39, 27]],
      writes: [[0, 0, 0x80000065, -39, 27], [1, 1, 1, 0, 0]]};
    const largeSize = {...emptySize, initial: [[0, 0, 0x80000027, -39, 27]],
      writes: [[0, 0, 0x80000067, -39, 27]]};
    exercise(original, body.function_index, {emptySize, largeSize}, cold);
    reject("emptySize", hex("420851047f20002001"), hex("420951047f20002001"),
      /^wrong write emptySize/, emptySize, cold);
    // The tag does not match. Ignore the old true code, reset the
    // flags and publish false for this non-struct row.
    const scalar = {types: Buffer.alloc(180), nodes: Buffer.alloc(0)};
    scalar.types.writeBigInt64LE(4n, 0);
    const stale = {key: "0", result: 0, initial: [[0, 7, 0x800000af, -39, 27]],
      writes: [[0, 0, 64, -39, 27]]};
    exercise(original, body.function_index, {stale}, scalar);
    reject("stale", hex("200ba747450d0041002103"), hex("200ba746450d0041002103"),
      /^wrong result stale/, stale, scalar);
    reject("hit", hex("200341024621020c01"), hex("200341034621020c01"), /^wrong result hit/, hit, warm);
    // Reading the pair at bit 4 would select code 2 instead of 1.
    reject("rejected", hex("4106764103712103"), hex("4104764103712103"),
      /^wrong result rejected/, rejected, warm);
    // Widen equality to an unsigned lower bound. Only code 3 changes.
    reject("reserved", hex("200341024621020c01"), hex("200341024f21020c01"),
      /^wrong result reserved/, reserved, warm);
    reject("miss", hex("2004410674722104"), hex("2004410674712104"), /^wrong write miss/, miss, cold);
    console.log(name, "28 Wasm calls on flat scan fixtures and ten rejected edits");
  }
  if (name === "cc_self_run") {
    // Drop the computed element address and pass the caller's key.
    reject("active", hex("29030010"), hex("1a200110"), /^wrong result active/);
    // Read the count instead. Both rows classify false, but different
    // memo locations make that incorrect selection observable.
    reject("scalar", hex("41086a4108"), hex("41106a4108"), /^wrong write scalar/);
    reject("wrong_kind", hex("420552"), hex("420752"), /^wrong result wrong_kind/);
    reject("shrink", hex("420352"), hex("420452"), /^wrong result shrink/);
    reject("-1", hex("450d0041002102"), hex("450d0041012102"), /^wrong result -1/);
    console.log(name, 2 * Object.keys(suite).length, "Wasm calls, full memory and five rejected edits");
    continue;
  }
  const [flag, local, saved, depth] = exits[name];
  const stop = value => Buffer.from([0x41, value, 0x41, 0xff, 1, 0x71, 0x21, local,
    0x20, saved, 0x24, 11, 0x0c, depth]);
  reject("skip", hex("42808020"), hex("42808010"), /^wrong result skip/);
  if (name === "cc_self_relative_image") {
    // Suppress the text flag when the last physical field is a byte array.
    reject("skip", hex("410141ff017121060c01"), hex("410041ff017121060c01"), /^wrong result skip/);
  } else {
    reject("stop", stop(flag), stop(1 - flag), /^wrong result stop/);
  }
  // Restore the stack and return the same Boolean immediately, skipping
  // the memo setter. Independently drop its address and value at the store.
  const early = Buffer.from([0x20, saved, 0x24, 11, 0x41, flag, 0x0f, ...Array(7).fill(1)]);
  reject("stop", stop(flag), early, /^wrong write stop/);
  const suffix = "0b0b200321020c000b20020b";
  reject("stop", hex("360200" + suffix), hex("1a1a01" + suffix), /^wrong write stop/);
  console.log(name, 2 * Object.keys(suite).length, "Wasm calls, full memory and four rejected edits");
}
