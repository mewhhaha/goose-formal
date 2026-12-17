// Check the complete memory effect of each optimized M1 body, including
// the arena cursor, packed payload and preserved table prefix.
import assert from "node:assert/strict";
import { operands } from "./operands.mjs";
import { expose } from "./expose.mjs";

// Arguments and non-default cells after new_node returns. Exercise both
// sides of the Boolean guard and signed widths at the ABI boundary.
const rowCounts = {operation_member: 2, coro_frame_field: 2, check_expansion_fixed: 2, operation_index: 3, parse_coro_state_field: 3};
// op, right, type index, type kind, expected integer. An invalid index
// must be harmless on the short-circuit path, even for an empty table.
const leaves = [
  [37n, 4n, 1n, 7n, 19n],
  [37n, 0n, 1n, 8n, 37n],
  [37n, -1n, 1n, 7n, 22n],
  [42n, 2147483647n, -1n, 7n, 42n],
  [42n, -(1n << 63n), -1n, 7n, 22n],
];
const byValue = {parse_append_node: 64, add_type: 180};
const updates = {
  // The parser ignores base_tok, even outside the signed i32 range.
  parse_coro_state_field: token => [17n, [1n << 48n, token, -2147483648n, 51n]],
  check_expansion_fixed: token => [45n, [-3n, -2147483648n, token]],
  operation_index: token => [22n, [token, -7n]],
  operation_member: token => [21n, [50n, token]],
  operation_integer: (token, value) => [12n, [value, token], value, []],
  operation_bool: (token, value, used) => [15n, [Number(!!used), token], BigInt(!!used), []],
  operation_type: token => [38n, [-2147483648n, token], 0n, [[48, -2147483648]]],
  operation_binary: (token, value) => [19n, [value, 3n, -5n, token], value, [[36, 3], [40, -5]]],
  operation_leaf_binary: (token, _value, _used, [op, right, field, _type, integer]) => {
    const cells = [[36, -2147483648]];
    if (right >= 0n) cells.push([40, Number(right)]);
    return [right < 0n ? 18n : 19n, [op, -2147483648n, right, field, token], integer, cells];
  },
  coro_frame_field: token => [17n, [1n << 48n, 1n, token]],
  coro_ident: token => [17n, [token, -7n], token, [[52, -7], [60, 1]]],
};

function compile(code, index) {
  code = expose(code, index);
  code = expose(code, 0, 3, "s");
  return new WebAssembly.Module(expose(code, 10, 3, "l"));
}

function exercise(module, name, stride, used, room, growStack = false, leaf = leaves[0]) {
  const stop = new Error("region exhausted");
  const imports = {};
  for (const {module: namespace, name} of WebAssembly.Module.imports(module)) {
    (imports[namespace] ??= {})[name] = () => { throw Error(name); };
  }
  let reason;
  imports.goose.abort = (address, length) => {
    reason = Buffer.from(api.memory.buffer, address, length).toString();
    throw stop;
  };
  const api = new WebAssembly.Instance(module, imports).exports;
  const start = api.memory.grow(1) * 65536;
  const frame = start + (growStack ? 65536 : 60000);
  api.s.value = frame;
  api.l.value = frame + 4096;

  const page = Buffer.from(api.memory.buffer, start, 65536);
  const local = name === "cg_local", set = name === "life_new_set", packed = name === "revise_item";
  const header = set ? 160 : 8192, base = 9216, cursor = base + stride * used, pool = cursor + room;
  const params = local ? 7n : 0n;
  // Lifetimes.sets is inline. Program.nodes and CgBody.locals are references.
  if (!set) page.writeUInt32LE(start + header, local ? 9 : packed ? 8 : name === "add_type" ? 20 : 16);
  if (local) page.writeBigInt64LE(params, 115);
  page.writeUInt32LE(start + base, header);
  page.writeUInt32LE(used, header + 4);
  page.writeUInt32LE(start + pool, header + 8);
  page.writeUInt32LE(start + cursor, pool);
  page.writeUInt32LE(start + base, pool + 8);
  for (let i = base; i < pool; ++i) page[i] = (i * 13 + 19) & 255;
  const source = 4096;
  if (byValue[name]) {
    // The second ABI operand points at an independent copy of the value.
    // Give each byte a distinct pattern so a partial copy is observable.
    for (let i = 0; i < stride; ++i) page[source + i] = (i * 17 + 3 + used) & 255;
    if (name === "add_type") {
      // Canonical bool fields of the packed Type record.
      for (const offset of [144, 145, 150, 151]) page[source + offset] &= 1;
    }
  }
  if (name === "coro_frame_field" || name === "operation_leaf_binary") {
    const symbols = name === "coro_frame_field";
    const data = 5120;
    page.writeUInt32LE(start + source, symbols ? 48 : 20);
    page.writeUInt32LE(start + data, source);
    page.writeUInt32LE(symbols || leaf[2] >= 0n ? 2 : 0, source + 4);
    page.fill(0x5a, data, data + 360);
    page.writeBigInt64LE(symbols ? -2147483648n : leaf[3], data + (symbols ? 112 : 180));
  }
  const expected = Buffer.from(page);
  const token = used ? 2147483647n : 101n;
  const ty = -0x123456789abcdefn;
  const tag = used ? -2147483648n : 37n;
  const [kind, args, integer, fields] = updates[name]?.(token, ty, used, leaf)
    ?? (name === "operation_ident" ? [17n, [token], 0n, []] : [tag, [tag, token], 0n, []]);
  const inputs = byValue[name] ? [start + source] : local ? [ty] : set ? [] : packed ? [tag, ty] : args;
  const call = () => api.x(start, ...inputs);
  const count = rowCounts[name] ?? 1;
  const required = count * stride;
  function node(at, kind, token, integer = 0n, fields = [], flags = 0n) {
    expected.writeBigInt64LE(integer, at);
    expected.writeBigInt64LE(flags, at + 8);
    expected.writeInt32LE(Number(kind), at + 16);
    expected.writeInt32LE(Number(token), at + 20);
    expected.fill(255, at + 24, at + 64);
    for (const [offset, cell] of fields) expected.writeInt32LE(cell, at + offset);
  }
  // An abort leaves the rows already published and only the stores
  // preceding the failed call. In particular the flag is set first for
  // operation_index and last for check_expansion_fixed.
  function appended(n) {
    const flag = 1n << 34n;
    if (name === "parse_coro_state_field") {
      node(cursor, kind, token, token, [[60, 1]]);
      if (n >= 2) node(cursor + stride, 21n, args[2], 0n, [[36, used]]);
      if (n === 3) node(cursor + 2 * stride, 21n, args[3], 0n, [[36, used + 1]]);
    } else if (name === "operation_index") {
      const links = [];
      if (n >= 2) links.push([36, used + 1]);
      if (n === 3) links.push([40, used + 2]);
      node(cursor, kind, token, 0n, links, flag);
      if (n >= 2) node(cursor + stride, 17n, args[0]);
      if (n === 3) node(cursor + 2 * stride, 17n, args[1]);
    } else if (name === "check_expansion_fixed") {
      const links = [[36, Number(args[0])]];
      if (n === 2) links.push([40, used + 1]);
      node(cursor, kind, token, 0n, links, n === 2 ? flag : 0n);
      if (n === 2) node(cursor + stride, 38n, token, 0n, [[48, Number(args[1])]]);
    } else if (name === "coro_frame_field") {
      node(cursor, kind, -2147483648n, -2147483648n, [[52, 1], [60, 1]]);
      if (n === 2) node(cursor + stride, 21n, token, 0n, [[36, used]]);
    } else if (name === "operation_member") {
      node(cursor, kind, token, 0n, n === 2 ? [[36, used + 1]] : []);
      if (n === 2) node(cursor + stride, 17n, args[0]);
    } else {
      node(cursor, kind, token, integer, fields);
    }
  }
  if (room < required) {
    assert.throws(call, error => error === stop);
    assert.equal(reason, "data region exhausted");
  } else {
    const result = used + (name === "parse_coro_state_field" ? 2 : name === "coro_frame_field" ? 1 : 0);
    assert.equal(call(), params + BigInt(result), "saved index");
    assert.equal(api.s.value, frame);
  }
  const published = Math.min(count, Math.floor(room / stride));
  if (published) {
    expected.writeUInt32LE(used + published, header + 4);
    expected.writeUInt32LE(start + cursor + published * stride, pool);
    if (byValue[name]) {
      expected.copyWithin(cursor, source, source + stride);
    } else if (local) {
      expected.writeBigInt64LE(ty, cursor);
    } else if (packed) {
      expected.fill(0, cursor, cursor + stride);
      expected.writeBigInt64LE(ty, cursor + 4);
      expected.writeInt32LE(Number(tag), cursor + 12);
    } else if (set) {
      [-1, 0, -1, 0, -1, -1, -1, -1, -1].forEach((value, i) =>
        expected.writeInt32LE(value, cursor + 4 * i));
      expected[cursor + 36] = 0;
    } else {
      appended(published);
    }
  }
  const after = Buffer.from(api.memory.buffer, start, 65536);
  if (growStack) assert.ok(api.memory.buffer.byteLength > start + 65536);
  else {
    const scratch = byValue[name] ? 0 : name === "parse_coro_state_field" ? required : local ? 0 : set ? 40 : stride;
    expected.set(after.subarray(frame - start, frame - start + scratch), frame - start);
  }
  assert.ok(after.equals(expected), "table or surrounding memory differs");
}

export function checkRowPush(original, name, wasm) {
  if (name === "operation_array_operand" || name === "operation_field_operand") {
    return operands(compile(original, wasm.function_index), name, wasm);
  }
  const stride = updates[name] ? 64 : {
    ...byValue, revise_item: 24, new_node: 64, operation_ident: 64, parse_node: 64, life_new_set: 37, cg_local: 8,
  }[name];
  const count = rowCounts[name] ?? 1;
  assert.equal(wasm.reserved_rows ?? 1, count);
  assert.equal(wasm.reserved_row_bytes, stride * count);
  checkBody(original, name, wasm, stride, count);
}

// Older coverage reports can exercise the bodies without member receipts.
export function checkRecordArgument(original, name, body) {
  assert.ok(byValue[name]);
  checkBody(original, name, body, byValue[name], 1);
}

function checkBody(original, name, wasm, stride, count) {
  const {function_index: index, instruction_offset: start, end_offset: end} = wasm;
  const required = stride * count;
  const rooms = [0, required * 4];
  for (let n = 1; n <= count; ++n) rooms.push(n * stride - 1, n * stride);
  const module = compile(original, index);
  const variants = name === "operation_leaf_binary" ? leaves : [undefined];
  for (const used of [0, 3]) {
    for (const leaf of variants) {
      for (const room of rooms) exercise(module, name, stride, used, room, false, leaf);
    }
  }
  const stack = name !== "cg_local" && !byValue[name];
  if (stack) exercise(module, name, stride, 3, required, true);
  console.log(name + " passed " + (rooms.length * variants.length * 2 + Number(stack)) + " runtime cases.");
  if (!byValue[name] && (stride !== 64 || updates[name])) return;

  // Compile each edited body before checking for the expected failure.
  function reject(changes, reason) {
    const changed = Buffer.from(original);
    const body = changed.subarray(start, end);
    for (const [before, after] of changes) {
      const pattern = Buffer.from(before, "hex");
      const replacement = Buffer.from(after, "hex");
      assert.equal(pattern.length, replacement.length);
      const pos = body.indexOf(pattern);
      assert.ok(pos >= 0 && pos === body.lastIndexOf(pattern), "unexpected " + name + " code");
      body.set(replacement, pos);
    }
    const mutant = compile(changed, index);
    assert.throws(() => exercise(mutant, name, stride, 3, stride), reason);
  }
  if (byValue[name]) {
    const [size, short] = stride === 64 ? ["c000", "bf00"] : ["b401", "b301"];
    const wrong = /table or surrounding memory differs/;
    // Copy from the Program instead of the value, omit the last byte,
    // or advance the pool cursor by one byte too little.
    reject([["200141" + size, "200041" + size]], wrong);
    reject([["41" + size + "fc0a", "41" + short + "fc0a"]], wrong);
    reject([["42" + size + "2104", "42" + short + "2104"]], wrong);
    console.log(name + " rejected a wrong source, copy length and cursor stride.");
    return;
  }
  if (name === "operation_ident") {
    reject([["42112001", "42122001"]], /table or surrounding memory differs/);
    console.log(name + " rejected a changed node kind.");
    return;
  }
  // Return the new i32 length in local 9 instead of the saved i64 in local 4.
  reject([["200421030c00", "2009ad210301"]], /saved index/);
  // Use cursor - 64 as the copy destination, overwriting the previous row.
  reject([["200b41c00010fd17", "200b41c0006b0101"]], /table or surrounding memory differs/);
  // Exchange kind and token in the record initializer.
  reject([["41106a21092001a7", "41106a21092002a7"],
          ["41146a21092002a7", "41146a21092001a7"]], /table or surrounding memory differs/);
  console.log(name + " rejected 3 incorrect Wasm bodies.");
}
