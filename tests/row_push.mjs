// Check the complete memory effect of each optimized M1 body, including
// the arena cursor, packed payload and preserved table prefix.
import assert from "node:assert/strict";
import { expose } from "./expose.mjs";

// Arguments and non-default cells after new_node returns. Exercise both
// sides of the Boolean guard and signed widths at the ABI boundary.
const updates = {
  operation_member: (token, value, used) => [21n, [50n, token], 0n, [[36, used + 1]]],
  operation_integer: (token, value) => [12n, [value, token], value, []],
  operation_bool: (token, value, used) => [15n, [Number(!!used), token], BigInt(!!used), []],
  operation_type: token => [38n, [-2147483648n, token], 0n, [[48, -2147483648]]],
  operation_binary: (token, value) => [19n, [value, 3n, -5n, token], value, [[36, 3], [40, -5]]],
  coro_ident: token => [17n, [token, -7n], token, [[52, -7], [60, 1]]],
};

function compile(code, index) {
  code = expose(code, index);
  code = expose(code, 0, 3, "s");
  return new WebAssembly.Module(expose(code, 10, 3, "l"));
}

function exercise(module, name, stride, used, room, growStack = false) {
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
  if (!set) page.writeUInt32LE(start + header, local ? 9 : packed ? 8 : 16);
  if (local) page.writeBigInt64LE(params, 115);
  page.writeUInt32LE(start + base, header);
  page.writeUInt32LE(used, header + 4);
  page.writeUInt32LE(start + pool, header + 8);
  page.writeUInt32LE(start + cursor, pool);
  page.writeUInt32LE(start + base, pool + 8);
  for (let i = base; i < pool; ++i) page[i] = (i * 13 + 19) & 255;
  const expected = Buffer.from(page);
  const token = used ? 2147483647n : 101n;
  const ty = -0x123456789abcdefn;
  const tag = used ? -2147483648n : 37n;
  const [kind, args, integer, fields] = updates[name]?.(token, ty, used)
    ?? (name === "operation_ident" ? [17n, [token], 0n, []] : [tag, [tag, token], 0n, []]);
  const inputs = local ? [ty] : set ? [] : packed ? [tag, ty] : args;
  const call = () => api.x(start, ...inputs);
  const member = name === "operation_member";
  const required = member ? 2 * stride : stride;
  function node(at, kind, token, integer = 0n, fields = []) {
    expected.writeBigInt64LE(integer, at);
    expected.fill(0, at + 8, at + 16);
    expected.writeInt32LE(Number(kind), at + 16);
    expected.writeInt32LE(Number(token), at + 20);
    expected.fill(255, at + 24, at + 64);
    for (const [offset, cell] of fields) expected.writeInt32LE(cell, at + offset);
  }
  if (room < required) {
    assert.throws(call, error => error === stop);
    assert.equal(reason, "data region exhausted");
    // The failed second push leaves the first member published but unlinked.
    if (member && room >= stride) {
      expected.writeUInt32LE(used + 1, header + 4);
      expected.writeUInt32LE(start + cursor + stride, pool);
      node(cursor, kind, token);
    }
  } else {
    assert.equal(call(), params + BigInt(used), "saved index");
    assert.equal(api.s.value, frame);
    expected.writeUInt32LE(used + (member ? 2 : 1), header + 4);
    expected.writeUInt32LE(start + cursor + required, pool);
    if (local) {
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
      node(cursor, kind, token, integer, fields);
      if (member) node(cursor + stride, 17n, args[0]);
    }
  }
  const after = Buffer.from(api.memory.buffer, start, 65536);
  if (growStack) assert.ok(api.memory.buffer.byteLength > start + 65536);
  else expected.set(after.subarray(frame - start, frame - start + (local ? 0 : set ? 40 : stride)), frame - start);
  assert.ok(after.equals(expected), "table or surrounding memory differs");
}

export function checkRowPush(original, name, wasm) {
  const {function_index: index, instruction_offset: start, end_offset: end} = wasm;
  const stride = updates[name] ? 64 : {revise_item: 24, new_node: 64, operation_ident: 64, parse_node: 64, life_new_set: 37, cg_local: 8}[name];
  const count = name === "operation_member" ? 2 : 1;
  assert.equal(wasm.reserved_rows ?? 1, count);
  const required = stride * count;
  assert.equal(wasm.reserved_row_bytes, required);
  const rooms = [...new Set([0, stride - 1, stride, required - 1, required, required * 4])];
  const module = compile(original, index);
  for (const used of [0, 3]) {
    for (const room of rooms) exercise(module, name, stride, used, room);
  }
  if (name !== "cg_local") exercise(module, name, stride, 3, required, true);
  console.log(name + " passed " + (rooms.length * 2 + Number(name !== "cg_local")) + " runtime cases.");
  if (stride !== 64 || updates[name]) return;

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
