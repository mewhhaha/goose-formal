// Check dynamic append counts and prefix reads with an independent
// Node/Type layout. Both headers, the unused reservation, and guards
// around them are included in every memory comparison.
import assert from "node:assert/strict";

export function operands(module, name, wasm) {
  const array = name === "operation_array_operand";
  const reserve = array ? 3 : 2;
  assert.equal(wasm.reserved_rows, reserve);
  assert.equal(wasm.reserved_row_bytes, reserve * 64);
  const imports = {}, stop = Error("abort");
  let reason;
  for (const {module: owner, name: key} of WebAssembly.Module.imports(module)) {
    (imports[owner] ??= {})[key] = () => { throw Error(key); };
  }
  imports.goose.abort = (address, length) => {
    reason = Buffer.from(api.memory.buffer, address, length).toString();
    throw stop;
  };
  const api = new WebAssembly.Instance(module, imports).exports;
  const start = api.memory.grow(1) * 65536;
  const page = Buffer.from(api.memory.buffer, start, 65536);
  const frame = 60000, nodes = 1200, types = 1401, data = 2000, base = 51712;
  let returns = 0, faults = 0, exhausted = 0;
  function exercise({used, depth, kind, room, arg, bad}) {
    const pool = base + used * 64 + room;
    const token = used % 2 ? -2147483648 : 2147483647;
    const fieldToken = used % 2 ? 2147483647 : -2147483648;
    const index = arg ?? (array ? -193n : BigInt(used - 1));
    api.s.value = start + frame;
    api.l.value = start + 65536;
    page.fill(0x9d);
    for (const [member, header, ptr, length] of [[16, nodes, base, used], [20, types, data, depth + 1]]) {
      page.writeUInt32LE(start + header, member);
      page.fill(0, header, header + 24);
      page.writeUInt32LE(start + ptr, header);
      page.writeUInt32LE(length, header + 4);
    }
    page.writeUInt32LE(start + pool, nodes + 8);
    page.fill(0, pool, pool + 24);
    page.writeUInt32LE(start + base + used * 64, pool);
    page.writeUInt32LE(start + base, pool + 8);
    if (used) page.writeInt32LE(fieldToken, base + (used - 1) * 64 + 20);
    // Visit decreasing IDs. The last row is a terminal, with an
    // invalid successor to catch an extra iteration.
    for (let i = 0; i <= depth; ++i) {
      page.writeBigInt64LE(i ? 7n : kind, data + i * 180);
      const next = i === 1 && bad?.link !== undefined ? bad.link : BigInt(i - 1);
      page.writeBigInt64LE(next, data + i * 180 + 8);
    }
    const selected = array ? (kind === 5n || kind === 6n) : kind === 8n;
    const count = selected ? reserve : 1;
    const length = bad ? 0 : Math.min(count, Math.floor(room / 64));
    const expected = Buffer.from(page);
    function node(i, tag, nameToken, flags = 0n, left = -1, right = -1) {
      const row = base + 64 * (used + i);
      expected.writeBigInt64LE(0n, row);
      expected.writeBigInt64LE(flags, row + 8);
      expected.writeInt32LE(tag, row + 16);
      expected.writeInt32LE(Number(nameToken), row + 20);
      expected.fill(255, row + 24, row + 64);
      expected.writeInt32LE(left, row + 36);
      expected.writeInt32LE(right, row + 40);
    }
    if (length) {
      if (!selected) node(0, 17, token);
      else {
        node(0, array ? 22 : 21, array ? token : fieldToken, array ? 1n << 34n : 0n,
             length >= 2 ? used + 1 : -1, length === 3 ? used + 2 : -1);
        if (length >= 2) node(1, 17, token);
        if (length === 3) node(2, 17, index);
      }
      expected.writeUInt32LE(used + length, nodes + 4);
      expected.writeUInt32LE(start + base + (used + length) * 64, pool);
    }
    reason = undefined;
    const run = () => api.x(start, BigInt(token), bad?.start ?? BigInt(depth), index);
    if (bad || length < count) {
      assert.throws(run, error => error === stop || error instanceof WebAssembly.RuntimeError);
      if (bad) ++faults;
      else {
        assert.equal(reason, "data region exhausted");
        ++exhausted;
      }
    } else {
      assert.equal(run(), BigInt(used));
      assert.equal(api.s.value, start + frame);
      ++returns;
    }
    assert.equal(api.memory.buffer, page.buffer);
    // Exactly one temporary 64-byte Node may be used for construction.
    expected.set(page.subarray(frame, frame + 64), frame);
    assert(page.equals(expected), `${name} ${kind} ${depth} ${used} ${room} memory mismatch`);
  }
  const max = (1n << 63n) - 1n, room = reserve * 64;
  for (const used of [0, 1, 6]) {
    for (const depth of [0, 1, 5, 253]) {
      for (const kind of [-1n, 0n, 4n, 5n, 6n, 8n, 9n, max]) {
        if (!array && kind === 8n && !used) continue;
        for (const space of [room, room * 3]) exercise({used, depth, kind, room: space});
      }
    }
  }
  for (const kind of array ? [5n, 6n, 8n] : [5n, 8n]) {
    const cfg = {used: 6, depth: 3, kind, room};
    for (let i = 1; i <= reserve; ++i) {
      exercise({...cfg, room: i * 64 - 1});
      exercise({...cfg, room: i * 64});
    }
    for (const start of [-1n, 4n, max]) exercise({...cfg, bad: {start}});
    for (const link of [-1n, 4n, max]) exercise({...cfg, bad: {link}});
    if (!array) {
      for (const arg of [-1n, 6n, max]) exercise({...cfg, arg, bad: kind === 8n ? {} : undefined});
    }
  }
  console.log(name, returns, "returns,", exhausted, "short reservations,", faults, "failed reads");
}
