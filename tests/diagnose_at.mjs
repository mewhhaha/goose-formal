// Run the real diagnose -> diagnose_at -> record_diagnostic chain. Export
// the entry points and the runtime pointers without rewriting code.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const [file, index, caller, cg, cc, reporter, parser, namespace, angle, expectation,
       validation, dispatch, jump, pendingCheck, typeIndex, separatorIndex,
       writableIndex, referenceIndex, slotIndex, addressIndex, relyIndex, yieldIndex, signatureIndex, printIndex, valuesIndex] = process.argv.slice(2);
let body = expose(expose(readFileSync(file), Number(index)), Number(caller), 0, "y");
body = expose(expose(body, Number(cg), 0, "g"), Number(cc), 0, "c");
body = expose(body, Number(reporter), 0, "r");
body = expose(body, Number(parser), 0, "u");
body = expose(body, Number(namespace), 0, "v");
body = expose(body, Number(angle), 0, "w");
body = expose(body, Number(expectation), 0, "j");
body = expose(body, Number(validation), 0, "t");
body = expose(body, Number(dispatch), 0, "b");
body = expose(body, Number(jump), 0, "h");
body = expose(body, Number(pendingCheck), 0, "q");
body = expose(body, Number(typeIndex), 0, "i");
body = expose(body, Number(separatorIndex), 0, "z");
body = expose(body, Number(writableIndex), 0, "k");
body = expose(body, Number(referenceIndex), 0, "o");
body = expose(body, Number(slotIndex), 0, "l");
body = expose(body, Number(addressIndex), 0, "D");
body = expose(body, Number(relyIndex), 0, "R");
body = expose(body, Number(yieldIndex), 0, "Y");
body = expose(body, Number(signatureIndex), 0, "H");
body = expose(body, Number(printIndex), 0, "P");
body = expose(body, Number(valuesIndex), 0, "V");
for (const [global, name] of [[0, "s"], [3, "n"], [9, "e"], [11, "a"]]) body = expose(body, global, 3, name);
const module = new WebAssembly.Module(body), imports = {};
let abortLine;
const aborted = new Error("compiler abort");
for (const { module: host, name } of WebAssembly.Module.imports(module)) {
  (imports[host] ??= {})[name] = (_ptr, _len, line) => {
    if (name === "abort") {
      abortLine = Number(line);
      throw aborted;
    }
    throw Error("unexpected import " + name);
  };
}
const { x, y, g, c, r, u, v, w, j: expectToken, t: target, b: branch, h: exit,
        q: pending, i: reindex, z: separator, k: writable, o: reference, l: slotValue,
        D: address, R: rely, Y: yieldOutside, H: signature, P: printValue, V: setValues, memory, s, n, e, a } =
      new WebAssembly.Instance(module, imports).exports;
// These callers read the message directly from active data.
const staticMessages = new Set([target, branch, exit, pending, separator, writable, rely,
                                reference, slotValue, address, yieldOutside, signature, printValue, setValues]);
const frame = s.value, channel = n.value;
const edge = i => new DataView(memory.buffer).getUint32(e.value + 4 * i, true);
const low = edge(channel), high = edge(channel + 1);
const upper = edge(channel + 2);
assert(frame + 688 <= low && high - low > 8192 && upper - high > 8192);
memory.grow(Math.max(0, Math.ceil(upper / 65536) - memory.buffer.byteLength / 65536));
const base = memory.grow(2) * 65536, bytes = Buffer.from(memory.buffer);
const p = base + 13, text = Buffer.from("abc\ndef\n"), initial = Buffer.from([8, 29, 0, 7]);
const slice = (ptr, length) => BigInt(length) << 32n | BigInt(ptr);
const argument = base + 55000;
function setup(at, field, contents, count, spare = 0) {
  const header = p + 512 + at * 32, data = base + 4096 + at * 8192;
  const end = data + contents.length + spare;
  bytes.writeUInt32LE(header, p + field);
  bytes.fill(0, header, header + 24);
  [data, count, end].forEach((value, i) => bytes.writeUInt32LE(value, header + i * 4));
  contents.copy(bytes, data);
  [data + contents.length, 0, data].forEach((value, i) => bytes.writeUInt32LE(value, end + i * 4));
  return { header, data, end };
}
let badTargets = 0, badBreaks = 0, badYields = 0, badPending = 0, badSignatures = 0;
let runs = 0, traps = 0, expectTraps = 0, spanTraps = 0, advanceTraps = 0, reloadTraps = 0, currentTraps = 0;
let expectAdvance = 0, expectCurrent = 0, expectReload = 0;
// Calls are synchronous. Save a fresh copy of the complete memory before each
// invocation, reusing the same storage for the next comparison.
const snapshot = Buffer.alloc(bytes.length);
function run(depth, message, token, frames = [], notes = 0, located = false, decl = -1n, failure = null, declarations = null) {
  bytes.fill(0x56, base);
  const source = setup(0, 0, text, text.length);
  const buffer = setup(1, 4, initial, initial.length, 6144);
  const files = Buffer.alloc(located ? 130 : 65);
  if (located) {
    // The main diagnostic still uses file zero. The call site's
    // path and first byte belong to a separate file.
    const { path = 0, size = 3, from = 0 } = located;
    [path, size, from].forEach((value, i) => files.writeBigInt64LE(BigInt(value), 65 + 8 * i));
  }
  setup(2, 8, files, files.length / 65);
  const tokens = Buffer.alloc(3 * 32);
  for (const [i, source, start, end] of [[0, 0, 5, 7], [1, 255, 13, 14], [2, 0xffff, -0x80000000, -7]]) {
    tokens.writeUInt16LE(source, 32 * i + 28);
    tokens.writeInt32LE(start, 32 * i + 8);
    tokens.writeInt32LE(end, 32 * i + 12);
  }
  if (located) {
    tokens.writeUInt16LE(1, 32 + 28);
    tokens.writeInt32LE(located.start ?? 7, 32 + 8);
    tokens.writeInt32LE(8, 32 + 12);
  }
  if (failure?.ns?.invalid) {
    const [start, end] = failure.ns.invalid;
    tokens.writeInt32LE(start, 32 + 8);
    tokens.writeInt32LE(end, 32 + 12);
  }
  if (failure?.ident !== undefined || declarations) {
    tokens[30] = declarations ? 1 : failure.kind ?? 1;
    if (failure?.span) {
      tokens.writeInt32LE(failure.span[0], 8);
      tokens.writeInt32LE(failure.span[1], 12);
    }
  }
  setup(3, 12, tokens, 3);
  if (declarations) {
    const nodes = Buffer.alloc(declarations.length * 64, 0x7f);
    declarations.forEach(([kind, tok], i) => {
      nodes.writeInt32LE(kind, 64 * i + 16);
      nodes.writeInt32LE(tok, 64 * i + 20);
    });
    setup(6, 16, nodes, declarations.length);
  } else if (failure && failure.fn !== u) {
    const nodes = Buffer.alloc(3 * 64, 0x7f);
    [0, 2, failure.last].forEach((value, i) => nodes.writeInt32LE(value, 64 * i + 20));
    if (failure.ident !== undefined) nodes.writeInt32LE(failure.ident, 64 * Number(decl) + 16);
    if (failure.value) nodes.writeInt32LE(43, 64 * Number(decl) + 16);
    if (failure.fn === exit && !failure.trap) nodes.writeInt32LE(failure.symbol, Number(failure.node) * 64 + 52);
    if (failure.fn === slotValue) {
      // Give the expected and actual types independent cache entries
      // so each class can suppress the report separately.
      nodes.writeInt32LE(failure.kind ?? 22, 128 + 16);
      nodes.writeInt32LE(Number(token), 128 + 20);
      nodes.writeInt32LE(failure.type, 128 + 48);
      const properties = Buffer.alloc(512, 1);
      properties[8 * failure.expected + 2] = failure.expectedClass ?? 3;
      properties[8 * failure.type + 2] = failure.valueClass ?? 3;
      setup(7, 60, properties, properties.length);
      const types = Buffer.alloc(32 * 180);
      for (const id of [failure.type, failure.expected]) {
        if (id >= 0 && id < 32) types.writeBigInt64LE(5n, 180 * id);
      }
      setup(8, 20, types, 32);
    }
    if (failure.fn === reference) {
      // Only node 2 has the indexed kind. Other rows and cache slots
      // return a different class. The token must come from this row.
      nodes.writeInt32LE(failure.kind ?? 22, 128 + 16);
      nodes.writeInt32LE(Number(token), 128 + 20);
      nodes.writeInt32LE(failure.type, 128 + 48);
      const properties = Buffer.alloc(1024, 1);
      properties[8 * failure.type + 2] = failure.cachedClass ?? 3;
      setup(7, 60, properties, properties.length);
    }
    if (failure.fn === target) {
      // The call is node 2, the function is node 1. Their flags and
      // tokens must not be interchanged. Symbol 0 has no function bit.
      const syms = Buffer.alloc(2 * 112);
      syms.writeBigInt64LE(failure.definition, 112 + 16);
      syms.writeBigInt64LE(failure.functionFlags, 112 + 40);
      nodes.writeBigInt64LE(failure.nodeFlags, 64 + 8);
      nodes.writeBigInt64LE(0n, 128 + 8);
      setup(7, 48, syms, 2);
    }
    setup(6, 16, nodes, 3);
  }
  if (failure?.fn === setValues) {
    // The other row has opposite arity. Reading the wrong row either
    // skips a required report or attempts to record one on a void path.
    const types = Buffer.alloc(360, 0x5b);
    const offset = Number(failure.ty) * 180;
    types.writeBigInt64LE(failure.kind, offset);
    types.writeBigInt64LE(failure.kind === 1n ? 7n : 1n, 180 - offset);
    setup(7, 20, types, 2);
  }
  if (failure?.fn === printValue) {
    // An invalid type must take the final report, including on indices
    // whose low bits alone would select the optional reference.
    const types = Buffer.alloc(360, 0x5b);
    const offset = failure.ty === 1n ? 180 : 0;
    types.writeBigInt64LE(7n, offset);
    types.writeBigUInt64LE(failure.flags, offset + 40);
    setup(7, 20, types, 2);
  }
  if (failure?.fn === signature) {
    // The ignored description has different bytes from the static message.
    bytes.write("other", argument);
    if (failure.ty < 0n) {
      // The signed guard has to win before even the type header is read.
      bytes.writeUInt32LE(0xfffffffe, p + 20);
    } else {
      const types = Buffer.alloc(360, 0x5b);
      if (failure.ty < 2n) types.writeBigInt64LE(1n, Number(failure.ty) * 180);
      setup(7, 20, types, 2);
    }
  }
  if (failure?.fn === pending) {
    // Use a nonzero row. The neighboring kind, element and count
    // must not masquerade as either of the two tested fields.
    const types = Buffer.alloc(360, 0x5b);
    types.writeBigInt64LE(failure.kind, 180);
    types.writeBigInt64LE(failure.member, 188);
    setup(7, 20, types, 2);
  }
  const dest = setup(4, 52, Buffer.alloc(0), 0, 64);
  const stack = Buffer.alloc(frames.length * 16);
  frames.forEach((value, i) => {
    const selected = BigInt(i) === (failure?.emitter ?? depth - 1n);
    const [tok, node] = declarations ? value : [value, selected ? decl : failure?.other ?? decl];
    stack.writeBigInt64LE(BigInt(node), i * 16);
    stack.writeBigInt64LE(BigInt(tok), i * 16 + 8);
  });
  setup(5, 217, stack, frames.length);
  bytes.writeBigInt64LE(depth, p + 221);
  if (failure?.ns) {
    failure.ns.prefix.copy(bytes, argument);
    failure.ns.suffix.copy(bytes, argument + 1024);
  } else if (!staticMessages.has(failure?.fn)) {
    message.copy(bytes, argument);
  }
  const known = failure?.ident !== undefined && (failure.kind ?? 1) === 1 && failure.last === 0;
  const [beginName, endName] = failure?.span ?? [5, 7];
  const label = known ? "`" + text.subarray(beginName, endName).toString() + "`" : failure?.value ? "function value" : "declaration";
  const relation = [5, 7].includes(failure?.ident) ? " referenced at " : " called from ";
  const note = "\n  note: while instantiating " + label + relation + (located ? located.expect ?? "abc:2:4" : "<source>");
  const fallback = "\n  note: while instantiating declaration called from <source>";
  const reportText = Array.isArray(notes) ? notes.join("")
    : failure?.lastNamed ? fallback.repeat(notes - 1) + note : note.repeat(notes);
  const full = Buffer.concat([message, Buffer.from(reportText)]);
  // Row 2 reaches the recorder with an unsigned u16 and two signed
  // i32 fields. Its source is outside the file table, so no scan runs.
  const position = token === undefined || token === 0n ? [0n, 5n, 7n, 2n, 2n]
    : token === 2n ? [65535n, -2147483648n, -7n, 1n, 1n] : [0n, 0n, 0n, 1n, 1n];
  const row = [...position, BigInt(initial.length), BigInt(full.length), 1n];
  const receiver = base + ([reference, slotValue].includes(failure?.fn) ? 56800 : 61000);
  if (failure?.fn === slotValue) {
    bytes[receiver + 1448] = Number(failure.reachable ?? true);
    bytes[receiver + 1450] = 0;
  }
  if (failure?.fn === reference) bytes[receiver + 50] = Number(!!failure.render);
  if (failure?.fn === writable || failure?.fn === rely) {
    // Checker owns two embedded 24-byte headers. Keep the lookup
    // and variable indices distinct to detect a substituted index.
    const header = (offset, start, size, count) => {
      const cursor = receiver + offset, data = base + start, end = data + size * count;
      bytes.fill(0, cursor, cursor + 24);
      [data, count, end].forEach((value, i) => bytes.writeUInt32LE(value, cursor + 4 * i));
      [end, 0, data].forEach((value, i) => bytes.writeUInt32LE(value, end + 4 * i));
      return data;
    };
    const lookup = header(116, 57600, 8, 3), variables = header(92, 58600, 131, 2);
    [-1n, -1n, failure.index ?? 1n].forEach((id, i) => bytes.writeBigInt64LE(id, lookup + i * 8));
    for (const [slot, value] of [[28, -1n], [36, failure.writable ?? 2n], [44, -1n], [52, failure.use]]) {
      bytes.writeBigInt64LE(value, variables + 131 + slot);
      bytes.writeBigInt64LE(-1n, variables + slot);
    }
    bytes.writeBigInt64LE(failure.watch, receiver + 2152);
    assert.equal(bytes[20560], 0);
  }
  if (failure?.fn === separator) {
    // The following byte is valid hex. Only the lexer's end removes it.
    bytes[source.data + 4] = failure.digit.charCodeAt(0);
    bytes[source.data + 5] = 95;
    bytes.writeBigInt64LE(failure.at ?? 5n, receiver + 8);
    bytes.writeBigInt64LE(failure.limit ?? 6n, receiver + 16);
  }
  if (failure?.fn === branch) {
    // The branch labels belong to CgBody, independently of p.nodes.
    const header = receiver + 400, data = header + 24;
    const end = data + failure.labels.length * 8;
    bytes.writeUInt32LE(header, receiver + 21);
    bytes.writeBigInt64LE(failure.node, receiver + 99);
    bytes.fill(0, header, data);
    [data, failure.labels.length, end].forEach((value, i) => bytes.writeUInt32LE(value, header + i * 4));
    failure.labels.forEach((value, i) => bytes.writeBigInt64LE(value, data + 8 * i));
    [end, 0, data].forEach((value, i) => bytes.writeUInt32LE(value, end + i * 4));
  }
  if (failure?.fn === exit) {
    const header = receiver + 400, data = header + 24;
    const end = data + failure.exits.length * 80;
    bytes.writeUInt32LE(header, receiver + 25);
    bytes.fill(0, header, data);
    [data, failure.exits.length, end].forEach((value, i) => bytes.writeUInt32LE(value, header + i * 4));
    failure.exits.forEach(([node, again], i) => {
      bytes.writeBigInt64LE(node, data + i * 80 + 16);
      bytes.writeBigInt64LE(again, data + i * 80 + 8);
    });
    [end, 0, data].forEach((value, i) => bytes.writeUInt32LE(value, end + i * 4));
  }
  if (failure?.fn === yieldOutside) {
    bytes.writeBigInt64LE(failure.instance, receiver + 65);
    // A negative instance must bypass the yield table even with a
    // nonnegative auxiliary index. A read here would trap.
    bytes.writeUInt32LE(bytes.length - 1, p + 370);
  }
  if (failure?.fn === r || failure?.fn === branch || failure?.fn === exit ||
      failure?.fn === address || failure?.fn === yieldOutside || failure?.fn === printValue ||
      failure?.fn === setValues) {
    // All the unmentioned bytes in this caller-owned record must survive.
    assert(argument + message.length < receiver);
    bytes[receiver + 97] = Number(!!failure.parallel);
    bytes[receiver + 98] = Number(failure.wasFailed);
  }
  if (failure?.fn === u) {
    // The cursor slice is independent of p.tokens. Only the cursor's
    // kind and flags decide whether to report. Only p supplies positions.
    const cursor = base + 62000;
    const { end, size, kind, flags, tentative, before } = failure;
    bytes.writeBigInt64LE(token, receiver + 8);
    bytes.writeBigInt64LE(end, receiver + 16);
    bytes.writeBigUInt64LE(slice(cursor, size), receiver + 24);
    for (let i = 0; i < size; i++) {
      const current = token === BigInt(i);
      bytes[cursor + i * 32 + 30] = failure.kinds ? failure.kinds[i] : current ? kind : 0;
      bytes[cursor + i * 32 + 31] = current ? flags : 1;
    }
    if (failure.cached !== undefined) {
      bytes[receiver + 32] = failure.cached;
      bytes[receiver + 37] = Number(!!failure.half);
    }
    bytes[receiver + 72] = Number(tentative);
    bytes[receiver + 73] = Number(before);
  }
  // A damaged old row fails inside record_diagnostic. Use a fresh
  // instance for each abort, since no epilogue runs on these paths.
  if (failure?.damage) {
    const fault = new WebAssembly.Instance(module, imports).exports;
    fault.memory.grow((bytes.length - fault.memory.buffer.byteLength) / 65536);
    const copy = Buffer.from(fault.memory.buffer);
    copy.set(bytes);
    copy.writeUInt32LE(1, dest.header + 4);
    copy.writeUInt32LE(dest.data + 64, dest.end);
    const [offset, length] = failure.damage;
    [0n, 5n, 7n, 2n, 2n, offset, length, 1n].forEach((x, i) =>
      copy.writeBigInt64LE(x, dest.data + 8 * i));
    if (failure.shortRow) copy.writeUInt32LE(copy.length - 63, dest.header);
    const want = Buffer.from(copy.subarray(base));
    want[receiver - base + 73] = 1;
    assert.throws(() => fault.j(p, receiver, failure.request, slice(argument, message.length)),
                  err => failure.shortRow ? err instanceof WebAssembly.RuntimeError : err === aborted);
    assert.deepEqual([fault.s.value, fault.n.value], [frame + 232, channel + 1]);
    assert(copy.subarray(base).equals(want), "damaged row changed persistent storage");
    assert(copy.subarray(low, low + message.length).equals(message));
    return;
  }
  if (failure?.hit !== undefined) {
    // A hit bypasses even the serial reporter. This control uses the
    // real byte writer with a reserved pair and event capture off.
    const header = receiver + 1100, data = header + 24, end = data + 2;
    bytes.writeUInt32LE(header, receiver + 5);
    bytes[receiver + 4] = 0;
    bytes.fill(0, header, data);
    [data, 0, end].forEach((value, i) => bytes.writeUInt32LE(value, header + i * 4));
    [data, 0, data].forEach((value, i) => bytes.writeUInt32LE(value, end + i * 4));
  }
  const expected = snapshot;
  assert.equal(bytes.copy(expected), expected.length);
  const local = failure?.ns;
  if (local?.invalid) {
    // A real abort can leave the scratch frame and channel open. Run
    // this control in a fresh instance with the same initial bytes.
    const fault = new WebAssembly.Instance(module, imports).exports;
    fault.memory.grow((bytes.length - fault.memory.buffer.byteLength) / 65536);
    const copy = Buffer.from(fault.memory.buffer);
    copy.set(bytes);
    copy.fill(0x55, low, low + local.prefix.length);
    assert.throws(() => fault.v(p, receiver, slice(argument, local.prefix.length), local.index,
                                slice(argument + 1024, local.suffix.length)), error => error === aborted);
    assert(copy.subarray(base).equals(expected.subarray(base)), "bad span reached the cursor or the recorder");
    assert(copy.subarray(low, low + local.prefix.length).equals(local.prefix));
    spanTraps++;
    return;
  }
  function report() {
    if (local) {
      v(p, receiver, slice(argument, local.prefix.length), local.index, slice(argument + 1024, local.suffix.length));
      // The first channel holds the message, even if the parser
      // suppresses it. Its callee must write into a distinct channel.
      assert.equal(bytes.readUInt32LE(high - 16), low + message.length);
      assert(bytes.subarray(low, low + message.length).equals(message));
    } else if (failure.request !== undefined) {
      assert.equal(expectToken(p, receiver, failure.request, slice(argument, message.length)), token);
    } else if (failure.cached !== undefined) w(p, receiver);
    else u(p, receiver, slice(argument, message.length));
  }
  function unchanged(begin, end) {
    assert(bytes.subarray(begin, end).equals(expected.subarray(begin, end)), "changed memory");
  }
  if (failure?.fn === u) {
    const consume = failure.request === undefined ? failure.cached === 40 || failure.half
      : failure.request === BigInt(failure.half ? 40 : failure.cached);
    if (consume || (failure.request === undefined && failure.cached === 44)) {
      if (consume) {
        const next = BigInt.asIntN(64, token + 1n);
        expected[receiver + 37] = 0;
        if (failure.badCurrent) {
          // No advance, no publication. Only the half-angle flag
          // can change before the old row fails the slice check.
          assert.throws(report, error => error === aborted);
          assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
          assert(bytes.equals(expected), "wrong cursor at failed refresh entry");
          if (failure.request === undefined) currentTraps++;
          else expectCurrent++;
          return;
        }
        if (failure.badIndex) {
          // The cursor moves before the row bound is checked. Neither
          // a failed read nor the cache write can reach the reporter.
          expected.writeBigInt64LE(next, receiver + 8);
          assert.throws(report, error => error === aborted);
          assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
          assert(bytes.equals(expected), "wrong cursor at failed consume");
          if (failure.request === undefined) advanceTraps++;
          else expectAdvance++;
          return;
        }
        if (failure.badReload) {
          // Refresh keeps scanning in locals. A failed subsequent read
          // leaves the first invalid index and byte in the cursor.
          expected.writeBigInt64LE(next, receiver + 8);
          expected[receiver + 32] = 255;
          assert.throws(report, error => error === aborted);
          assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
          assert(bytes.equals(expected), "published an incomplete refresh");
          if (failure.request === undefined) reloadTraps++;
          else expectReload++;
          return;
        }
        const [index, kind] = failure.refresh ?? [next, failure.kinds[Number(next)]];
        expected.writeBigInt64LE(index, receiver + 8);
        expected[receiver + 32] = kind;
      } else expected[receiver + 37] = 1;
      report();
      assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
      assert(bytes.equals(expected), "wrong delimiter consumed or unexpected changes");
      runs++;
      return;
    }
    expected[receiver + 73] = 1;
    const { end, size, kind, flags, tentative } = failure;
    if (!tentative && token < end && (token < 0n || token >= BigInt(size))) {
      // Outside the entry condition the cursor read traps, but only
      // after the store. A stopped reporting call is a different result.
      assert.throws(report, error => error === aborted);
      assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
      assert(bytes.equals(expected), "bad parser read skipped the store or changed other memory");
      if (failure.request === undefined) traps++;
      else expectTraps++;
      return;
    }
    if (tentative || (token < end && kind === 0 && (flags & 1))) {
      report();
      assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
      if (local) {
        unchanged(0, frame);
        unchanged(frame + 24, low);
        unchanged(low + message.length, high - 16);
        unchanged(high, bytes.length);
      } else assert(bytes.equals(expected), "parser skipped report but changed other memory");
      runs++;
      return;
    }
  }
  if (failure?.fn === setValues && failure.kind === 1n) {
    setValues(p, argument, receiver, failure.first, failure.ty, (1n << 63n) - 1n, failure.node);
    assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
    assert(bytes.equals(expected), "void result with no value changed memory");
    runs++;
    return;
  }
  if (failure?.fn === signature && failure.ty < 0n) {
    signature(p, failure.fnTok, failure.ty, slice(argument, 5), failure.paramTok);
    assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
    assert(bytes.equals(expected), "negative signature type changed memory");
    runs++;
    return;
  }
  if (failure?.fn === signature && failure.ty >= 2n) {
    const fault = new WebAssembly.Instance(module, imports).exports;
    fault.memory.grow((bytes.length - fault.memory.buffer.byteLength) / 65536);
    const copy = Buffer.from(fault.memory.buffer);
    copy.set(bytes);
    abortLine = undefined;
    assert.throws(() => fault.H(p, failure.fnTok, failure.ty, slice(argument, 5), failure.paramTok),
                  error => error === aborted);
    assert.equal(abortLine, 15537);
    assert.deepEqual([fault.s.value, fault.n.value], [frame + 96, channel]);
    assert(copy.subarray(base).equals(expected.subarray(base)), "invalid signature type reached the reporter");
    badSignatures++;
    return;
  }
  if (failure?.fn === yieldOutside && failure.trap) {
    const fault = new WebAssembly.Instance(module, imports).exports;
    fault.memory.grow((bytes.length - fault.memory.buffer.byteLength) / 65536);
    const copy = Buffer.from(fault.memory.buffer);
    copy.set(bytes);
    abortLine = undefined;
    assert.throws(() => fault.Y(p, argument, receiver, failure.node), error => error === aborted);
    assert.equal(abortLine, 7436);
    assert.deepEqual([fault.s.value, fault.n.value], [frame + 96, channel]);
    assert(copy.subarray(base).equals(expected.subarray(base)), "invalid yield node reached the reporter");
    badYields++;
    return;
  }
  if (failure?.fn === exit && failure.trap) {
    const fault = new WebAssembly.Instance(module, imports).exports;
    fault.memory.grow((bytes.length - fault.memory.buffer.byteLength) / 65536);
    const copy = Buffer.from(fault.memory.buffer);
    copy.set(bytes);
    assert.throws(() => fault.h(p, argument, receiver, failure.node, failure.continuing), error => error === aborted);
    assert(copy.subarray(base).equals(expected.subarray(base)), "bad break node reached the reporter");
    badBreaks++;
    return;
  }
  if (failure?.fn === separator) {
    if (failure.at !== undefined) {
      abortLine = undefined;
      assert.throws(() => separator(p, receiver, token, failure.radix), error => error === aborted);
      assert.equal(abortLine, 145);
      assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
      assert(bytes.equals(expected), "separator trap wrote memory");
      badSeparators++;
      return;
    }
    expected.writeBigInt64LE(6n, receiver + 8);
    if (failure.valid) {
      separator(p, receiver, token, failure.radix);
      assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
      assert(bytes.equals(expected), "valid separator changed more than the cursor");
      runs++;
      return;
    }
  }
  if (failure?.fn === slotValue && failure.outcome) {
    const invoke = () => slotValue(p, receiver, failure.node, BigInt(failure.expected), 0);
    if (failure.outcome === "skip") {
      invoke();
      runs++;
    } else {
      abortLine = undefined;
      assert.throws(invoke, error => error === aborted);
      assert.equal(abortLine, failure.outcome);
      badSlot++;
    }
    assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
    assert(bytes.equals(expected), "slot check changed memory");
    return;
  }
  if (failure?.fn === reference && failure.outcome) {
    const invoke = () => reference(p, receiver, failure.node);
    if (failure.outcome === "skip") {
      invoke();
      runs++;
    } else {
      abortLine = undefined;
      assert.throws(invoke, error => error === aborted);
      assert.equal(abortLine, 2638);
      badReference++;
    }
    assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
    assert(bytes.equals(expected), "reference query changed memory");
    return;
  }
  const copied = failure?.fn === rely && failure.root === 2n && failure.index === undefined;
  const variable = base + 58600 + 131;
  function expectCopy() {
    // The local snapshot predates the optional nonnegative_use update.
    expected.copy(expected, frame, variable, variable + 131);
    if (expected.readBigInt64LE(variable + 52) < 0n) expected.writeBigInt64LE(token, variable + 52);
  }
  if (failure?.fn === rely && failure.outcome) {
    if (failure.outcome === "trap") {
      const fault = new WebAssembly.Instance(module, imports).exports;
      fault.memory.grow((bytes.length - fault.memory.buffer.byteLength) / 65536);
      const copy = Buffer.from(fault.memory.buffer);
      copy.set(bytes);
      abortLine = undefined;
      assert.throws(() => fault.R(p, receiver, failure.root, token), error => error === aborted);
      assert.equal(abortLine, 3089);
      assert.deepEqual([fault.a.value, fault.s.value, fault.n.value], [0, frame + 136, channel]);
      assert(copy.equals(expected), "bad variable reached the copy");
      badRely++;
    } else {
      assert.equal(failure.outcome, "skip");
      if (copied) expectCopy();
      rely(p, receiver, failure.root, token);
      assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
      assert(bytes.equals(expected), "unexpected effect in comparison check");
      runs++;
    }
    return;
  }
  if (failure?.fn === writable && failure.outcome) {
    const invoke = () => writable(p, receiver, failure.root, token);
    if (failure.outcome === "skip") {
      invoke();
      runs++;
    } else {
      abortLine = undefined;
      assert.throws(invoke, error => error === aborted);
      assert.equal(abortLine, 3128);
      badWritable++;
    }
    assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
    assert(bytes.equals(expected), "named write unexpectedly changed memory");
    return;
  }
  if (failure?.fn === pending && failure.line) {
    // A bad element traps at the first kind read. When the guard
    // passes, a bad destination traps on the later assignment.
    abortLine = undefined;
    assert.throws(() => pending(p, receiver, 6n, failure.destination ?? 2n, failure.element, token), error => error === aborted);
    assert.equal(abortLine, failure.line);
    assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
    assert(bytes.equals(expected), "pending check changed memory before trap");
    badPending++;
    return;
  }
  if (failure?.fn === target && failure.outcome) {
    const invoke = () => target(p, failure.node, failure.symbol);
    if (failure.outcome === "trap") {
      assert.throws(invoke, error => error === aborted);
      badTargets++;
    } else {
      assert.equal(failure.outcome, "skip");
      invoke();
      runs++;
    }
    assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
    assert(bytes.equals(expected), "thread check changed memory before reporting");
    return;
  }
  if (failure?.hit !== undefined) {
    const header = receiver + 1100, data = header + 24, end = data + 2;
    expected[data] = failure.conditional ? 0x0d : 0x0c;
    expected[data + 1] = failure.hit;
    expected.writeUInt32LE(2, header + 4);
    expected.writeUInt32LE(end, end);
    branch(p, receiver, failure.label, failure.conditional);
    assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
    unchanged(0, frame);
    unchanged(frame + 24, bytes.length);
    runs++;
    return;
  }
  if (failure?.parallel) {
    expected[receiver + 98] = 1;
    if (failure.fn === branch) branch(p, receiver, failure.label, failure.conditional);
    else if (failure.fn === exit) exit(p, argument, receiver, failure.node, failure.continuing);
    else if (failure.fn === address) address(p, argument, receiver, failure.node);
    else if (failure.fn === yieldOutside) yieldOutside(p, argument, receiver, failure.node);
    else if (failure.fn === setValues) setValues(p, argument, receiver, failure.first, failure.ty, (1n << 63n) - 1n, failure.node);
    else if (failure.fn === printValue) printValue(p, argument, receiver, failure.ty, -(1n << 63n), failure.node);
    else r(p, receiver, failure.node, slice(argument, message.length));
    assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
    if (failure.fn === exit) {
      unchanged(0, frame);
      unchanged(frame + 96, bytes.length);
    } else assert(bytes.equals(expected), "parallel branch changed memory outside failed");
    runs++;
    return;
  }
  const next = initial.length + full.length;
  full.copy(expected, buffer.data + initial.length);
  row.forEach((v, i) => expected.writeBigInt64LE(v, dest.data + i * 8));
  for (const [table, size, count] of [[buffer, next, next], [dest, 64, 1]]) {
    expected.writeUInt32LE(table.data + size, table.end);
    expected.writeUInt32LE(count, table.header + 4);
  }
  // With no more room for rows, the duplicate must return early.
  for (let i = 0; i < 2; i++) {
    const view = slice(argument, message.length);
    if (failure?.fn === u) report();
    else if (failure?.fn === r) r(p, receiver, failure.node, view);
    else if (failure?.fn === target) target(p, failure.node, failure.symbol);
    else if (failure?.fn === branch) branch(p, receiver, failure.label, failure.conditional);
    else if (failure?.fn === exit) exit(p, argument, receiver, failure.node, failure.continuing);
    else if (failure?.fn === address) address(p, argument, receiver, failure.node);
    else if (failure?.fn === yieldOutside) yieldOutside(p, argument, receiver, failure.node);
    else if (failure?.fn === setValues) setValues(p, argument, receiver, failure.first, failure.ty, (1n << 63n) - 1n, failure.node);
    else if (failure?.fn === printValue) printValue(p, argument, receiver, failure.ty, -(1n << 63n), failure.node);
    else if (failure?.fn === signature) signature(p, failure.fnTok, failure.ty, slice(argument, 5), failure.paramTok);
    else if (failure?.fn === slotValue) slotValue(p, receiver, failure.node, BigInt(failure.expected), 0);
    else if (failure?.fn === reference) reference(p, receiver, failure.node);
    else if (failure?.fn === writable) writable(p, receiver, failure.root, token);
    else if (failure?.fn === rely) {
      expectCopy();
      rely(p, receiver, failure.root, token);
      unchanged(frame, frame + 136);
    }
    else if (failure?.fn === separator) {
      // Revisit the same token without resetting the diagnostic table.
      bytes.writeBigInt64LE(5n, receiver + 8);
      separator(p, receiver, token, failure.radix);
    } else if (failure?.fn === pending) pending(p, receiver, 6n, 2n, failure.element, token);
    else if (failure) failure.fn(p, failure.node, view);
    else if (token === undefined) x(p, 0n, 5n, 7n, view);
    else y(p, token, view);
    assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
    const start = local ? high : low;
    const end = local ? upper : high;
    assert.equal(bytes.readUInt32LE(end - 16), start + full.length);
    assert(bytes.subarray(start, start + full.length).equals(full));
    unchanged(0, frame);
    const scratch = failure?.fn === setValues ? 688 :
                    failure?.fn === rely ? 368 :
                    failure?.fn === exit || failure?.fn === yieldOutside || failure?.fn === signature ? 328 :
                    failure?.fn === address ? 280 :
                    failure?.fn === printValue ? 272 :
                    local || failure?.fn === branch ? 256 : 232;
    unchanged(frame + scratch, low);
    if (local) unchanged(low + message.length, high - 16);
    unchanged(start + full.length, end - 16);
    unchanged(end, bytes.length);
    runs++;
  }
}
const binary = Buffer.from([0, 255, 73, 21, 0]);
for (const depth of [0n, -1n, -(1n << 63n)]) {
  for (const message of [binary, Buffer.alloc(0), Buffer.alloc(4097, 0x7f)]) {
    for (const token of [undefined, 0n, 2n, -1n, 3n]) run(depth, message, token);
  }
}
// A positive depth need not emit a note. Leave an observable site
// outside the active prefix and check signed token boundaries.
for (const token of [undefined, 0n]) {
  run(1n, binary, token, [0, 1]);
  run(6n, Buffer.alloc(0), token, [0, 3, -(1n << 63n), -1, (1n << 63n) - 1n, 0, 2]);
  run(10n, Buffer.alloc(4097, 0x7f), token, [0, -2, 0, 0, -1, 3, 5, 0, 0, 0]);
}
// One emitted note, using the negative-declaration fallback. The
// second case differs from the main diagnostic in the start alone.
run(1n, binary, undefined, [1], 1);
run(1n, binary, undefined, [1], 1, true);
run(1n, Buffer.alloc(0), undefined, [1], 1, true, -(1n << 63n));
run(1n, Buffer.alloc(4097, 0x7f), 0n, [1], 1, false, -2n);
// The position selected by diagnose drives both positive-depth branches.
// Check the signed end survives a copy and that both failed bounds
// supply zeros even while the note formatter reads another token.
run(1n, binary, 2n, [2]);
run(1n, binary, 2n, [1], 1);
for (const token of [-1n, 3n]) {
  run(1n, binary, token, [-1]);
  run(1n, binary, token, [1], 1, true);
}
// Skip newer sites before recording the note from frame zero.
// The last active frame is read first. Skips do not consume the limit.
run(2n, binary, undefined, [1, 0], 1, true);
run(5n, binary, -1n, [1, -2, 4, -1, 3], 1, true);
run(10n, Buffer.alloc(4097, 0x7f), 0n, [1, -1, 0, 3, 0, 4, 0, 0, 0, 0, 2], 1);
run(12n, Buffer.alloc(0), 2n, [1, 2, -1, 3, 2, 2, 2, 2, 2, 2, 2, 2], 1);
// The line walk starts at the file's first byte and stops before the
// token. A final newline advances to the first column of the next line.
run(1n, binary, undefined, [1], 1, { path: 4, from: 4, start: 8, expect: "def:2:1" });
run(3n, binary, 0n, [1, -1, 0], 1, { path: 4, from: 4, start: 7, expect: "def:1:4" });
run(2n, binary, 3n, [1, -1], 1, { path: 8, size: 0, from: 3, start: 3, expect: ":1:1" });
// Every older frame has the most recent call token. One note consumes
// a single slot of the budget no matter how long the duplicate run.
run(2n, binary, 0n, [1, 1], 1, true);
run(10n, binary, 0n, Array(10).fill(1), 1);
// Scan in reverse. Token 1 emits, then repeats even across a token at
// the main position and both signed misses. At least eight frames on each side.
const mixed = [1, 0, 1, -(1n << 63n), 3, 1, 1, 0, 1, -1, 0, 3, 0, -1, 3, (1n << 63n) - 1n, 0, 0];
const depth = BigInt(mixed.length);
run(depth, binary, undefined, mixed, 1, true);
run(depth, binary, 0n, mixed, 1);
run(9n, binary, 0n, mixed, 1, true);
// A different main position here comes from token 2. Only frame 8
// has a name, so advancing to the wrong duplicate changes the text.
const signed = mixed.map(t => t === 0 ? 2 : t);
for (const fn of [g, c, r]) {
  const fail = { fn, node: 1n, last: 0, wasFailed: false, emitter: 8n, other: -1n };
  run(depth, binary, 2n, signed, 1, true, 0n, { ...fail, ident: 5 });
  run(depth, binary, 2n, signed, 1, false, 0n, { ...fail, ident: 0 });
}
// The same declarations can contribute to multiple notes.
run(6n, binary, 0n, [2, 1, 1, -1, 4, 0], 2);
run(10n, binary, 0n, [1, 2, 1, 2, 1, 2, 1, 2, 1, 2], 8);
// A distinct spelling on the eighth note makes both an early exit
// and a ninth note observable, even with no change in main position.
for (const n of [7, 8, 9, 17]) {
  const frames = Array.from({ length: n }, (_, i) => 1 + (i % 2));
  for (const fn of [g, c, r]) {
    const shown = Math.min(n, 8);
    const fail = { fn, node: 0n, last: 0, wasFailed: false, emitter: BigInt(n - shown), other: -1n,
                   ident: 5, lastNamed: true };
    run(BigInt(n), binary, 0n, frames, shown, false, 2n, fail);
  }
}
// Consecutive emissions covered from entry. Alternate real and missing
// file locations so the bytes pin visit order. Extra frames to the left
// would emit further notes without the cutoff. The right edge skips.
const here = "\n  note: while instantiating declaration called from abc:2:4";
const away = "\n  note: while instantiating declaration called from <source>";
const named = "\n  note: while instantiating `ef` referenced at abc:2:4";
const delimiter = Buffer.from("expected > to close type argument list");
const sequence = [here, away, here, away, here, away, here, away];
const alternating = [2, 1, 2, 1, 2, 1, 2, 1];
for (const token of [undefined, 0n]) {
  run(8n, binary, token, alternating, sequence, true);
  run(12n, binary, token, [1, ...alternating, 0, -1, 3], sequence, true);
  run(17n, Buffer.alloc(4097, 0x7f), token, [...alternating, 1, ...alternating], sequence, true);
}
// The first label may also be a typed identifier, while all seven
// subsequent declarations are missing.
for (const fn of [g, c, r]) {
  const fail = { fn, node: 0n, last: 0, wasFailed: false, emitter: 8n, other: -1n, ident: 5 };
  run(10n, binary, 0n, [1, ...alternating, 0], [named, ...sequence.slice(1)], true, 2n, fail);
}
// Drive all reporting handoffs through 2..8 notes. Visit high indices
// first. Duplicates after invalid and main-position tokens still refer
// to the last emission. Each alternate token becomes eligible again.
for (let shown = 2; shown <= 8; shown++) {
  const visited = [3, 0, -1];
  for (let i = 0; i < shown; i++) {
    const at = i % 2 + 1;
    visited.push(at, at, -1, 0, 3, at);
  }
  // With eight notes there is a further distinct emitting frame. With
  // fewer the trailing skips lead to exhaustion and must not emit.
  if (shown === 8) visited.push(1);
  const frames = visited.reverse(), n = BigInt(frames.length), notes = sequence.slice(0, shown);
  for (const token of [undefined, 0n]) run(n, binary, token, frames, notes, true);
  for (const fn of [g, c, r]) {
    const fail = { fn, node: 0n, last: 0, wasFailed: false, emitter: n - 4n, other: -1n, ident: 5 };
    run(n, binary, 0n, frames, [named, ...notes.slice(1)], true, 2n, fail);
  }
  const input = { fn: u, before: false, tentative: false, kind: 1, flags: 1, size: 2, end: 2n };
  run(n, binary, 0n, frames, notes, true, -1n, input);
  run(n, Buffer.concat([binary, text.subarray(5, 7), binary]), 0n, frames, notes, true, -1n,
      { ...input, ns: { prefix: binary, suffix: binary, index: 0n } });
  run(n, delimiter, 0n, frames, notes, true, -1n, { ...input, cached: 39 });
  run(n, binary, 0n, frames, notes, true, -1n, { ...input, cached: 40, request: 44n });
}
// Each [token, declaration] pair in this trace is in visitation order.
// Only the first eight different sites can contribute to the message.
const rows = [[5, 0], [43, -1], [0, 0], [7, -1], [7, 0], [0, 12]];
const trace = [[1, 0], [1, 1], [0, 0], [2, 1], [-1, 3], [2, 0], [1, 2], [2, 3],
               [1, 4], [2, 5], [1, 6], [2, 0], [1, 4]];
const lead = "\n  note: while instantiating ";
const labels = [named, lead + "function value called from <source>", lead + "`ef` called from abc:2:4",
                lead + "declaration referenced at <source>", named, away, here, lead + "`ef` referenced at <source>"];
for (const [take, shown] of [[6, 2], [11, 7], [13, 8]]) {
  const frames = trace.slice(0, take).reverse(), notes = labels.slice(0, shown);
  const render = (failure, message = binary) =>
    run(BigInt(take), message, 0n, frames, notes, true, -1n, failure, rows);
  run(BigInt(take), binary, undefined, frames, notes, true, -1n, null, rows);
  render(null);
  for (const fn of [g, c, r]) render({ fn, node: 0n, wasFailed: false });
  const input = { fn: u, before: false, tentative: false, kind: 1, flags: 1, size: 2, end: 2n };
  render(input);
  render({ ...input, ns: { prefix: binary, suffix: binary, index: 0n } },
         Buffer.concat([binary, text.subarray(5, 7), binary]));
  render({ ...input, cached: 39 }, delimiter);
  render({ ...input, cached: 44, half: true, request: 44n });
}
// cg_fail and cc_fail first select a signed token from p.nodes.
// The two signed checks on the node and token are independent.
for (const fn of [g, c]) {
  for (const [node, last, token] of [
    [0n, -1, 0n], [1n, 123, 2n], [2n, -2147483648, -2147483648n],
    [2n, 3, 3n], [2n, 2147483647, 2147483647n], [2n, -1, -1n],
    [3n, 0, -1n], [-1n, 0, -1n], [1n << 32n, 0, -1n], [-(1n << 63n), 0, -1n],
  ]) {
    const failure = { fn, node, last };
    run(0n, binary, token, [], 0, false, -1n, failure);
    run(-1n, Buffer.alloc(0), token, [], 0, false, -1n, failure);
    run(3n, binary, token, [token, -1, 3], 0, false, -1n, failure);
    run(2n, binary, token, [1, -1], 1, true, -1n, failure);
    // A function value has a fixed spelling, even if the token
    // stored beside its kind is invalid or names the main diagnostic.
    run(3n, binary, token, [1, -1, 3], 1, true, 2n, { ...failure, value: true });
    run(1n, binary, token, [1], 1, false, 0n, { ...failure, value: true });
    // Capacity equals three. Equality and a large positive declaration
    // must use the unnamed fallback on the very same node table.
    run(2n, binary, token, [1, -1], 1, true, 3n, failure);
    run(1n, binary, token, [1], 1, false, (1n << 63n) - 1n, failure);
  }
}
// cg_body_fail tests f.parallel before looking at the node number.
// A stale failure flag must not skip the call in the serial branch.
for (const wasFailed of [false, true]) {
  for (const [node, token] of [[0n, 0n], [1n, 2n], [-1n, -1n], [3n, -1n]]) {
    const failure = { fn: r, node, last: 0, wasFailed };
    run(0n, binary, token, [], 0, false, -1n, failure);
    run(3n, binary, token, [1, -1, 3], 1, true, 3n, failure);
    run(1n, binary, token, [1], 0, true, -1n, { ...failure, parallel: true });
    run(1n, binary, token, [1], 1, true, 1n, { ...failure, value: true });
  }
}
// Token zero is an identifier with a nonzero starting byte. Its spelling
// is unrelated to the position of the call site in the second file.
for (const fn of [g, c, r]) {
  // Only 5 and 7 take the type connector. Include adjacent tags,
  // the neighbors of function value (43), and signed field limits.
  for (const ident of [0, 3, 4, 5, 6, 7, 8, 42, 44, -1, -0x80000000, 0x7fffffff]) {
    const failure = { fn, ident, node: 1n, last: 0, wasFailed: false };
    run(1n, binary, 2n, [1], 1, true, 0n, failure);
    run(3n, Buffer.alloc(0), 2n, [1, -1, 3], 1, false, 0n, failure);
    for (const span of [[0, 0], [8, 8], [0, 8], [2, 5], [1, 2]]) {
      run(1n, binary, 2n, [1], 1, true, 0n, { ...failure, span });
    }
    // A lower frame with a different declaration must not produce a
    // second label on any serial entry. An extra frame is inactive.
    for (const n of [2, 3, 8, 17]) {
      const frames = [...Array(n).fill(1), 0];
      run(BigInt(n), binary, 2n, frames, 1, true, 0n, { ...failure, other: -1n });
      run(BigInt(n), binary, 2n, frames, 1, false, 0n, { ...failure, other: 2n, kind: 2 });
    }
    // A non-identifier skips token_text, even if its byte span is unusable.
    run(1n, binary, 2n, [1], 1, true, 0n, { ...failure, kind: 2, span: [-1, 0x7fffffff] });
    // Replacing an identifier by a different kind (or an out-of-range
    // token) leaves the type-specific connector in place.
    for (const [last, kind] of [[-1, 1], [-0x80000000, 1], [3, 1], [0x7fffffff, 1], [0, 0], [0, 2], [0, 255]]) {
      run(1n, binary, 2n, [1], 1, true, 2n, { ...failure, last, kind });
    }
  }
}
// parse_error stores failed before either guard. Preserve every byte
// of the cursor except that flag, including on an already failed cursor.
for (const before of [false, true]) {
  const ordinary = { fn: u, before, tentative: false, kind: 0, flags: 1, size: 0 };
  for (const token of [-(1n << 63n), -1n, 0n, 2n, 3n, (1n << 63n) - 1n]) {
    run(0n, binary, token, [], 0, false, -1n, { ...ordinary, end: token });
    run(-1n, Buffer.alloc(0), token, [], 0, false, -1n, { ...ordinary, end: -(1n << 63n) });
    run(1n, binary, token, [1], 0, false, -1n,
        { ...ordinary, tentative: true, end: (1n << 63n) - 1n });
  }
  for (const token of [-(1n << 63n), -1n, 0n, 2n]) {
    const size = token < 0n ? 1 : Number(token);
    run(0n, binary, token, [], 0, false, -1n, { ...ordinary, end: token + 1n, size });
  }
  for (const token of [0n, 2n, 3n]) {
    for (const [kind, flags] of [[0, 1], [0, 255], [0, 254], [1, 1], [255, 0]]) {
      const probe = { ...ordinary, kind, flags, size: Number(token) + 1, end: token + 1n };
      run(0n, binary, token, [], 0, false, -1n, probe);
      run(1n, binary, token, [-1], 0, false, -1n, probe);
      run(2n, binary, token, [1, 1], 1, true, -1n, probe);
      // The exact same token and flags past a signed end must be ignored.
      run(0n, binary, token, [], 0, false, -1n, { ...probe, end: token });
    }
  }
}
// parse_ns_error copies both argument views around the spelling in
// p.text. The parser sees the third revision and a separate position.
for (const [prefix, suffix] of [[binary, Buffer.from([255, 0, 3])], [Buffer.alloc(0), Buffer.alloc(0)]]) {
  const ordinary = { fn: u, before: false, tentative: false, kind: 1, flags: 1, size: 3, end: 3n,
                     ns: { prefix, suffix, index: 0n } };
  const rendered = Buffer.concat([prefix, text.subarray(5, 7), suffix]);
  run(depth, rendered, 0n, mixed, 1, true, -1n, ordinary);
  for (const token of [0n, 2n, 3n]) {
    run(0n, rendered, token, [], 0, false, -1n, ordinary);
    run(1n, rendered, token, [-1], 0, false, -1n, { ...ordinary, before: true });
    run(2n, rendered, token, [1, 1], 1, true, -1n, ordinary);
    run(0n, rendered, token, [], 0, false, -1n, { ...ordinary, tentative: true });
    run(0n, rendered, token, [], 0, false, -1n, { ...ordinary, kind: 0 });
  }
  // Signed misses append an empty view, preserving both surrounding
  // byte slices. The cursor is still allowed to name a valid token.
  const fallback = Buffer.concat([prefix, suffix]);
  for (const index of [-(1n << 63n), -1n, 3n, 4n, (1n << 63n) - 1n]) {
    const missing = { ...ordinary, ns: { prefix, suffix, index } };
    run(0n, fallback, 0n, [], 0, false, -1n, missing);
    run(1n, fallback, 3n, [-1], 0, false, -1n, missing);
    run(1n, fallback, 0n, [1], 1, true, -1n, missing);
    run(2n, fallback, 0n, [1, 1], 1, true, -1n, missing);
    run(0n, fallback, 0n, [], 0, false, -1n, { ...missing, tentative: true });
    run(0n, fallback, 0n, [], 0, false, -1n, { ...missing, kind: 0 });
  }
  for (const invalid of [[7, 5], [0, 9], [-1, 6], [0, -1]]) {
    run(0n, fallback, 0n, [], 0, false, -1n,
        { ...ordinary, ns: { prefix, suffix, index: 1n, invalid } });
  }
  // The token supplying the name need not be the cursor's current
  // token. Include empty, suffix-only and whole-text name spans.
  for (const start of [0, 4, 8]) {
    const message = Buffer.concat([prefix, text.subarray(start, 8), suffix]);
    run(0n, message, 3n, [], 0, { start }, -1n,
        { ...ordinary, ns: { prefix, suffix, index: 1n } });
  }
}
// These cursor boundaries occur in both optimized callers.
function refreshEdges(take) {
  // When the old index and the signed successor both reach the
  // limit, refresh sets EOF without reading any row. The original
  // index must survive, even outside the physical slice.
  take(0n, [], { refresh: [0n, 0] });
  take(2n, [31], { tentative: true, refresh: [2n, 0] });
  take(-2n, [], { end: -3n, refresh: [-2n, 0] });
  take(0x7fffffffffffffffn, [], { end: -0x8000000000000000n, refresh: [0x7fffffffffffffffn, 0] });
  // With only the successor at the limit, the old row is still
  // read. Either loop test can exit. A final invalid byte is retained.
  take(0n, [31], { refresh: [0n, 31] });
  take(0n, [255], { refresh: [0n, 255] });
  take(1n, [31, 0], { tentative: true, refresh: [1n, 0] });
  take(1n, [31, 255, 7], { end: 2n, refresh: [1n, 255] });
  take(0n, [], { end: 1n, badCurrent: true });
  take(1n, [31], { end: 2n, tentative: true, badCurrent: true });
  take(-1n, [31], { end: 0n, badCurrent: true });
  take(-0x8000000000000000n, [], { end: -0x7fffffffffffffffn, badCurrent: true });
  take(0n, [31], { end: 2n, badIndex: true });
  take(2n, [31, 32], { end: 4n, badIndex: true });
  take(-2n, [31], { tentative: true, badIndex: true });
  take(0x7fffffffffffffffn, [31], { badIndex: true });
}

function retryEdges(take) {
  // Retry an invalid successor. The signed end can prevent a load
  // even when a valid row physically follows the last invalid one.
  take(0n, [31, 255, 255, 46], { refresh: [3n, 46] });
  for (const n of [1, 2, 3, 17, 64]) {
    const bad = Array(n).fill(255);
    take(0n, [31, ...bad, 46, 99], { refresh: [BigInt(n + 1), 46] });
    take(0n, [31, ...bad], { refresh: [BigInt(n), 255] });
    take(0n, [31, ...bad, 7], { end: BigInt(n + 1), refresh: [BigInt(n), 255] });
    take(-1n, [...bad, 0, 7], { tentative: true, refresh: [BigInt(n), 0] });
    take(0n, [31, ...bad], { end: BigInt(n + 2), badReload: true });
  }
}

// A reversed interval, an interval past the end, wraparound and a
// physically truncated row all fail after the parser store.
for (const [offset, length, shortRow] of [[2n, -1n], [3n, 2n], [-1n, 2n], [0n, 0n, true]]) {
  run(0n, binary, 0n, [], 0, false, -1n, {
    fn: u, end: 1n, size: 1, cached: 40, kind: 1, request: 44n, damage: [offset, length], shortRow
  });
}
console.log("parse_expect recorder traps on damaged rows", 4);

// parse_expect snapshots c.at before the test. Compare all 64 bits
// of the requested kind, including when a pending half masks the cache.
for (const before of [false, true]) {
  const ordinary = { fn: u, before, tentative: false, kind: 1, flags: 1, size: 3, end: 3n };
  for (const [cached, half, request] of [[40, false, 44n], [44, true, 44n],
      [255, false, -1n], [0, false, -(1n << 63n)], [39, false, (1n << 32n) + 39n]]) {
    const input = { ...ordinary, cached, half, request };
    run(0n, binary, 2n, [], 0, false, -1n, input);
    run(1n, Buffer.alloc(0), 2n, [2], 0, false, -1n, input);
    run(depth, binary, 2n, signed, 1, true, -1n, input);
    run(0n, binary, 2n, [], 0, false, -1n, { ...input, kind: 0 });
    // Only the low bit of the physical EOF row suppresses the call.
    for (const flags of [0, 2, 128, 129, 255]) {
      run(0n, binary, 2n, [], 0, false, -1n, { ...input, kind: 0, flags });
    }
    run(0n, binary, -1n, [], 0, false, -1n, { ...input, tentative: true });
    run(0n, binary, -1n, [], 0, false, -1n, input);
    run(0n, binary, 2n, [], 0, false, -1n, { ...input, size: 2 });
  }
  // The pending half selects GT independently of the cached byte.
  // Advancing from -1 to 0 requires no read of the old token.
  for (const [cached, half, request] of [[0, false, 0n], [39, false, 39n], [40, false, 40n],
      [255, false, 255n], [44, true, 40n]]) {
    const take = (token, kinds, options) =>
      run(0n, binary, token, [], 0, false, -1n, {
        ...ordinary, cached, half, request, kinds, size: kinds.length, end: BigInt(kinds.length), ...options
      });
    refreshEdges(take);
    retryEdges(take);
    for (const tentative of [false, true]) {
      for (const token of [-1n, 0n, 1n]) {
        run(0n, binary, token, [], 0, false, -1n,
            { ...ordinary, cached, half, request, tentative, kinds: [0, 40, 254] });
      }
    }
  }
  for (const [cached, half, request] of [[44, false, 44n], [39, true, 40n]]) {
    run(0n, binary, 1n, [], 0, false, -1n,
        { ...ordinary, cached, half, request, kinds: [31, 32, 254] });
  }
}
assert.equal(expectReload, 50);
console.log("parse_expect traps on short refresh slices", expectReload);
assert.equal(expectAdvance, 40);
assert.equal(expectCurrent, 40);
console.log("parse_expect traps on bad next indices", expectAdvance);
console.log("parse_expect traps on missing current rows", expectCurrent);
assert.equal(expectTraps, 20);
console.log("parse_expect traps outside its cursor condition", expectTraps);
// parse_angle_end tests the cached kind. The separately loaded token
// can suppress a diagnostic even when its kind differs from that cache.
for (const before of [false, true]) {
  const ordinary = { fn: u, before, tentative: false, kind: 1, flags: 1, size: 2, end: 2n };
  run(depth, binary, 0n, mixed, 1, true, -1n, ordinary);
  run(depth, delimiter, 0n, mixed, 1, true, -1n, { ...ordinary, cached: 39 });
  for (const cached of [0, 39, 41, 43, 45, 255]) {
    const input = { ...ordinary, cached };
    run(0n, delimiter, 0n, [], 0, false, -1n, input);
    run(1n, delimiter, 0n, [-1], 0, false, -1n, input);
    run(1n, delimiter, 0n, [1], 1, true, -1n, input);
    run(2n, delimiter, 0n, [1, 1], 1, true, -1n, input);
    run(0n, delimiter, 0n, [], 0, false, -1n, { ...input, tentative: true });
    run(0n, delimiter, 0n, [], 0, false, -1n, { ...input, kind: 0 });
  }
  run(0n, delimiter, -1n, [], 0, false, -1n, { ...ordinary, cached: 44, size: 0 });
  // The pending half wins even when the ordinary cache disagrees.
  for (const [cached, half] of [[40, false], [44, true], [39, true], [255, true]]) {
    const take = (token, kinds, options = {}) =>
      run(0n, delimiter, token, [], 0, false, -1n, {
        ...ordinary, half, cached, kinds, size: kinds.length, end: BigInt(kinds.length), ...options
      });
    take(0n, [31, 0]);
    take(1n, [31, 32, 254], { tentative: true });
    take(-1n, [42, 43]);
    refreshEdges(take);
    retryEdges(take);
  }
}
const threadMessage = Buffer.from("thread_fn is spawned with thread_spawn, not called");
const thread = { fn: target, symbol: 1n, definition: 1n, node: 2n, functionFlags: 1n, nodeFlags: 65536n, last: 0 };
for (const extra of [0n, 2n, 1n << 61n, -(1n << 63n)]) {
  const valid = { ...thread, functionFlags: extra | 1n, nodeFlags: extra | 65536n };
  for (const last of [0, 2, -1, -0x80000000, 0x7fffffff]) {
    const check = { ...valid, last };
    run(-1n, threadMessage, BigInt(last), [], 0, false, -1n, check);
    run(0n, threadMessage, BigInt(last), [], 0, false, -1n, check);
    run(2n, threadMessage, BigInt(last), [1, 1], 1, false, -1n, check);
  }
  run(depth, threadMessage, 0n, mixed, 1, false, -1n, valid);
  run(8n, threadMessage, 0n, alternating, sequence, true, -1n, valid);
  // A missing later row must be ignored on an earlier exit.
  for (const skip of [{ symbol: -1n }, { symbol: -(1n << 63n) }, { symbol: 0n }, { functionFlags: extra },
                      { definition: -1n }, { definition: -(1n << 63n) }, { nodeFlags: extra }])
    run(0n, threadMessage, 0n, [], 0, false, -1n, { ...valid, node: 3n, ...skip, outcome: "skip" });
  for (const fault of [{ symbol: 2n }, { definition: 3n }, { node: 3n }, { node: -1n },
                       { symbol: (1n << 63n) - 1n }, { definition: (1n << 63n) - 1n },
                       { node: -(1n << 63n) }, { node: (1n << 63n) - 1n }])
    run(0n, threadMessage, 0n, [], 0, false, -1n, { ...valid, ...fault, outcome: "trap" });
}
// A miss reaches cg_body_fail in serial compilation. The label is
// independent of the function node used to find the diagnostic token.
const beforeBranch = runs;
const branchMessage = Buffer.from("wasm: branch target is outside this function");
for (const conditional of [0, 1]) for (const wasFailed of [false, true]) {
  const miss = { fn: branch, node: 0n, wasFailed, labels: [], label: -(1n << 63n), conditional };
  for (const [node, token] of [[0n, 0n], [1n, 2n], [-1n, -1n], [3n, -1n]]) {
    const input = { ...miss, node };
    run(-1n, branchMessage, token, [], 0, false, -1n, input);
    run(0n, branchMessage, token, [], 0, false, -1n, input);
    run(2n, branchMessage, token, [1, 1], 1, false, -1n, input);
    run(2n, branchMessage, token, [1, 1], 0, false, -1n, { ...input, parallel: true });
  }
  run(depth, branchMessage, 0n, mixed, 1, false, -1n, miss);
  run(8n, branchMessage, 0n, alternating, sequence, true, -1n, miss);
  const top = 1n << 62n;
  // Look up a different full 64-bit value with the same low word.
  for (const labels of [[9n], [1n, -1n, 9n, top], Array(17).fill(9n)]) {
    const input = { ...miss, label: top + 9n, labels };
    run(0n, branchMessage, 0n, [], 0, false, -1n, input);
    run(depth, branchMessage, 0n, mixed, 1, false, -1n, input);
    run(8n, branchMessage, 0n, alternating, sequence, true, -1n, input);
    run(2n, branchMessage, 0n, [1, 1], 0, false, -1n, { ...input, parallel: true });
  }
  for (const [labels, hit] of [[[top], 0], [[top, 1n, 9n], 2], [[top, 1n, top, -1n], 1]]) {
    run(0n, branchMessage, 0n, [], 0, false, -1n, { ...miss, label: top, labels, hit });
  }
}
assert.equal(runs - beforeBranch, 224);
const beforeBreak = runs;
const breakMessage = Buffer.from("wasm: loop or block exit has no active target");
for (const wasFailed of [false, true]) for (const continuing of [0, 1]) {
  const miss = { fn: exit, node: 0n, wasFailed, continuing, exits: [], symbol: 9 };
  // The read of the break node precedes even the empty-table test.
  for (const node of [3n, -1n, -(1n << 63n), (1n << 63n) - 1n])
    run(0n, breakMessage, 0n, [], 0, false, -1n, { ...miss, node, trap: true });
  for (const [node, token] of [[0n, 0n], [1n, 2n], [2n, -1n]])
    run(-1n, breakMessage, token, [], 0, false, -1n, { ...miss, node, last: -1 });
  // Each pair is exit.node and exit.again, in table order. Exercise
  // both backedges, including a target differing only in its high word.
  const cases = [[9, []], [9, [[(1n << 56n) + 9n, 1n]]], [0, Array(17).fill([1n, 2n])]];
  if (continuing) cases.push([-2147483648, [[9n, -1n]]], [-1, [[-1n, -1n], [42n, -2n]]],
                            [2147483647, [[2147483647n, -(1n << 63n)]]],
                            [9, [[9n, -1n], [5n, 1n], [9n, -3n], [10n, 2n]]]);
  for (const [symbol, exits] of cases) {
    const input = { ...miss, exits, symbol };
    run(0n, breakMessage, 0n, [], 0, false, -1n, input);
    run(depth, breakMessage, 0n, mixed, 1, false, -1n, input);
    run(8n, breakMessage, 0n, alternating, sequence, true, -1n, input);
    run(2n, breakMessage, 0n, [1, 1], 0, false, -1n, { ...input, parallel: true });
  }
}
assert.equal(runs - beforeBreak, 164);
assert.equal(badBreaks, 16);
console.log("cg_break traps outside the node table", badBreaks);

// The first instruction path needs no node row and never touches m.
// Check both initial failure flags on the serial and parallel paths.
// With no main token, row zero is a call site too. Its file has an
// empty path. The newline at byte three puts offset five on line two.
const beforeAddress = runs;
const zeroSite = "\n  note: while instantiating declaration called from :2:2";
const missingAddress = Buffer.from("wasm: missing assignment location");
for (const node of [-1n, -2n, -2147483648n, -(1n << 63n)]) {
  for (const wasFailed of [false, true]) {
    const input = { fn: address, node, last: 0, wasFailed };
    run(0n, missingAddress, -1n, [], 0, false, -1n, input);
    run(3n, missingAddress, -1n, [1, -1, 3], 1, true, 3n, input);
    run(depth, missingAddress, -1n, mixed, [zeroSite, away, zeroSite, away, zeroSite, away], false, -1n, input);
    run(8n, missingAddress, -1n, alternating, sequence, true, -1n, input);
    run(1n, missingAddress, -1n, [1], 0, true, -1n, { ...input, parallel: true });
    run(0n, missingAddress, -1n, [], 0, false, -1n, { ...input, parallel: true });
  }
}
assert.equal(runs - beforeAddress, 80);
const beforeYield = runs;
const yieldMessage = Buffer.from("wasm: yield outside coroutine resume function");
for (const instance of [-1n, -(1n << 31n) - 1n, -(1n << 32n), -(1n << 63n)]) {
  for (const wasFailed of [false, true]) {
    const input = { fn: yieldOutside, instance, wasFailed, node: 0n, last: -1 };
    for (const [node, token] of [[0n, 0n], [1n, 2n], [2n, -1n]])
      run(-1n, yieldMessage, token, [], 0, false, -1n, { ...input, node });
    run(0n, yieldMessage, 0n, [], 0, false, -1n, input);
    run(depth, yieldMessage, 0n, mixed, 1, false, -1n, input);
    run(8n, yieldMessage, 0n, alternating, sequence, true, -1n, input);
    run(2n, yieldMessage, 0n, [1, 1], 0, false, -1n, { ...input, parallel: true });
    run(0n, yieldMessage, 0n, [], 0, false, -1n, { ...input, parallel: true });
  }
}
assert.equal(runs - beforeYield, 112);
for (const parallel of [false, true]) for (const node of [3n, -1n, -(1n << 63n), (1n << 63n) - 1n])
  run(0n, yieldMessage, 0n, [], 0, false, -1n,
      { fn: yieldOutside, instance: -1n, wasFailed: false, node, last: -1, parallel, trap: true });
assert.equal(badYields, 8);
console.log("cg_coro_yield traps before testing the instance", badYields);
const signatureMessage = Buffer.from("coroutine signature type cannot be void");
const beforeSignatures = runs;
for (const ty of [0n, 1n]) {
  for (const [fnTok, paramTok, token] of [
    [0n, -1n, 0n], [2n, -1n, 2n], [-1n, -2n, -1n], [3n, -(1n << 63n), 3n],
    [0n, 2n, 2n], [2n, 0n, 0n], [-1n, 0n, 0n], [0n, 3n, 3n],
    [2n, 1n << 32n, 1n << 32n], [0n, (1n << 63n) - 1n, (1n << 63n) - 1n],
  ]) {
    const input = { fn: signature, ty, paramTok, fnTok };
    run(-1n, signatureMessage, token, [], 0, false, -1n, input);
    run(0n, signatureMessage, token, [], 0, false, -1n, input);
    run(1n, signatureMessage, token, [1], 1, true, -1n, input);
    // Frames at the main position are skipped. The remaining tokens
    // are compared against the last note that actually got recorded.
    const revisits = token === 0n ? 1 : [zeroSite, away, zeroSite, away, zeroSite, away];
    run(depth, signatureMessage, token, mixed, revisits, false, -1n, input);
    run(8n, signatureMessage, token, alternating, token === 2n ? [here] : sequence, true, -1n, input);
  }
}
for (const ty of [-1n, -(1n << 32n), -(1n << 63n), 2n, 1n << 32n, (1n << 63n) - 1n]) {
  for (const paramTok of [-1n, 2n]) {
    run(0n, signatureMessage, 0n, [], 0, false, -1n, { fn: signature, ty, paramTok, fnTok: 0n });
  }
}
assert.equal(runs - beforeSignatures, 206);
assert.equal(badSignatures, 6);
console.log("coro_validate_header_type traps on absent types", badSignatures);
// Exercise the first and last reports from the same recursive body.
// No real value or module is available for printing on either path.
const beforePrint = runs;
const narrow = Buffer.from("wasm: printing an optional reference requires narrowing");
for (const ty of [0n, 1n]) for (const flags of [2n, 3n, (1n << 63n) | 2n, (1n << 64n) - 1n]) {
  for (const wasFailed of [false, true]) {
    const input = { fn: printValue, ty, flags, wasFailed, node: 0n, last: -1 };
    for (const [node, token] of [[0n, 0n], [1n, 2n], [2n, -1n], [-1n, -1n], [3n, -1n]])
      run(-1n, narrow, token, [], 0, false, -1n, { ...input, node });
    run(0n, narrow, 0n, [], 0, false, -1n, input);
    run(depth, narrow, 0n, mixed, 1, false, -1n, input);
    run(8n, narrow, 0n, alternating, sequence, true, -1n, input);
    run(2n, narrow, 0n, [1, 1], 0, false, -1n, { ...input, parallel: true });
    run(0n, narrow, 0n, [], 0, false, -1n, { ...input, parallel: true });
  }
}
const cannotRender = Buffer.from("wasm: this value cannot be rendered");
for (const ty of [-1n, -(1n << 63n), 2n, 1n << 32n, (1n << 63n) - 1n]) {
  const input = { fn: printValue, ty, flags: 2n, node: 0n, last: -1, wasFailed: false };
  run(0n, cannotRender, 0n, [], 0, false, -1n, input);
  run(0n, cannotRender, 0n, [], 0, false, -1n, { ...input, parallel: true });
}
assert.equal(runs - beforePrint, 303);
// Separate the zero-result return from the serial missing-result report.
// No module or slot should be inspected before either exit.
const beforeValues = runs;
const missing = Buffer.from("wasm: missing control result");
for (const ty of [0n, 1n]) for (const first of [-1n, -(1n << 63n)]) {
  for (const wasFailed of [false, true]) {
    const input = { fn: setValues, ty, kind: 7n, first, wasFailed, node: 0n, last: -1 };
    for (const [node, token] of [[0n, 0n], [1n, 2n], [2n, -1n], [-1n, -1n], [3n, -1n]])
      run(-1n, missing, token, [], 0, false, -1n, { ...input, node });
    run(0n, missing, 0n, [], 0, false, -1n, { ...input, kind: (1n << 32n) | 1n });
    run(depth, missing, 0n, mixed, 1, false, -1n, input);
    run(8n, missing, 0n, alternating, sequence, true, -1n, input);
    run(2n, missing, 0n, [1, 1], 0, false, -1n, { ...input, parallel: true });
    run(0n, missing, 0n, [], 0, false, -1n, { ...input, parallel: true });
    run(0n, missing, 0n, [], 0, false, -1n, { ...input, kind: 1n });
  }
}
assert.equal(runs - beforeValues, 152);
// All calls deliberately use a destination just beyond the table.
// A reporting return must neither index it nor reach the other report.
const pendingMessage = Buffer.from("cannot infer the element type of this array from this value");
const beforePending = runs;
for (const [element, kind, member] of [
  [-1n, 9n, 1n], [-(1n << 63n), 9n, 1n], [1n, 1n, 5n], [1n, 10n, 1n],
  [1n, 5n, -1n], [1n, 5n, -(1n << 63n)], [1n, 7n, 0n],
]) {
  const input = { fn: pending, element, kind, member };
  for (const token of [0n, 2n, 3n, -1n]) {
    run(-1n, pendingMessage, token, [], 0, false, -1n, input);
    run(0n, pendingMessage, token, [], 0, false, -1n, input);
    run(1n, pendingMessage, token, [1], 1, true, -1n, input);
  }
  run(depth, pendingMessage, 0n, mixed, 1, false, -1n, input);
  run(8n, pendingMessage, 0n, alternating, sequence, true, -1n, input);
}
for (const [element, kind, member, line] of [
  [2n, 1n, 0n, 5118], [1n << 32n, 10n, 0n, 5118], [(1n << 63n) - 1n, 5n, -1n, 5118],
  [1n, 5n, 0n, 5123], [1n, 7n, 1n, 5123], [1n, 7n, 1n << 32n, 5123],
  [1n, 9n, -1n, 5123], [1n, (1n << 32n) + 1n, 0n, 5123],
]) run(0n, pendingMessage, 0n, [], 0, false, -1n, { fn: pending, element, kind, member, line });
assert.equal(runs - beforePending, 196);
for (const destination of [-1n, 1n << 32n]) {
  run(0n, pendingMessage, 0n, [], 0, false, -1n,
      { fn: pending, element: 1n, kind: 2n, member: 0n, line: 5123, destination });
}
assert.equal(badPending, 10);
console.log("check_complete_pending traps on the element and destination reads", badPending);
// Keep the type slice empty. Every signed early return must skip
// the otherwise invalid first type read. The complementary inputs
// exercise that read as a check on the boundary and the high bits.
const big = 1n << 32n, top = 1n << 63n;
const beforeReindex = runs;
let shortIndex = 0;
for (const [id, indexed] of [
  [-1n, -top], [-top, 1n], [-1n, 1n], [0n, -1n], [0n, 0n],
  [1n, 0n], [1n, 1n], [big, 1n], [big, big], [top - 1n, top - 1n],
  [0n, 1n], [0n, big], [big, big + 1n], [top - 2n, top - 1n],
]) {
  bytes.fill(0x56, base);
  bytes.writeBigInt64LE(indexed, p + 76);
  setup(7, 20, Buffer.alloc(0), 0);
  const expected = Buffer.from(bytes);
  if (id < 0n || id >= indexed) {
    reindex(p, id);
    runs++;
  } else {
    abortLine = undefined;
    assert.throws(() => reindex(p, id), error => error === aborted);
    assert.equal(abortLine, 1286);
    shortIndex++;
  }
  assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
  assert(bytes.equals(expected), "type_reindex changed memory before indexing");
}
assert.equal(runs - beforeReindex, 10);
assert.equal(shortIndex, 4);
console.log("type_reindex traps on the first read inside the indexed range", shortIndex);
// A valid pending destination reaches the real store. Keep the
// id out of the index and use a scalar element and a non-pool receiver
// so that the later checks return without touching other host data.
for (const [array, element, indexed] of [[0, 1, 0n], [1, 2, 0n], [1, 2, 1n], [0, 1, -1n]]) {
  bytes.fill(0x56, base);
  bytes.writeBigInt64LE(indexed, p + 76); // type_indexed
  const nodes = Buffer.alloc(3 * 64);
  nodes.writeInt32LE(12, 2 * 64 + 16); // N_INTEGER
  nodes.writeInt32LE(-1, 2 * 64 + 44);
  setup(6, 16, nodes, 3);
  const types = Buffer.alloc(3 * 180, 0x5b);
  types.writeBigInt64LE(5n, array * 180); // TY_ARRAY
  types.writeBigInt64LE(-1n, array * 180 + 8);
  types.writeBigInt64LE(3n, array * 180 + 72); // A_GROW
  types.writeBigInt64LE(2n, element * 180); // TY_BOOL
  types.writeBigInt64LE(1n, element * 180 + 56);
  const { data } = setup(7, 20, types, 3);
  const expected = Buffer.from(bytes.subarray(base));
  expected.writeBigInt64LE(BigInt(element), data - base + array * 180 + 8);
  pending(p, base + 61000, 2n, BigInt(array), BigInt(element), 0n);
  assert.deepEqual([a.value, s.value, n.value], [0, frame, channel]);
  assert(bytes.subarray(base).equals(expected), "wrong pending destination or value");
  runs++;
}
const separatorMessage = Buffer.from("invalid numeric separator");
const beforeSeparator = runs;
let badSeparators = 0;
for (const digit of "0123456789ABCDEFabcdef") {
  const input = { fn: separator, digit, radix: 16n };
  run(0n, separatorMessage, 0n, [], 0, false, -1n, input);
  run(0n, separatorMessage, 0n, [], 0, false, -1n, { ...input, limit: 7n, valid: true });
}
for (const [digit, radix] of [["0", 2n], ["1", 2n], ["7", 8n], ["9", 10n],
                              ["A", 10n], ["f", -1n], ["0", 0n], ["F", (1n << 63n) - 1n]]) {
  const input = { fn: separator, digit, radix };
  run(-1n, separatorMessage, -1n, [], 0, false, -1n, input);
  run(1n, separatorMessage, 2n, [2], 0, false, -1n, input);
  run(1n, separatorMessage, 0n, [1], 1, true, -1n, input);
  run(depth, separatorMessage, 0n, mixed, 1, false, -1n, input);
  run(8n, separatorMessage, 0n, alternating, sequence, true, -1n, input);
}
for (const at of [0n, 9n]) {
  run(0n, separatorMessage, 0n, [], 0, false, -1n, { fn: separator, digit: "2", radix: 8n, at });
}
assert.equal(badSeparators, 2);
assert.equal(runs - beforeSeparator, 146);
console.log("lex_separator traps outside the preceding byte range", badSeparators);
const writableMessage = Buffer.from("writable reference may invalidate a comparison that relies on a non-negative binding");
let badWritable = 0;
const beforeWritable = runs;
for (const watch of [-1n, -(1n << 63n)]) {
  const variable = { fn: writable, root: 2n, watch, use: 0n };
  for (const use of [0n, 2n, (1n << 63n) - 1n]) {
    const input = { ...variable, use };
    run(-1n, writableMessage, -1n, [], 0, false, -1n, input);
    run(1n, writableMessage, 2n, [2], 0, false, -1n, input);
    run(1n, writableMessage, 0n, [1], 1, true, -1n, input);
    run(depth, writableMessage, 0n, mixed, 1, false, -1n, input);
    run(8n, writableMessage, 0n, alternating, sequence, true, -1n, input);
  }
  for (const root of [-1n, 0n, 1n, 3n, (1n << 63n) - 1n]) {
    run(0n, writableMessage, 0n, [], 0, false, -1n, { ...variable, root, outcome: "skip" });
  }
  run(0n, writableMessage, 0n, [], 0, false, -1n, { ...variable, use: -1n, outcome: "skip" });
  for (const index of [2n, (1n << 63n) - 1n]) {
    run(0n, writableMessage, 0n, [], 0, false, -1n, { ...variable, index, outcome: "trap" });
  }
}
assert.equal(badWritable, 4);
assert.equal(runs - beforeWritable, 72);
console.log("check_named_writable traps on a bad variable lookup", badWritable);
const relyMessage = Buffer.from("comparison relies on a non-negative binding already exposed through a writable reference");
let badRely = 0;
const beforeRely = runs;
for (const watch of [-1n, -(1n << 63n)]) {
  const variable = { fn: rely, root: 2n, watch, writable: 0n, use: -1n };
  for (const [writable, use] of [[0n, -1n], [2n, 5n], [(1n << 63n) - 1n, -(1n << 63n)]]) {
    const input = { ...variable, writable, use };
    run(-1n, relyMessage, -1n, [], 0, false, -1n, input);
    run(1n, relyMessage, 2n, [2], 0, false, -1n, input);
    run(1n, relyMessage, 0n, [1], 1, true, -1n, input);
    run(depth, relyMessage, 0n, mixed, 1, false, -1n, input);
    run(8n, relyMessage, 0n, alternating, sequence, true, -1n, input);
  }
  for (const root of [-(1n << 63n), -1n, 0n, 1n, 3n, (1n << 63n) - 1n]) {
    run(0n, relyMessage, 0n, [], 0, false, -1n, { ...variable, root, outcome: "skip" });
  }
  for (const use of [-1n, 0n, 5n]) {
    run(0n, relyMessage, 1n, [], 0, false, -1n, { ...variable, writable: -1n, use, outcome: "skip" });
  }
  for (const index of [2n, (1n << 63n) - 1n]) {
    run(0n, relyMessage, 0n, [], 0, false, -1n, { ...variable, index, outcome: "trap" });
  }
}
assert.equal(badRely, 4);
assert.equal(runs - beforeRely, 78);
console.log("check_nonnegative_rely traps before copying an invalid variable", badRely);
const referenceMessage = Buffer.from("cannot reference a resizable value nested in a variable-size prefix or an ADT payload; reference the owning variable instead");
let badReference = 0;
const beforeReference = runs;
for (const type of [13, 30, 127]) {
  const input = { fn: reference, node: 2n, type };
  run(-1n, referenceMessage, -1n, [], 0, false, -1n, input);
  run(1n, referenceMessage, 2n, [2], 0, false, -1n, input);
  run(1n, referenceMessage, 0n, [1], 1, true, -1n, input);
  run(depth, referenceMessage, 0n, mixed, 1, false, -1n, input);
  run(8n, referenceMessage, 0n, alternating, sequence, true, -1n, input);
  for (const skip of [{ node: -1n }, { render: true }, { cachedClass: 2 }, { type: 12 }, { kind: 17 }]) {
    run(0n, referenceMessage, 0n, [], 0, false, -1n, { ...input, ...skip, outcome: "skip" });
  }
  for (const node of [3n, (1n << 63n) - 1n]) {
    run(0n, referenceMessage, 0n, [], 0, false, -1n, { ...input, node, render: true, outcome: "trap" });
  }
}
assert.equal(badReference, 6);
assert.equal(runs - beforeReference, 45);
console.log("check_require_referenceable traps outside node rows", badReference);
const slotMessage = Buffer.from("non-fixed storage requires explicit copy when passed or stored by value");
let badSlot = 0;
const beforeSlot = runs;
for (const [expected, type] of [[13, 30], [31, 13], [22, 21]]) {
  const input = { fn: slotValue, node: 2n, type, expected };
  run(-1n, slotMessage, -1n, [], 0, false, -1n, input);
  run(1n, slotMessage, 2n, [2], 0, false, -1n, input);
  run(1n, slotMessage, 0n, [1], 1, true, -1n, input);
  run(depth, slotMessage, 0n, mixed, 1, false, -1n, input);
  run(8n, slotMessage, 0n, alternating, sequence, true, -1n, input);
  for (const skip of [{ node: -1n }, { expected: -1 }, { reachable: false }, { expectedClass: 1 }, { valueClass: 1 },
                      { expected: 12 }, { type: 12 }, { kind: 1 }]) {
    run(0n, slotMessage, 0n, [], 0, false, -1n, { ...input, ...skip, outcome: "skip" });
  }
  for (const o of [{ expected: 32, outcome: 2736 }, { node: 3n, outcome: 2638 }]) {
    run(0n, slotMessage, 0n, [], 0, false, -1n, { ...input, ...o });
  }
}
assert.equal(badSlot, 6);
assert.equal(runs - beforeSlot, 54);
console.log("check_slot_value traps at the expected row and invalid node", badSlot);
assert.equal(badTargets, 32);
console.log("validation_thread_call_target traps outside the selected tables", badTargets);
assert.equal(currentTraps, 32);
console.log("parse_angle_end traps on missing current rows", currentTraps);
assert.equal(reloadTraps, 40);
console.log("parse_angle_end traps on short refresh slices", reloadTraps);
assert.equal(advanceTraps, 32);
console.log("parse_angle_end traps on bad next indices", advanceTraps);
assert.equal(spanTraps, 8);
console.log("parse_ns_error traps on malformed name spans", spanTraps);
assert.equal(traps, 8);
console.log("parse_error traps outside its cursor condition", traps);
console.log("diagnose_at matched", runs, "calls, including positive-depth controls");
