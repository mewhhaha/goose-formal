// Exercise the complete -O2 caller, including the recursive cleanliness check.
// The Bend step laws stop earlier. A wrong answer must be observed without a trap.
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {expose} from "./expose.mjs";

const {sha, index, edits} = JSON.parse(readFileSync(0));
const wasm = readFileSync(process.argv[2]);
assert.equal(createHash("sha256").update(wasm).digest("hex"), sha);
const block = {kind: 11, first: 1};
const wrapper = {kind: 37, left: 2};
const push = {kind: 20, symbol: 0, first: 3};
const receiver = {kind: 17, symbol: 2};
const deref = {kind: 18, integer: 23, left: 4};
const two = [block, {...wrapper, next: 4}, push, receiver, {...push, first: 5}, {...receiver, symbol: 3}];
const cases = {
  negative: {body: -1, nodes: []},
  other: {nodes: [{kind: 12, first: 99}]},
  empty: {nodes: [{kind: 11}]},
  absent: {nodes: [block, {kind: 37}]},
  wrongKind: {nodes: [block, wrapper, {kind: 12, symbol: 99}]},
  noSymbol: {nodes: [block, wrapper, {kind: 20}]},
  nonBuiltin: {nodes: [block, wrapper, {...push, symbol: 2, first: 99}]},
  notPush: {nodes: [block, wrapper, {...push, symbol: 1, first: 99}]},
  noFirst: {nodes: [block, wrapper, {kind: 20, symbol: 0}]},
  notName: {nodes: [block, wrapper, push, {kind: 12, symbol: 99}]},
  addressed: {nodes: [block, wrapper, push, receiver], flags: 4},
  direct: {nodes: [block, {...push, first: 2}, receiver], result: 2},
  wrapped: {nodes: [block, wrapper, push, receiver], result: 2},
  indirect: {nodes: [block, wrapper, push, deref, receiver], result: 2},
  // Expression 2 points to the non-call at 0. Statement 1 points to a
  // direct push at 3. Only the latter reaches the name at 4.
  advance: {nodes: [block, {...wrapper, next: 3}, {kind: 12, next: 0, symbol: 99},
                   {...push, first: 4}, receiver], result: 2},
  // In both cases the first candidate must give way to the second.
  // The addressed receiver fails before the recursive helper. The
  // assignment invalidates only sym 2 inside that helper.
  afterReceiver: {nodes: two, flags: 4, result: 3},
  afterClean: {nodes: [...two.slice(0, 4), {...two[4], next: 6}, two[5],
    {kind: 36, left: 7}, receiver], result: 3},
  // A return elsewhere in the block makes the recursive check fail.
  unclean: {nodes: [block, {...wrapper, next: 4}, push, receiver, {kind: 33}]},
};

function compile(bytes) {
  const exposed = expose(expose(expose(bytes, index), 11, 3, "a"), 0, 3, "s");
  return new WebAssembly.Module(exposed);
}

function run(module, suite) {
  const imports = {};
  for (const dep of WebAssembly.Module.imports(module)) {
    (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
  }
  const {x, a, s, memory} = new WebAssembly.Instance(module, imports).exports;
  const stack = s.value;
  assert.equal(a.value, 0);
  const p = memory.grow(1) * 65536 + 31;
  const mem = Buffer.from(memory.buffer);
  const o = p + 513, symbols = p + 1203, types = p + 1705, facts = p + 1951, data = p + 2103;
  function table(offset, header, address, count) {
    mem.writeUInt32LE(header, p + offset);
    mem.writeUInt32LE(address, header);
    mem.writeUInt32LE(count, header + 4);
    mem.writeUInt32LE(0, header + 20);
  }
  for (const [label, {nodes, body = 0, flags = 0, result = -1}] of Object.entries(suite)) {
    mem.fill(0, p);
    table(16, p + 733, data, nodes.length);
    table(20, p + 813, types, 1);
    table(48, p + 893, symbols, 4);
    mem.writeUInt32LE(facts, o);
    mem.writeUInt32LE(4, o + 4);
    mem.writeUInt32LE(flags, facts + 2 * 16);
    mem.writeBigInt64LE(5n, types);
    for (let i = 0; i < 2; i++) {
      mem.writeBigInt64LE(64n, symbols + i * 112 + 40);
      mem.writeBigInt64LE(24n + BigInt(i), symbols + i * 112 + 72);
    }
    nodes.forEach(({kind, integer = 0, first = -1, next = -1, left = -1, symbol = -1}, i) => {
      const row = data + 64 * i;
      mem.fill(255, row + 20, row + 64);
      mem.writeBigInt64LE(BigInt(integer), row);
      mem.writeInt32LE(kind, row + 16);
      mem.writeInt32LE(first, row + 24);
      mem.writeInt32LE(next, row + 32);
      mem.writeInt32LE(left, row + 36);
      mem.writeInt32LE(symbol, row + 52);
    });
    const before = Buffer.from(mem.subarray(p));
    for (const unused of [-1n, 123n]) {
      assert.equal(x(p, o, BigInt(body), unused), BigInt(result), label);
      assert.equal(a.value, 0);
      assert.equal(s.value, stack);
      assert.equal(memory.buffer, mem.buffer);
      assert.deepEqual(mem.subarray(p), before, label);
    }
  }
}

const original = compile(wasm);
run(original, cases);
// An out-of-bounds index must abort if evaluation reaches its load.
// A fresh instance isolates the stack frame abandoned by each abort.
const invalid = {
  body: [],
  statement: [block],
  call: [block, wrapper],
  symbol: [block, wrapper, {...push, symbol: 99}],
  first: [block, wrapper, push],
  next: [block, {...wrapper, next: 99}, {kind: 12}],
};
for (const [label, nodes] of Object.entries(invalid)) {
  assert.throws(() => run(original, {[label]: {nodes}}), /^Error: abort$/, label);
}

for (const [label, changes] of Object.entries(edits)) {
  const changed = Buffer.from(wasm);
  for (const [position, old, replacement] of changes) {
    assert.equal(changed[position], old);
    changed[position] = replacement;
  }
  if (label === "rename") {
    run(compile(changed), cases);
  } else {
    const name = label === "wrong" ? "advance" : "wrapped";
    run(compile(changed), {[label]: {...cases[name], result: -1}});
  }
}
console.log("Passed", 2 * Object.keys(cases).length, "complete caller runs,", Object.keys(invalid).length,
            "required bounds failures, a register rename and",
            Object.keys(edits).length - 1, "wrong-result controls");
