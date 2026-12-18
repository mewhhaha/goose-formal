// Read the unprocessed Goose text here. The expected writes use neither
// the capture's event tree nor the Wasm data segment's bytes.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

const dir = process.argv[2];
const file = name => readFileSync(join(dir, name));
const {function: name, wasm, signature} = JSON.parse(file("receipt.json"));
const sources = JSON.parse(file("Sources.json"));
const source = Object.values(sources).find(s => s.includes("fn " + name + "("));
const body = source.slice(source.indexOf("fn " + name + "("));
const declaration = /^fn \w+\([^)]*\)\s*\{((?:\s*write_std(?:out|err)\((?:"(?:[^"\\]|\\.)*"|\w+)\);)*)\s*\}/.exec(body);
assert(declaration, name);
const writes = [...declaration[1].matchAll(/write_(stdout|stderr)\(("(?:[^"\\]|\\.)*"|\w+)\);/g)];
const exported = expose(file("Module.wasm"), wasm.function_index);
const module = new WebAssembly.Module(expose(exported, 1, 3, "s"));
const imports = {}, observed = [];
for (const {module: namespace, name} of WebAssembly.Module.imports(module)) {
  (imports[namespace] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
for (const channel of ["stdout", "stderr"]) {
  imports.env["gs_os_write_" + channel] = view => {
    const ptr = Number(BigInt.asUintN(32, view)), size = Number(BigInt.asUintN(64, view) >> 32n);
    assert(ptr + size <= bytes.length);
    observed.push([channel, Buffer.from(bytes.subarray(ptr, ptr + size))]);
  };
}
const {exports: vm} = new WebAssembly.Instance(module, imports);
const bytes = Buffer.from(vm.memory.buffer);
const cases = signature.parameters[0] === 12
  ? [Buffer.alloc(0), Buffer.of(0, 0xff, 0x80, 10), Buffer.from("Goose λ\n"),
     Buffer.from(Array.from({length: 257}, (_, i) => i & 255))]
  : signature.parameters[0] === 5 ? [0n, 1n, -1n, -(1n << 63n), (1n << 63n) - 1n] : [undefined];
for (const arg of cases) {
  const pos = bytes.length - 1 - (arg?.length ?? 0);
  const input = Buffer.isBuffer(arg) ? (BigInt(arg.length) << 32n) | BigInt(pos) : arg;
  if (Buffer.isBuffer(arg)) arg.copy(bytes, pos);
  const saved = vm.s.value, copy = Buffer.from(bytes);
  observed.length = 0;
  assert.equal(input === undefined ? vm.x() : vm.x(input), undefined);
  const expected = writes.map(([, channel, text]) => [channel,
    text.startsWith('"') ? Buffer.from(JSON.parse(text)) : arg]);
  assert.deepEqual(observed, expected);
  assert.equal(vm.s.value, saved);
  assert.equal(vm.memory.buffer, bytes.buffer);
  assert(bytes.equals(copy));
}
console.log(name, cases.length, "cases,", writes.length, "ordered writes per call");
