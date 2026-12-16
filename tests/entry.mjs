// Leave _start, main and all their helpers unchanged. Replace the driver
// with controlled outcomes to observe memory and the host exit argument.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const [path, wasm] = process.argv.slice(2);
const report = JSON.parse(readFileSync(path));
const original = readFileSync(wasm);
const sha = bytes => createHash("sha256").update(bytes).digest("hex");
assert.equal(sha(original), report.wasm_sha256);
const globals = Array.from({length: 12}, (_, i) => String.fromCharCode(65+i));

function constant(value) {
  const code = [0x42];
  while (true) {
    const byte = Number(value & 127n);
    value >>= 7n;
    if (value === (byte & 64 ? -1n : 0n)) return [...code, byte];
    code.push(byte | 128);
  }
}

function snapshot(api) {
  const memory = Buffer.from(api.memory.buffer);
  return {
    pages: memory.length / 65536,
    globals: globals.map(name => api[name].value >>> 0),
    memory_sha256: sha(memory),
  };
}

function check(value, returns = false) {
  const {instruction_offset: start, end_offset: end} = report.driver;
  let code = Buffer.from(original);
  assert.equal(code[end-1], 0x0b);
  const stub = value === null ? [0x00] : constant(value);
  assert.ok(start + stub.length < end);
  code.fill(1, start, end-1);
  code.set(stub, start);
  for (const [i, name] of globals.entries()) code = expose(code, i, 3, name);
  const module = new WebAssembly.Module(code);
  const imports = {};
  for (const dep of WebAssembly.Module.imports(module)) {
    (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
  }
  const exit = new Error("host exit");
  const calls = [];
  imports.goose.exit = status => {
    calls.push(status);
    if (!returns) throw exit;
  };
  const api = new WebAssembly.Instance(module, imports).exports;
  assert.deepEqual(snapshot(api), report.startup.initial);
  assert.throws(() => api._start(), returns || value === null
    ? WebAssembly.RuntimeError : error => error === exit);
  assert.deepEqual(calls, value === null ? [] : [Number(BigInt.asIntN(32, value))]);
  assert.deepEqual(snapshot(api), report.startup.entry);
}

for (const n of [0n, 1n, -1n, 0x80000000n, (1n<<32n)+17n, -(1n<<63n), (1n<<63n)-1n]) check(n);
check(7n, true);
check(null);
console.log("Matched both memory images and all globals for 7 statuses, a returning host and a driver trap.");
