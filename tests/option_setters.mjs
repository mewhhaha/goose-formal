// Run the unchanged setters on their own names, near misses and unknown
// texts. The expected values and messages come from the Goose source.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { expose } from "./expose.mjs";

const dir = process.argv[2];
const file = name => readFileSync(join(dir, name));
const {function: name, wasm, signature} = JSON.parse(file("receipt.json"));
const marker = "fn " + name + "(";
const text = Object.values(JSON.parse(file("Sources.json"))).find(s => s.includes(marker));
const body = /^[^{]*\{([^]*?)\n\}/.exec(text.slice(text.indexOf(marker)))[1];

const message = /driver_error\("([^"]*)"\); o\.bad = true;/.exec(body)[1];
const target = body.includes("o.target_set = true;");
const values = new Map();
let option;
for (const [, tests, field, value] of body.matchAll(/if (same_bytes[^{]*)\{ o\.(\w+) = (\d+); \}/g)) {
  assert.equal(option ??= field, field);
  for (const [, word] of tests.matchAll(/same_bytes\(v, "([^"]*)"\)/g)) {
    if (!values.has(word)) values.set(word, BigInt(value));
  }
}
const fields = Object.fromEntries(signature.projected.observed.map(f => [f.name, f.offset]));
assert.deepEqual(Object.keys(fields).sort(), ["bad", option, ...target ? ["target_set"] : []].sort());

const module = new WebAssembly.Module(expose(file("Module.wasm"), wasm.function_index));
const imports = {}, observed = [];
for (const {module: namespace, name} of WebAssembly.Module.imports(module)) {
  (imports[namespace] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
let onwrite = () => {};
for (const channel of ["stdout", "stderr"]) {
  imports.env["gs_os_write_" + channel] = view => {
    const at = Number(BigInt.asUintN(32, view)), size = Number(BigInt.asUintN(64, view) >> 32n);
    observed.push([channel, Buffer.from(api.memory.buffer, at, size).toString("latin1")]);
    onwrite();
  };
}
const api = new WebAssembly.Instance(module, imports).exports;
const base = api.memory.grow(1) * 65536;
const memory = Buffer.from(api.memory.buffer);
const size = signature.projected.bytes;
assert(memory.length === base + 65536);

const words = [...values.keys()];
const inputs = new Set(["", "\0", "\xff".repeat(300), message, ...words, "--" + words[0]]);
for (const word of words) {
  inputs.add(word.slice(1));
  inputs.add(word.slice(0, -1));
  inputs.add(word + "\0");
  inputs.add(word.toUpperCase());
  for (let i = 0; i < word.length; i++) {
    inputs.add(word.slice(0, i) + String.fromCharCode(word.charCodeAt(i) ^ 128) + word.slice(i + 1));
  }
}
const count = {accepted: 0, rejected: 0};
for (const input of inputs) {
  for (const [old, fill, record] of [[0n, 0, 1024], [-(1n << 63n), 0xa7, 111], [(1n << 63n) - 1n, 0xff, 65536 - 301 - size]]) {
    for (const bad of [0, 1]) {
      memory.fill(fill, base);
      // The text ends with the memory.
      const start = memory.length - input.length;
      memory.write(input, start, "latin1");
      memory.writeBigInt64LE(old, base + record + fields[option]);
      memory[base + record + fields.bad] = bad;
      if (target) memory[base + record + fields.target_set] = bad;
      const expected = Buffer.from(memory), at = base + record;
      const value = values.get(input);
      if (target) expected[at + fields.target_set] = 1;
      observed.length = 0;
      // The message is complete before the option is marked as rejected.
      onwrite = () => assert(memory.equals(expected), input + " changed memory before the message");
      const settled = Buffer.from(expected);
      if (value !== undefined) settled.writeBigInt64LE(value, at + fields[option]);
      else settled[at + fields.bad] = 1;
      assert.equal(api.x(at, (BigInt(input.length) << 32n) | BigInt(start)), undefined);
      assert(memory.equals(settled), JSON.stringify(input));
      assert.deepEqual(observed, value !== undefined ? [] :
        [["stderr", "goosew: "], ["stderr", message], ["stderr", "\n"]]);
      count[value !== undefined ? "accepted" : "rejected"]++;
    }
  }
}
assert.equal(count.accepted, words.length * 6);
console.log(`${name} passed ${count.accepted} accepted and ${count.rejected} rejected calls`);
