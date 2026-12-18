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
function functionText(key) {
  const marker = "fn " + key + "(";
  const source = Object.values(sources).find(s => s.includes(marker));
  return source.slice(source.indexOf(marker));
}
function direct(text) {
  const declaration = /^fn \w+\([^)]*\)\s*\{((?:\s*write_std(?:out|err)\((?:"(?:[^"\\]|\\.)*"|\w+)\);)*)\s*\}/.exec(text);
  assert(declaration, name);
  return declaration[1];
}
let body = functionText(name), status;
if (name === "driver_help") {
  const versions = Object.values(sources).flatMap(text =>
    [...text.matchAll(/^let GOOSE_TO_WASM_VERSION = ("[^"]+");$/gm)]);
  assert.equal(versions.length, 1);
  body = body.replace("(GOOSE_TO_WASM_VERSION)", "(" + versions[0][1] + ")");
} else if (name === "guide_usage") {
  body = body.replace("guide_list_topics();", direct(functionText("guide_list_topics")));
} else if (name === "gp_editor_tool") {
  const [, message, code] = /^fn gp_editor_tool\(\) -> i64 \{ driver_error\(("[^"]*")\); return (\d+); \}/.exec(body);
  status = BigInt(code);
  body = "fn wrapper() {" + direct(functionText("driver_error")).replace("(message)", "(" + message + ")") + "}";
}
const writes = [...direct(body).matchAll(/write_(stdout|stderr)\(("(?:[^"\\]|\\.)*"|\w+)\);/g)];
const code = file("Module.wasm");
if (name === "driver_help") {
  // Execute the compiler initializer, skipping only the final call to
  // main. Never seed the descriptor or the bytes from the receipt.
  const main = WebAssembly.Module.imports(new WebAssembly.Module(code))
    .filter(x => x.kind === "function").length;
  assert.ok(main < 128);
  const tail = Buffer.from([0x10, main, 0x0b, 0x20, 0, 0x24, 0, 0x0b]);
  const call = code.indexOf(tail);
  assert.ok(call > 0 && code.lastIndexOf(tail) === call);
  code.fill(0x01, call, call + 2);
}
const exported = expose(code, wasm.function_index);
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
if (name === "driver_help") vm._start();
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
  assert.equal(input === undefined ? vm.x() : vm.x(input), status);
  const expected = writes.map(([, channel, text]) => [channel,
    text.startsWith('"') ? Buffer.from(JSON.parse(text)) : arg]);
  assert.deepEqual(observed, expected);
  assert.equal(vm.s.value, saved);
  assert.equal(vm.memory.buffer, bytes.buffer);
  assert(bytes.equals(copy));
}
console.log(name, cases.length, "cases,", writes.length, "ordered writes per call");
