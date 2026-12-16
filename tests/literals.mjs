// Scan the original spellings in one stream. Give each growing array
// disjoint preallocated storage and check the resulting raw Token rows.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const [path, wasm] = process.argv.slice(2);
const report = JSON.parse(readFileSync(path));
let code = readFileSync(wasm);
assert.equal(createHash("sha256").update(code).digest("hex"), report.wasm_sha256);
// Run the actual global initializers without invoking the compiler driver.
assert.ok(report.main < 128);
const tail = Buffer.from([0x10,report.main,0x0b,0x20,0,0x24,0,0x0b]);
const call = code.indexOf(tail);
assert.ok(call > 0 && code.lastIndexOf(tail) === call);
code.fill(1, call, call+2);
code = expose(code, report.body.function_index);
const module = new WebAssembly.Module(code);
const imports = {};
for (const dep of WebAssembly.Module.imports(module)) {
  (imports[dep.module] ??= {})[dep.name] = () => { throw Error(dep.name); };
}
const api = new WebAssembly.Instance(module, imports).exports;
api._start();
const samples = Object.values(report.sites).map(([text, value]) => [text, BigInt(value)]);
const boundary = [0n, 1n, 10n**18n-1n, 10n**18n, (1n<<63n)-1n, 1n<<63n, (1n<<64n)-1n, 1n<<64n, (1n<<65n)+1n];
for (const n of boundary) {
  samples.push([n.toString(),n], ["0X"+n.toString(16).toUpperCase(),n], ["0_"+n,n]);
}
const data = Buffer.from(samples.map(([s]) => s).join(" "));
const bytes = (samples.length+1)*32;
const page = api.memory.grow(Math.ceil((data.length+bytes+16384)/65536))*65536;
const p = page + 3;
let m = Buffer.from(api.memory.buffer);
const cursor = p+448;
const tokens = p+8192;
const text = tokens+bytes+128;
const messages = p+2048;
const diagnostics = p+4096;
function header(field, h, addr, size, capacity) {
  const put = (at, v) => m.writeUInt32LE(v,at);
  const pool = addr+capacity;
  put(p+field,h);
  put(h,addr);
  put(h+4,size);
  put(h+8,pool);
  put(pool,addr);
  put(pool+8,addr);
}
header(0,p+544,text,data.length,data.length);
header(4,p+576,messages,0,1024);
header(8,p+608,p+1024,0,0);
header(12,p+640,tokens,0,bytes);
header(52,p+672,diagnostics,0,2048);
data.copy(m,text);
m.writeBigInt64LE(BigInt(data.length),cursor+16);
m.writeBigInt64LE(1n,cursor+24);
m[cursor+49]=1;
api.x(p,cursor);
m = Buffer.from(api.memory.buffer);
assert.equal(m.readUInt32LE(p+644),samples.length+1);
assert.deepEqual(m.subarray(text,text+data.length),data);
let pos=0, errors=0;
for (const [i,[spelling,n]] of samples.entries()) {
  const at=tokens+i*32;
  assert.equal(m.readBigUInt64LE(at),BigInt.asUintN(64,n),spelling);
  assert.equal(m.readInt32LE(at+8),pos);
  assert.equal(m.readInt32LE(at+12),pos+spelling.length);
  assert.equal(m[at+30],2);
  assert.equal(m[at+31],Number(BigInt.asUintN(64,n)>>63n));
  if (n >= 1n<<64n) {
    const diag=diagnostics+64*errors++;
    assert.equal(m.readBigInt64LE(diag+8),BigInt(pos));
    const msg=messages+Number(m.readBigInt64LE(diag+40));
    assert.equal(m.toString("utf8",msg,msg+Number(m.readBigInt64LE(diag+48))),"integer literal exceeds u64");
  }
  pos+=spelling.length+1;
}
assert.equal(m[tokens+bytes-2],0);
assert.equal(m.readUInt32LE(p+676),errors);
console.log("Passed",samples.length,"literal spellings including",errors,"overflow diagnostics.");
