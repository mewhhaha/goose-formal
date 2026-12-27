// Exercise the real append and forwarding helpers of each optimized writer.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { expose } from "./expose.mjs";

const raw = readFileSync(0);
const index = Number(process.argv[2]);
const mod = new WebAssembly.Module(
  expose(expose(expose(expose(raw, index), 0, 3, "s"), 10, 3, "l"), 11, 3, "a"));
const imports = {};
for (const {module, name} of WebAssembly.Module.imports(mod)) {
  (imports[module] ??= {})[name] = () => { throw Error("unexpected import " + name); };
}
const { x: write, memory, s: sp, l: limit, a: aliases } = new WebAssembly.Instance(mod, imports).exports;
const page = memory.grow(1) * 65536;
const frame = page + 64, header = page + 259, view = page + 513, data = page + 1029;
const mem = Buffer.from(memory.buffer), expected = Buffer.alloc(mem.length);
sp.value = frame;
assert.equal(aliases.value, 0);

const name = process.argv[3];
const thread = name === "cc_thread_emit_image", stage = name === "cc_stage_caught";
assert(thread || stage || name === "cache_append_int_field");
const scratch = thread ? 160 : stage ? 64 : 48;
limit.value = frame + scratch;

function render(id, value, packet, tag) {
  if (stage) {
    return Buffer.from(
      `for(int g_k=0;g_k<${id};g_k++){GRegion *g_r=g_stage_regions[g_k];if(!g_r)continue;int g_nested=0;\n` +
      `for(int g_j=0;g_j<${id};g_j++)if(g_stage_regions[g_j] && g_stage_selves[g_j]==g_stage_headers[g_k])g_nested=1;\n` +
      "if(g_nested)continue;unsigned char *g_t=g_stage_tops[g_k];GImage g_d;memcpy(&g_d,g_address(g_stage_headers[g_k]),sizeof g_d);\n" +
      "if(g_d.region==g_r && g_d.end>g_t)g_t=g_d.end;if(g_r->stack.top>g_t)g_r->stack.top=g_t;}\n"
    );
  }
  if (thread) {
    return Buffer.from(`g_image_write_${id}(g_transfer_append(&g_packet${packet},g_image_size_${id}(g_ref(&g_v${value}))),g_ref(&g_v${value}));\n`);
  }
  return Buffer.concat([tag, Buffer.of(61), Buffer.from(id.toString(10)), Buffer.of(10)]);
}

function check(values, tag, prefix) {
  const [id, value, packet] = values;
  const text = render(id, value, packet, tag);
  const dst = data + prefix, end = dst + text.length, pool = dst + (thread ? 405 : stage ? 542 : tag.length + 66);
  mem.fill(0xa5, page);
  mem.fill(0, header, header + 24);
  mem.writeUInt32LE(data, header);
  mem.writeUInt32LE(prefix, header + 4);
  mem.writeUInt32LE(pool, header + 8);
  mem.writeUInt32LE(dst, pool);
  mem.writeUInt32LE(data, pool + 8);
  if (stage) mem.writeBigInt64LE(id, view + 204);
  else tag.copy(mem, view);
  for (let i = 0; i < prefix; ++i) mem[data + i] = 17 + 53 * i;
  mem.copy(expected);
  expected.set(text, dst);
  const fields = thread ? [id, packet, id, value, value] : stage ? [id, id] : [id];
  fields.forEach((v, i) => {
    const digits = Buffer.from(v.toString(10));
    expected.set(digits, frame + 32 * (i + 1) - digits.length);
  });
  expected.writeUInt32LE(end, pool);
  expected.writeUInt32LE(end - data, header + 4);
  const input = BigInt(tag.length) << 32n | BigInt(view);
  const args = thread ? [header, ...values] : stage ? [view, header] : [header, input, id];
  assert.equal(write(...args), undefined);
  assert.equal(memory.buffer, mem.buffer);
  assert.equal(sp.value, frame);
  assert.equal(limit.value, frame + scratch);
  assert.equal(aliases.value, 0);
  assert.deepEqual(mem.subarray(dst, end), text);
  assert.deepEqual(mem.subarray(frame, frame + scratch), expected.subarray(frame, frame + scratch));
  assert(mem.equals(expected), "unexpected memory change");
}

const min = -(1n << 63n), max = -min - 1n;
const values = new Set([min, min + 1n, -1n, 0n, 1n, max - 1n, max]);
for (let power = 1n; power <= max; power *= 10n) {
  for (const delta of [-1n, 0n, 1n]) {
    values.add(power + delta);
    values.add(-power - delta);
  }
}
const tags = [Buffer.alloc(0), Buffer.from("target"), Buffer.of(0xff, 0, 61, 10, 0x80)];
const all = [...values];
let cases = 0;
for (let i = 0; i < all.length; ++i) {
  // Rotate the signed edge cases so a swapped argument changes the output.
  const args = [all[i], all[(i + 17) % all.length], all[(i + 75) % all.length]];
  for (const tag of thread || stage ? [tags[0]] : tags) {
    for (const prefix of [0, 17]) {
      check(args, tag, prefix);
      ++cases;
    }
  }
}
console.log(name, "matched", cases, "appends including scratch bytes");
