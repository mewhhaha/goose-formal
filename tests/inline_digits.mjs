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
const storage = name === "cc_storage_type", declarations = name === "ci_emit_type_decls";
const sized = name === "cache_append_field";
assert(thread || stage || storage || declarations || sized || name === "cache_append_int_field");
const scratch = thread || declarations ? 160 : stage || storage ? 64 : 48;
limit.value = frame + scratch;

function render(id, value, packet, tag) {
  if (declarations) {
    return Buffer.from(
      `static int64_t g_image_size_${id}(GRef);\n` +
      `static const uint8_t *g_image_skip_${id}(const uint8_t*);\n` +
      `static uint8_t *g_image_write_${id}(uint8_t*,GRef);\n` +
      `static const uint8_t *g_image_unpack_${id}(GRef,const uint8_t*);\n` +
      `static const uint8_t *g_image_read_${id}(GRef,const uint8_t*,int64_t);\n`
    );
  }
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

// Independently model both inlined type tests. A valid relative width
// is multiplied in i64. Observe wrapping separately from the source
// theorem, which requires the product to fit when this arm is taken.
const storagePaths = new Set();
function storageType(id, width, count) {
  const types = page + 1901, items = page + 2005;
  const rows = [[7n, 0n], [7n, width], [6n, 5n], [7n, -1n]];
  mem.writeUInt32LE(types, view + 20);
  mem.fill(0, types, types + 24);
  mem.writeUInt32LE(items, types);
  mem.writeUInt32LE(count, types + 4);
  for (let i = 0; i < count; ++i) {
    mem.writeBigInt64LE(rows[i][0], items + i * 180);
    mem.writeBigInt64LE(rows[i][1], items + i * 180 + 88);
  }
  const [kind, size] = id < 0n || id >= BigInt(count) ? [] : rows[Number(id)];
  if (kind !== 7n || size < 0n) {
    storagePaths.add(id < 0n ? "negative" : id >= BigInt(count) ? "past" : kind !== 7n ? "kind" : "length");
    return [Buffer.from(`g_t${id}`), [null, id]];
  }
  if (size === 0n) {
    storagePaths.add("variable");
    return [Buffer.from("GVarRelative"), []];
  }
  const bits = BigInt.asIntN(64, size * 8n);
  storagePaths.add(bits === size * 8n ? "integer" : "wrapped");
  return [Buffer.from(`uint${bits}_t`), [bits]];
}

function check(values, tag, prefix, count = 4, payload) {
  const [id, value, packet] = values;
  mem.fill(0xa5, page);
  const body = page + 32768;
  const [text, fields] = sized ?
    [Buffer.concat([tag, Buffer.from("=" + payload.length + ":"), payload, Buffer.of(10)]), [payload.length]] :
    storage ? storageType(id, value, count) :
    [render(id, value, packet, tag), declarations ? Array(5).fill(id) :
      thread ? [id, packet, id, value, value] : stage ? [id, id] : [id]];
  const dst = data + prefix, end = dst + text.length;
  const pool = dst + (sized ? tag.length + payload.length + 67 :
    declarations ? 582 : thread ? 405 : stage ? 542 : storage ? 70 : tag.length + 66);
  mem.fill(0, header, header + 24);
  mem.writeUInt32LE(data, header);
  mem.writeUInt32LE(prefix, header + 4);
  mem.writeUInt32LE(pool, header + 8);
  mem.writeUInt32LE(dst, pool);
  mem.writeUInt32LE(data, pool + 8);
  if (stage) mem.writeBigInt64LE(id, view + 204);
  else tag.copy(mem, view);
  if (sized) payload.copy(mem, body);
  for (let i = 0; i < prefix; ++i) mem[data + i] = 17 + 53 * i;
  mem.copy(expected);
  expected.set(text, dst);
  fields.forEach((v, i) => {
    if (v === null) return;
    const digits = Buffer.from(v.toString(10));
    expected.set(digits, frame + 32 * (i + 1) - digits.length);
  });
  expected.writeUInt32LE(end, pool);
  expected.writeUInt32LE(end - data, header + 4);
  const input = BigInt(tag.length) << 32n | BigInt(view);
  const args = sized ? [header, input, BigInt(payload.length) << 32n | BigInt(payload === tag ? view : body)] :
    declarations ? [header, id] : thread ? [header, ...values] : stage ? [view, header] : storage ? [view, header, id] : [header, input, id];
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
if (sized) {
  // Decimal boundaries, raw delimiters, and two views of the same memory.
  for (const tag of tags) {
    for (const prefix of [0, 17]) {
      check([], tag, prefix, 0, tag);
      ++cases;
      for (const n of [0, 1, 2, 9, 10, 11, 99, 100, 101, 255, 256, 999, 1000, 1001, 9999, 10000, 10001]) {
        const payload = Buffer.alloc(n);
        for (let k = 0; k < n; ++k) payload[k] = (k * 53 + n) & 255;
        check([], tag, prefix, 0, payload);
        ++cases;
      }
    }
  }
} else {
  for (let i = 0; i < all.length; ++i) {
    // Rotate the signed edge cases so a swapped argument changes the output.
    const args = [all[i], all[(i + 17) % all.length], all[(i + 75) % all.length]];
    for (const tag of thread || stage || storage || declarations ? [tags[0]] : tags) {
      for (const prefix of [0, 17]) {
        check(args, tag, prefix);
        ++cases;
      }
    }
  }
}
if (storage) {
  for (const prefix of [0, 17]) {
    check([0n, 0n], tags[0], prefix, 0);
    check([2n, 0n], tags[0], prefix);
    check([3n, 0n], tags[0], prefix);
    cases += 3;
    for (const width of new Set([...all, max / 8n, max / 8n + 1n])) {
      check([1n, width], tags[0], prefix);
      ++cases;
    }
  }
  assert.deepEqual(storagePaths, new Set(["negative", "past", "kind", "length", "variable", "integer", "wrapped"]));
}
console.log(name, "matched", cases, "appends including scratch bytes");
