// Assemble the five fixed compiler bodies from Wasm text, independently of
// the byte lists in their laws. An address op "a.*" uses the memory's width.
import assert from "node:assert/strict";

const codes = {
  "unreachable": 0x00, "block": [0x02, 0x40], "loop": [0x03, 0x40], "if": [0x04, 0x40],
  "if.i64": [0x04, 0x7e], "else": 0x05, "end": 0x0b, "return": 0x0f, "i64.reinterpret_f64": 0xbd,
  "memory.size": [0x3f, 0], "memory.grow": [0x40, 0],
  "i32.eqz": 0x45, "i32.lt_s": 0x48, "i32.ge_s": 0x4e, "i32.sub": 0x6b, "i32.and": 0x71, "i32.or": 0x72,
  "i64.eqz": 0x50, "i64.lt_s": 0x53, "i64.le_u": 0x58, "i64.add": 0x7c, "i64.sub": 0x7d,
  "i64.and": 0x83, "i64.or": 0x84, "i64.shl": 0x86, "i64.shr_u": 0x88,
  "i32.wrap_i64": 0xa7, "i64.extend_i32_u": 0xad,
};
const indexed = {"br": 0x0c, "br_if": 0x0d, "local.get": 0x20, "local.set": 0x21, "local.tee": 0x22,
                 "global.get": 0x23, "global.set": 0x24};
const addressed = {
  "a.eqz": [0x45, 0x50], "a.eq": [0x46, 0x51], "a.lt_u": [0x49, 0x54], "a.gt_u": [0x4b, 0x56],
  "a.ge_u": [0x4f, 0x5a], "a.add": [0x6a, 0x7c], "a.sub": [0x6b, 0x7d], "a.and": [0x71, 0x83],
  "a.shl": [0x74, 0x86], "a.shr_u": [0x76, 0x88],
};

function leb(value, signed) {
  const bytes = [];
  for (let x = BigInt(value);;) {
    const group = Number(x & 127n);
    x >>= 7n;
    const last = signed ? x === ((group & 64) ? -1n : 0n) : x === 0n;
    bytes.push(last ? group : group | 128);
    if (last) return bytes;
  }
}

function assemble(source, wide) {
  const bytes = [];
  const words = source.trim().split(/\s+/);
  const word = () => {
    // Table fields occupy whole address-sized words.
    // A pair gives one value for each width.
    const pair = words.shift().split(":");
    const text = pair[wide ? pair.length - 1 : 0];
    return text.startsWith("w") ? BigInt(text.slice(1)) * (wide ? 8n : 4n) : BigInt(text);
  };
  while (words.length) {
    const op = words.shift();
    if (op in codes) bytes.push(...[codes[op]].flat());
    else if (op in indexed) bytes.push(indexed[op], ...leb(word(), false));
    else if (op in addressed) bytes.push(addressed[op][Number(wide)]);
    else if (op === "i32.const") bytes.push(0x41, ...leb(word(), true));
    else if (op === "i64.const") bytes.push(0x42, ...leb(word(), true));
    else if (op === "a.const") bytes.push(wide ? 0x42 : 0x41, ...leb(word(), true));
    else if (op === "a.load") bytes.push(wide ? 0x29 : 0x28, wide ? 3 : 2, ...leb(word(), false));
    else if (op === "a.store") bytes.push(wide ? 0x37 : 0x36, wide ? 3 : 2, ...leb(word(), false));
    // Normalize an address-sized condition to one bit.
    else if (op === "a.truth") bytes.push(...(wide ? [0x50, 0x45] : []));
    else if (op === "a.extend_u") bytes.push(...(wide ? [] : [0xad]));
    else if (op === "a.from_i32") bytes.push(...(wide ? [0xad] : []));
    else assert.fail(`unknown instruction ${op}`);
  }
  return bytes;
}

const I32 = 0x7f, I64 = 0x7e, F64 = 0x7c;
const bodies = {
  cg_allocator_body: {
    params: a => [a], results: a => [a], locals: a => [[2, a]], source: `
      global.get 1 local.set 1
      local.get 1 local.get 0 a.add a.const 7 a.add a.const -8 a.and local.tee 2
      local.get 1 a.lt_u if unreachable end
      local.get 2 memory.size a.const 16 a.shl a.gt_u if
        local.get 2 a.const 16 a.shr_u local.get 2 a.const 65535 a.and a.eqz i32.eqz a.from_i32 a.add
        memory.size a.sub memory.grow a.const -1 a.eq if unreachable end
      end
      local.get 2 global.set 1 local.get 1 end`},
  cg_float_wrap_body: {
    params: () => [F64], results: () => [I64], locals: () => [[3, I64], [1, I32]], source: `
      local.get 0 i64.reinterpret_f64 local.set 1
      local.get 1 i64.const 52 i64.shr_u i64.const 2047 i64.and i32.wrap_i64
      i32.const 1023 i32.sub local.set 4
      local.get 4 i32.const 0 i32.lt_s local.get 4 i32.const 116 i32.ge_s i32.or if.i64 i64.const 0 else
        local.get 1 i64.const 0xfffffffffffff i64.and i64.const 0x10000000000000 i64.or local.set 2
        local.get 4 i32.const 52 i32.lt_s if.i64
          local.get 2 i32.const 52 local.get 4 i32.sub i64.extend_i32_u i64.shr_u
        else
          local.get 2 local.get 4 i32.const 52 i32.sub i64.extend_i32_u i64.shl
        end local.set 3
        local.get 1 i64.const 0 i64.lt_s if.i64 i64.const 0 local.get 3 i64.sub else local.get 3 end
      end end`},
  cg_header_publish_body: {
    params: a => [a, a], results: () => [], locals: a => [[2, a]], source: `
      block loop global.get 11 local.set 2 loop
        local.get 2 a.eqz br_if 2
        local.get 0 local.get 2 a.load w1 local.get 2 a.load w4 a.add a.eq
        local.get 1 a.const w1 a.eq
        local.get 1 a.eqz local.get 2 a.load w5 a.truth i32.and i32.or i32.and if
          local.get 2 a.load w2 local.get 2 a.load w4 a.add local.set 3
          local.get 3 local.get 1 a.add local.get 0 local.get 1 a.add a.load w0 a.store w0
          local.get 3 local.set 0 br 2
        end
        local.get 2 a.load w0 local.set 2 br 0
      end end end end`},
  cg_resolver_body: {
    params: a => [a], results: a => [a], locals: a => [[3, a]], source: `
      local.get 0 global.get 7 a.lt_u local.get 0 global.get 6 a.ge_u i32.or if local.get 0 return end
      global.get 5 local.tee 2 a.eqz if local.get 0 return end
      loop
        local.get 2 local.get 0 a.const 12 a.shr_u a.const 4095:16383 a.and a.const 2:3 a.shl a.add
        a.load w0 local.set 1
        loop
          local.get 1 a.eqz if local.get 0 return end
          local.get 0 local.get 1 a.load w1 local.tee 3 a.ge_u
          local.get 0 local.get 1 a.load w2 a.lt_u i32.and if
            local.get 0 local.get 3 a.sub local.get 1 a.load w3 a.add local.tee 0
            global.get 7 a.lt_u local.get 0 global.get 6 a.ge_u i32.or if local.get 0 return end
            br 2
          end
          local.get 1 a.load w0 local.set 1 br 0
        end
      end
      local.get 0 end`},
  cg_prefix_mapping_body: {
    params: a => [a, a], results: a => [a], locals: a => [[2, a]], source: `
      block loop global.get 11 local.set 2 loop
        local.get 2 a.eqz br_if 2
        local.get 2 a.load w3 a.truth if
          local.get 2 a.load w1 local.set 3
          local.get 0 local.get 3 a.ge_u
          local.get 0 a.extend_u local.get 1 a.extend_u i64.add
          local.get 3 a.extend_u local.get 2 a.load w3 a.extend_u i64.add i64.le_u i32.and if
            local.get 2 a.load w2 local.get 0 local.get 3 a.sub a.add local.set 0 br 3
          end
        end
        local.get 2 a.load w0 local.set 2 br 0
      end end end local.get 0 end`},
};

// Check that the emitted text is also a valid body with its intended type.
function validate(body, code, wide) {
  const address = wide ? I64 : I32;
  const vec = xs => [xs.length, ...xs];
  const section = (id, bytes) => [id, ...leb(bytes.length, false), ...bytes];
  const globals = Array.from({length: 12}, () => [address, 1, wide ? 0x42 : 0x41, 0, 0x0b]);
  const module = Uint8Array.of(
    0, 97, 115, 109, 1, 0, 0, 0,
    ...section(1, [1, 0x60, ...vec(body.params(address)), ...vec(body.results(address))]),
    ...section(3, [1, 0]),
    ...section(5, [1, wide ? 4 : 0, 1]),
    ...section(6, [globals.length, ...globals.flat()]),
    ...section(10, [1, ...leb(code.length, false), ...code]));
  // Older engines have no 64-bit memories. The byte comparison still runs.
  const memory64 = WebAssembly.validate(Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0, 5, 3, 1, 4, 1));
  if (!wide || memory64) assert(WebAssembly.validate(module), "invalid emitted Wasm body");
}

export function fixedWriter(name, wide) {
  const body = bodies[name];
  const address = wide ? I64 : I32;
  const locals = body.locals(address);
  const code = [locals.length, ...locals.flat(), ...assemble(body.source, wide)];
  validate(body, code, wide);
  return code;
}

export const fixedWriters = Object.keys(bodies);
