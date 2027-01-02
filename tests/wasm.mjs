// Call the proven body with the Wasm ABI. For a private function we
// expose an alias in a copy of the export section. Code bytes never change.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { setFlagsFromString } from "node:v8";

import { afterWalk } from "./after_walk.mjs";
import { cachedList } from "./list_cached.mjs";
import { memberLookup } from "./member_lookup.mjs";
import { branchingWalk } from "./branch_walks.mjs";
import { numericTypes } from "./numeric_types.mjs";
import { floatValue } from "./float_value.mjs";
import { floatBits, floatSetter, floatWriter } from "./float_bits.mjs";
import { literalTree } from "./literal_tree.mjs";
import { bottomCheck } from "./bottom.mjs";
import { lengthMinimum, lengthQuery } from "./length_le.mjs";
import { effectRemove } from "./effect_remove.mjs";
import { loopFunctions, loopFunction } from "./loop_functions.mjs";
import { recordWriters, recordWriter } from "./record_writers.mjs";
import { stepWriters, stepWriter } from "./step_writers.mjs";
import { freshRemove } from "./fresh_remove.mjs";
import { prepEvent } from "./prep_event.mjs";
import { daemonSock } from "./daemon_sock.mjs";
import { readRehash } from "./read_rehash.mjs";
import { listRehash, listRebuilds } from "./list_rehash.mjs";
import { countingRow } from "./counting_rows.mjs";
import { skipBody } from "./skip_body.mjs";
import { tokenColumn } from "./token_column.mjs";
import { formatHooks } from "./format_hooks.mjs";
import { recursiveQueries, recursiveQuery } from "./recursive.mjs";
import { floatLiteralTree } from "./float_literal_tree.mjs";
import { floatTree } from "./float_tree.mjs";
import { literalScalar } from "./literal_scalar.mjs";
import { rowSearches, rowSearch } from "./row_search.mjs";
import { constantBound } from "./constant_bound.mjs";
import { spans, compareSlices } from "./span.mjs";
import { rowSlices } from "./row_slices.mjs";
import { classOrdinal, encodeRoot } from "./record_slices.mjs";
import { compareIsland } from "./island_compare.mjs";
import { decodeRoot, decodeSet } from "./stored_records.mjs";
import { namespaceAliases } from "./ns_alias.mjs";
import { resolveComponent } from "./resolve_component.mjs";
import { nestedCalls } from "./nested_calls.mjs";
import { nestedEntry } from "./nested_entry.mjs";
import { heapSearch } from "./heap_search.mjs";
import { deferBody } from "./defer_body.mjs";
import { nestedScans } from "./nested_scans.mjs";
import { checkRowPush } from "./row_push.mjs";
import { declDiverges, guardedWalk, initializer, lifetimeWalk } from "./narrow_walks.mjs";
import { arrayDisjoint, codegenQuery } from "./codegen_queries.mjs";
import { receiverQueries } from "./receiver_queries.mjs";
import { arrayPath, indexKey, lenTarget, recordAnswers } from "./record_answers.mjs";
import { scanPatch } from "./scan_patch.mjs";
import { boundProven } from "./bound_proven.mjs";
import { chooseRecord, scanFlags, storeByte } from "./scan_flags.mjs";
import { fallsThrough, runBranches } from "./fall_through.mjs";
import { placed, recordPositions } from "./record_positions.mjs";
import { byValue, recordValues } from "./record_values.mjs";
import { readyFunctions, readyFunction } from "./ready_functions.mjs";
import { diagnosticDistance } from "./diagnostic_distance.mjs";
import { buildsRecord, builtRecords } from "./built_records.mjs";
import { nameLiteral } from "./name_literal.mjs";
import { scanRegion } from "./scan_region.mjs";
import { boundedLength, byteCursor, cursorMatch } from "./byte_cursor.mjs";
import { cacheRound, fieldOrd, typeHash } from "./cache_round.mjs";
import { cellMasks, dirtyList, idleGrowth, innerRead, islandCount, liveCell, pairWrites, setLive, setRefs } from "./pair_writes.mjs";
import { decimal, helperId } from "./decimal_text.mjs";
import { imageCaller, recursiveLayout } from "./recursive_layout.mjs";
import { byteRecord } from "./byte_record.mjs";
import { frameOwner } from "./frame_owner.mjs";
import { recordImage } from "./record_image.mjs";
import { linearLookup } from "./linear_lookup.mjs";
import { lifetimeRoot, rootClass } from "./lifetime_roots.mjs";
import { expose } from "./expose.mjs";
import { fixedWriter, fixedWriters } from "./fixed_writers.mjs";
import { checkReceiver, checkRecordOutput } from "../tools/receiver.mjs";

// Node 24 can wait forever when it exits after a failed check. A background
// Maglev or Sparkplug job wants a garbage collection from the main thread,
// which waits for that job to end. Changed code has to fail here, so CI meets
// this often.
setFlagsFromString("--no-maglev");
setFlagsFromString("--no-concurrent-sparkplug");

// Reinterpret float results inside Wasm. Passing an f32 to JS first
// could quiet a signaling NaN or change its payload. The tiny adapter
// imports the original function directly and passes the flag through.
function bitResults(fn, wide, record) {
  const section = (id, bytes) => [id, bytes.length, ...bytes];
  const params = record ? [0x7f] : [0x7e, 0x7e];
  const type = result => [0x60, params.length, ...params, 2, result, 0x7f];
  const body = [
    1, 1, 0x7f, // one local to save the flag
    ...params.flatMap((_, i) => [0x20, i]), 0x10, 0, // arguments and call
    0x21, params.length, wide ? 0xbd : 0xbc, 0x20, params.length, 0x0b,
  ];
  const adapter = new WebAssembly.Module(Uint8Array.of(
    0, 97, 115, 109, 1, 0, 0, 0,
    ...section(1, [2, ...type(wide ? 0x7c : 0x7d), ...type(wide ? 0x7e : 0x7f)]),
    ...section(2, [1, 1, 109, 1, 102, 0, 0]), // import m.f
    ...section(3, [1, 1]),
    ...section(7, [1, 1, 120, 0, 1]), // export x
    ...section(10, [1, body.length, ...body]),
  ));
  return new WebAssembly.Instance(adapter, {m: {f: fn}}).exports.x;
}

// Cast the incoming payload in Wasm before the float writer sees it.
function bitInputs(fn, wide) {
  const section = (id, bytes) => [id, bytes.length, ...bytes];
  const type = input => [0x60, 2, 0x7f, input, 0];
  const body = [0, 0x20, 0, 0x20, 1, wide ? 0xbf : 0xbe, 0x10, 0, 0x0b];
  const adapter = new WebAssembly.Module(Uint8Array.of(
    0, 97, 115, 109, 1, 0, 0, 0,
    ...section(1, [2, ...type(wide ? 0x7c : 0x7d), ...type(wide ? 0x7e : 0x7f)]),
    ...section(2, [1, 1, 109, 1, 102, 0, 0]),
    ...section(3, [1, 1]),
    ...section(7, [1, 1, 120, 0, 1]),
    ...section(10, [1, body.length, ...body]),
  ));
  return new WebAssembly.Instance(adapter, {m: {f: fn}}).exports.x;
}

function lebBytes(word, signed = false) {
  // Select the smallest representable width independently of the
  // loop exit, then divide the fixed-width bit pattern into groups.
  const value = signed ? BigInt.asIntN(64, word) : BigInt.asUintN(64, word);
  let groups = 1;
  for (; groups < 10; groups++) {
    const bound = 2n ** BigInt(7 * groups - Number(signed));
    if (value >= -bound && value < bound) break;
  }
  let bits = BigInt.asUintN(7 * groups, value);
  const bytes = [];
  for (let j = 0; j < groups; j++) {
    bytes.push((j + 1 < groups ? 128 : 0) + Number(bits % 128n));
    bits /= 128n;
  }
  return bytes;
}

// Put the instruction bytes emitted by the compiler in an exported
// () -> i32/i64 body. The engine validates both the opcode and immediate.
function runConstant(bits, bytes) {
  const size = bytes.length + 2;  // no locals and a final end
  const module = new WebAssembly.Module(Uint8Array.from([
    0, 97, 115, 109, 1, 0, 0, 0,
    1, 5, 1, 96, 0, 1, bits === 32 ? 0x7f : 0x7e,
    3, 2, 1, 0,
    7, 5, 1, 1, 120, 0, 0,
    10, size + 2, 1, size, 0, ...bytes, 11,
  ]));
  return BigInt(new WebAssembly.Instance(module).exports.x());
}

function checkSliceCount(name, wide, instruction) {
  const size = wide ? 64 : 32;
  const resultBits = name === "ws_len" ? size : 64;
  const mask = (1n << BigInt(size)) - 1n;
  for (const [pointer, count] of [[0n, 1n], [1n, 0n], [65535n, 65536n], [mask, mask >> 1n], [2n, mask]]) {
    let push;
    if (wide) {
      const lanes = Buffer.alloc(16);
      lanes.writeBigUInt64LE(pointer, 0);
      lanes.writeBigUInt64LE(count, 8);
      push = [0xfd, 0x0c, ...lanes];
    } else {
      push = [0x42, ...lebBytes((count << 32n) | pointer, true)];
    }
    const value = runConstant(resultBits, [...push, ...instruction]);
    assert.equal(BigInt.asUintN(resultBits, value), count);
  }
}

function lebVectors(signed) {
  const vectors = [];
  const width = 10;
  const words = new Set([0n, 1n, -1n, -2n, -(2n ** 63n), 2n ** 63n - 1n]);
  for (let k = signed ? 6n : 7n; k <= 63n; k += 7n) {
    for (let d = -2n; d <= 2n; d++) {
      words.add((2n ** k) + d);
      if (signed) words.add(-(2n ** k) + d);
    }
  }
  let seed = 0x194a48n;
  for (let i = 0; i < 128; i++) {
    seed = BigInt.asUintN(64, 6364136223846793005n * seed + 1442695040888963407n);
    words.add(seed);
  }
  for (const word of words) {
    vectors.push([[BigInt.asIntN(64, word)], lebBytes(word, signed)]);
  }
  assert.equal(new Set(vectors.map(([, bytes]) => bytes.length)).size, width);
  return vectors;
}

const dir = process.argv[2];
const { wasm, signature, partial, function: name } = JSON.parse(readFileSync(join(dir, "receipt.json")));
const original = readFileSync(join(dir, "Module.wasm"));
const exported = wasm.exports.includes(name);
const body = exported ? original : expose(original, wasm.function_index);
const sizeHelper = ["wb_u_width", "wb_s_width", "wb_local_len"].includes(name);
const globals = sizeHelper || spans.includes(name) ? expose(body, 1, 3, "p")
  : wasm.scratch_bytes ? expose(body, 0, 3, "s") : body;
const profiled = wasm.empty_pages ? expose(expose(globals, 6, 3, "u"), 8, 3, "a")
  : wasm.spare_bytes || wasm.spare_lengths || wasm.empty_channels || wasm.growth_stride
    ? expose(globals, 11, 3, "a") : globals;
const listed = loopFunctions[name]?.list || listRebuilds.has(name) ? expose(expose(profiled, 3, 3, "n"), 9, 3, "e") : profiled;
// The module of a small example has a fixed end of the stack in place of this variable.
const module = new WebAssembly.Module((wasm.growth_stride || wasm.procedure || wasm.recursive) && wasm.scratch_bytes && !["restart", "hand_over", "inner_mark", "inner_place"].includes(name)
  ? expose(listed, 10, 3, "l") : listed);
const imports = {};
for (const dependency of WebAssembly.Module.imports(module)) {
  (imports[dependency.module] ??= {})[dependency.name] = () => {
    throw Error("unexpected import call " + dependency.name);
  };
}
const instance = new WebAssembly.Instance(module, imports);
const call = instance.exports[exported ? name : "x"];
function hashFields(fields) {
  let h = 1469598103934665603n;
  for (const x of fields) {
    h = BigInt.asUintN(64, (h ^ x) * 0x100000001b3n);
    h ^= h >> 29n;
  }
  return h >> 1n;
}

const ids = [-(1n << 63n), -1n, ...Array.from({length: 256}, (_, i) => BigInt(i)),
  (1n << 53n) + 1n, (1n << 63n) - 1n];
function hash32(data) {
  let hash = 0x811c9dc5n;
  for (const byte of data) hash = BigInt.asUintN(32, (hash ^ BigInt(byte)) * 0x01000193n);
  return hash;
}

// The two interning tables hold one-based row numbers. Exercise the
// inlined hash and equality loops, including wraparound and collisions.
function byteSlots(signature) {
  const keys = [Buffer.alloc(0), Buffer.from([0]), Buffer.from([128, 255]), Buffer.from("signature"),
    Buffer.from(Array.from({length: 33}, (_, i) => 255 - i))];
  let cases = 0, wrapped = false;
  for (const key of keys) {
    for (const [size, collisions, hit] of [[1, 0, false], [4, 0, true], [8, 2, false], [8, 3, true], [32, 2, true]]) {
      const {p, bytes, rows, readOnly} = programTables([], [], []);
      const first = Number(hash32(key) & BigInt(size - 1));
      const slots = Array.from({length: size}, () => ({value: 0}));
      const entries = [], payload = [0x55];
      for (let j = 0; j < collisions + Number(hit); j++) {
        const part = [...key];
        if (j < collisions) {
          if (j === 0 || !part.length) part.push(1);
          else part[j === 1 ? part.length - 1 : 0] ^= 1;
        }
        entries.push({start: payload.length, count: part.length});
        payload.push(...part, 0x66);
        slots[(first + j) % size].value = entries.length;
      }
      const offset = signature ? 0 : 8;
      rows(signature ? 154 : 166, 1201, 16 + offset, entries, [["start", offset], ["count", 8 + offset]]);
      rows(signature ? 158 : 174, 1241, 1, payload.map(value => ({value})), [["value", 0, 8]]);
      rows(signature ? 162 : 170, 1281, 8, slots, [["value", 0]]);
      bytes.set(key, 8001);
      const packed = BigInt(key.length) << 32n | 8001n;
      const expected = (first + collisions) % size;
      readOnly(() => assert.equal(call(p, packed), BigInt(expected)));
      wrapped ||= expected < first;
      cases++;
    }
  }
  assert(wrapped);
  console.log(name, cases, "byte table probes");
}

function identifierKeys() {
  const {p, bytes, readOnly} = programTables([], [], []);
  const base = bytes.length - 16385;
  const tokens = [];
  for (const kind of [0, 1, 2, 255]) {
    for (const id of [-2147483648, -1, 0, 1, 2147483647]) {
      for (const [lo, hi] of [[0, 0], [1, 4], [127, 256], [0, 16385], [16385, 16385],
                             [1, 0], [-1, 1], [1, -1], [0, 16386], [0, 2147483647]]) {
        tokens.push({kind, id, lo, hi});
      }
    }
  }
  const rows = base - tokens.length * 32 - 6;
  bytes.writeUInt32LE(1173, p);
  bytes.writeUInt32LE(1213, p + 12);
  tableHeader(bytes, 1173, base, bytes.length - base);
  tableHeader(bytes, 1213, rows, tokens.length);
  bytes.fill(0x5b, rows, base);
  for (let i = base; i < bytes.length; i++) bytes[i] = Math.imul(i, 97) ^ (i >>> 4);
  tokens.forEach(({kind, id, lo, hi}, i) => {
    bytes.writeInt32LE(lo, rows + 32 * i + 8);
    bytes.writeInt32LE(hi, rows + 32 * i + 12);
    bytes.writeInt32LE(id, rows + 32 * i + 16);
    bytes.writeUInt8(kind, rows + 32 * i + 30);
  });
  assert(wasm.empty_channels);
  let hits = 0, hashes = 0, faults = 0, missing = 0;
  readOnly(() => {
    for (const index of ids) {
      const row = tokens[Number(index)];
      if (row === undefined) {
        assert.equal(call(p, index), 0x011c9dc5n);
        missing++;
      } else if (row.kind === 1 && row.id > 0) {
        assert.equal(call(p, index), -BigInt(row.id));
        hits++;
      } else if (row.lo < 0 || row.hi < row.lo || base + row.hi > bytes.length) {
        assert.throws(() => call(p, index), /unreachable|unexpected import call/);
        faults++;
      } else {
        const data = bytes.subarray(base + row.lo, base + row.hi);
        assert.equal(call(p, index), hash32(data) & 0x7fffffffn);
        hashes++;
      }
    }
  });
  console.log(name, hits, "interned,", hashes, "hashes,", missing, "missing,", faults, "read faults");
}

function tableHeader(bytes, header, data, count) {
  bytes.writeUInt32LE(data, header);
  bytes.writeUInt32LE(count, header + 4);
  bytes.writeUInt32LE(0, header + 20);
}

// Build the compiler's dynamic arrays independently of the captured
// layouts. Put their rows against the end of memory and poison unused fields.
function programTables(nodes, types, symbols, destinations) {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const p = 131, c = 2041;
  let start = bytes.length;
  function rows(field, header, stride, values, fields, owner = p) {
    start -= stride * values.length;
    assert(start >= c + 2000);
    if (header !== null) bytes.writeUInt32LE(header, owner + field);
    tableHeader(bytes, header ?? owner + field, start, values.length);
    bytes.fill(0x5b, start, start + stride * values.length);
    values.forEach((value, i) => {
      for (const [key, offset, width] of fields) {
        if (value[key] === undefined) continue;
        const pos = start + i * stride + offset;
        if (width === 8) bytes.writeUInt8(value[key], pos);
        else if (width === 32) bytes.writeInt32LE(value[key], pos);
        else bytes.writeBigInt64LE(BigInt(value[key]), pos);
      }
    });
  }
  rows(16, 1053, 64, nodes, [["integer", 0], ["flags", 8], ["kind", 16, 32], ["token", 20, 32], ["first", 24, 32], ["last", 28, 32],
                            ["next", 32, 32], ["left", 36, 32], ["right", 40, 32], ["third", 44, 32],
                            ["type", 48, 32], ["symbol", 52, 32], ["scope", 56, 32], ["aux", 60, 32]]);
  rows(20, 1093, 180, types, [["kind", 0], ["element", 8], ["count", 16], ["declaration", 24], ["first", 32],
                               ["flags", 40], ["size", 56], ["array", 72], ["storage", 80], ["linear", 145, 8],
                               ["length", 88], ["pool", 104], ["indexType", 112], ["tail", 128], ["memo", 152],
                               ["memoId", 160, 32], ["memoFlags", 164, 32]]);
  rows(48, 1133, 112, symbols, [["token", 0], ["type", 8], ["node", 16], ["flags", 40], ["next", 48], ["owner", 56], ["index", 72],
                                 ["parent", 96], ["component", 104]]);
  if (destinations) rows(53, 1173, 67, destinations, [["type", 0], ["elements", 24, 8]], c);
  // A function may write to its own stack frame, and with calls to `room` bytes.
  const readOnly = (run, room = 0) => {
    const before = Buffer.from(bytes);
    run();
    assert.equal(instance.exports.memory.buffer, memory);
    assert.equal(instance.exports.a.value, 0);
    const own = Math.max(room, wasm.scratch_bytes ?? 0);
    if (own) {
      const {value} = instance.exports.s;
      assert(value + own <= start);
      bytes.copy(before, value, value, value + own);
    }
    assert(bytes.equals(before));
  };
  return {p, c, bytes, rows, readOnly};
}

const classifiers = {
  check_integer: i => 2n <= i && i <= 9n,
  check_unsigned: i => 6n <= i && i <= 9n,
  check_float: i => i === 10n || i === 11n,
  check_numeric: i => 2n <= i && i <= 11n,
  check_array_member_builtin: i => [2n, 16n, 17n].includes(i) || (23n <= i && i <= 40n),
  life_cautious: i => i !== 2n && i !== 6n,
  parse_assignment: i => [18n, 36n, 45n, 46n].includes(i) || (26n <= i && i <= 33n),
};
const requiredRows = ["life_is_ref", "life_plain_ref", "life_type_plain_ref_or_slice", "validation_varint", "cc_packed_pool_ref"];
const guardedRows = ["cg_local_slot_type", "opt_is_rec_pure_type",
                     "cg_relative_type", "cc_relative_cell", "cg_aggregate", "cc_aggregate",
                     "cg_scalar_type", "cg_scalar_slot_type", "cc_value_form", "cg_encoded_scalar",
                     "opt_type_unsigned", "cg_unsigned", "cg_enum_image"];
const widths = {
  wa: [0x7fn, 0x7en], ws: [0x7en, 0x7bn], wc_bytes: [24n, 48n], wa_bytes: [4n, 8n],
  wn_limit: [0xffffffffn, (1n << 62n) - 1n], wG_limit: [0xffffffffn, (1n << 63n) - 1n],
  cache_watch_active: [0, 1],
};
const wordOps = {
  wa_extend_s: [[0xac], []], wa_wrap: [[0xa7], []], wa_extend: [[0xad], []],
  wa_from_i32: [[], [0xad]], wa_to_i32: [[], [0xa7]], wa_truth: [[], [0x50, 0x45]],
  ws_ptr: [[0xa7], [0xfd, 0x1d, 0x00]],
  ws_count: [[0x42, 0x20, 0x88], [0xfd, 0x1d, 0x01]],
  ws_len: [[0x42, 0x20, 0x88, 0xa7], [0xfd, 0x1d, 0x01]],
};
const memarg = {
  wa_load: [[0x28, 2], [0x29, 3]], wa_store: [[0x36, 2], [0x37, 3]],
  wc_load: [[0x28, 2], [0x29, 3]], wc_store: [[0x36, 2], [0x37, 3]],
  ws_load: [[0x29, 3], [0xfd, 0, 3]], ws_store: [[0x37, 3], [0xfd, 11, 3]],
};
if (["check_const_what", "check_const_kind_name", "cg_host_name", "life_failure_message"].includes(name)) {
  const memory = Buffer.from(instance.exports.memory.buffer);
  const hosts = [
    "write", "print_i64", "print_u64", "print_f64", "print_f32", "print_bool",
    "newline", "abort", "exit", "format_f32", "format_f64", "hardware_threads",
    "thread_spawn", "thread_wait", "qput", "qget", "qpoll", "qlimit",
  ];
  const kinds = new Map([[2n, "a float"], [3n, "a bool"], [4n, "a string"]]);
  const failures = new Map([
    [0n, "reference or slice binding changes its committed root lifetime depth\n  help: rebind a new variable or keep the target storage at the same lifetime depth (§5.1)"],
    [1n, "stored reference does not outlive the storage that receives it\n  help: store an owned copy or move the referenced storage to an outer scope that outlives the destination (§5.1)"],
  ]);
  const returned = "returned reference points into this invocation's local or temporary storage\n  help: return an owned value or a reference derived from a caller-provided parameter (§5.1)";
  const wanted = (arg) => name === "cg_host_name" ? (hosts[arg] ?? "exit")
    : name === "life_failure_message" ? (failures.get(arg) ?? returned) : (kinds.get(arg) ?? "an integer");
  function checkText(arg, expected) {
    const packed = call(arg);
    const at = Number(packed & 0xffffffffn);
    const bytes = Buffer.from(expected);
    assert.equal(packed >> 32n, BigInt(bytes.length));
    assert.deepEqual(memory.subarray(at, at + bytes.length), bytes);
  }
  if (name === "check_const_what") {
    const checker = 2048;
    for (const flag of [0, 1]) {
      memory[checker + 1856] = flag;
      checkText(checker, flag ? "const assert condition" : "const if condition");
    }
    console.log(name, "passed both checker flags");
  } else {
    const inputs = [-(1n << 63n), -1n, ...Array.from({length: 19}, (_, i) => BigInt(i)),
      (1n << 32n) + 1n, (1n << 32n) + 2n, (1n << 63n) - 1n];
    for (const arg of inputs) {
      checkText(arg, wanted(arg));
    }
    console.log(name, inputs.length, "returned byte views passed");
  }
} else if (name === "cc_split_source_path") {
  const mem = Buffer.from(instance.exports.memory.buffer);
  const p = 131, headers = 1027, sources = 1539, tokens = 2053;
  const text = Buffer.from([255, 0, 97, 98, 99, 0, 100, 101, 102, 47, 42]);
  const files = [[0n, 2n], [2n, 4n], [6n, 5n], [11n, 0n], [9n, 3n],
    [-1n, 1n], [1n, -1n], [1n << 62n, 1n << 62n], [1n, 1n << 32n]];
  const rows = [1, 0, 2, 3, 65535, files.length, 4, 5, 6, 7, 8];
  for (const data of [4099, mem.length - text.length]) {
    mem.fill(0x5b, p, p + 374);
    text.copy(mem, data);
    [[0, data, text.length], [8, sources, files.length], [12, tokens, rows.length]]
      .forEach(([field, addr, size], i) => {
        mem.writeUInt32LE(headers + 24 * i, p + field);
        tableHeader(mem, headers + 24 * i, addr, size);
      });
    mem.fill(0x5b, sources, sources + 65 * files.length);
    mem.fill(0xa5, tokens, tokens + 32 * rows.length);
    files.forEach(([at, len], i) => {
      mem.writeBigInt64LE(at, sources + 65 * i);
      mem.writeBigInt64LE(len, sources + 65 * i + 8);
    });
    rows.forEach((source, i) => mem.writeUInt16LE(source, tokens + 32 * i + 28));
    const before = Buffer.from(mem);
    const cases = [-(1n << 63n), -1n, ...rows.map((_, i) => BigInt(i)), BigInt(rows.length),
      (1n << 32n) + 1n, (1n << 63n) - 1n];
    for (const i of cases) {
      const file = files[rows[i]];
      if (file === undefined) {
        // The empty string has a static address in this module.
        assert.equal(call(p, i) >> 32n, 0n);
      } else {
        const [at, len] = file;
        if (at < 0n || len < 0n || at + len > text.length) {
          assert.throws(() => call(p, i), /unreachable|unexpected import call abort/);
        } else {
          const view = call(p, i);
          assert.equal(view, (len << 32n) | (BigInt(data) + at));
          const ptr = Number(view & 0xffffffffn);
          assert.deepEqual(mem.subarray(ptr, ptr + Number(len)), text.subarray(Number(at), Number(at + len)));
        }
      }
      assert(mem.equals(before), "source path query changed memory");
    }
  }
} else if (name === "parse_ahead" || name === "lex_peek") {
  const {p, c, bytes} = programTables([], [], []);
  const parse = name === "parse_ahead";
  const values = [127, 255, 17, 128], stride = parse ? 32 : 1;
  const base = bytes.length - stride * values.length;
  bytes.fill(0x5b, base);
  values.forEach((v, i) => { bytes[base + i * stride + (parse ? 30 : 0)] = v; });
  if (parse) {
    bytes.writeUInt32LE(base, c + 24);
    bytes.writeUInt32LE(values.length, c + 28);
  } else {
    bytes.writeUInt32LE(1173, p);
    tableHeader(bytes, 1173, base, values.length);
  }
  let cases = 0;
  for (const end of [-1, 0, 2, 4]) for (const at of [-1, 0, 1, 3, 4]) {
    bytes.writeBigInt64LE(BigInt(at), c + 8);
    bytes.writeBigInt64LE(BigInt(end), c + 16);
    const before = Buffer.from(bytes);
    for (const ahead of [-2, -1, 0, 1, 2, 4, 4294967296]) {
      const i = at + ahead;
      if (i < end && i < 0) continue;
      const expected = i >= end ? 0 : values[i];
      if (parse) assert.equal(call(c, BigInt(ahead)), BigInt(expected));
      else assert.equal(call(p, c, BigInt(ahead)), expected);
      cases++;
    }
    assert(bytes.equals(before));
  }
  console.log(name, cases, "signed lookahead cases passed");
} else if (name === "parse_at_const_assert" || name === "parse_trusted") {
  const {p, c, bytes, readOnly} = programTables([], [], []);
  // Separate stores, nonzero cursor, and different garbage in each row.
  const text = bytes.length - 128, rows = text - 4 * 32, kinds = rows - 4 * 32;
  bytes.writeUInt32LE(1173, p);
  bytes.writeUInt32LE(1213, p + 12);
  tableHeader(bytes, 1173, text, 128);
  tableHeader(bytes, 1213, rows, 4);
  bytes.fill(0x5b, rows, text);
  bytes.fill(0xb5, kinds, rows);
  bytes.writeUInt32LE(kinds, c + 24);
  bytes.writeUInt32LE(4, c + 28);
  bytes.writeBigInt64LE(1n, c + 8);
  const token = (i, start, word) => {
    bytes.writeInt32LE(start, rows + 32 * i + 8);
    bytes.writeInt32LE(start + word.length, rows + 32 * i + 12);
    bytes.write(word, text + start, "latin1");
  };
  const variations = word => [word, "", word + "!", ...Array.from(word, (_, i) =>
    word.slice(0, i) + String.fromCharCode(word.charCodeAt(i) ^ 0x80) + word.slice(i + 1))];
  let calls = 0;
  function check(kind, half, end, next, last, expected) {
    bytes[c + 32] = kind;
    bytes[c + 37] = half;
    bytes.writeBigInt64LE(BigInt(end), c + 16);
    bytes[kinds + 94] = next;
    bytes[kinds + 126] = last;
    assert.equal(call(p, c), Number(expected));
    assert.equal(instance.exports.a.value, 0);
    calls++;
  }
  if (name === "parse_trusted") {
    const direct = new Set([61, 62, 63, 64, 65, 68]);
    const accepted = ["inline", "checkfree", "trusted", "deprecated", "coro"];
    token(1, 7, "trusted");
    for (const word of new Set(accepted.flatMap(variations))) {
      token(2, 19, word);
      for (let k = 0; k < 256; ++k) {
        check(1, 0, 3, k, 1, direct.has(k) || (k === 1 && accepted.includes(word)));
      }
    }
    token(2, 19, "trusted");
    for (const head of variations("trusted")) {
      token(1, 7, head);
      for (const kind of [0, 1, 40]) for (const half of [0, 1]) for (const end of [2, 3]) {
        for (const next of [1, ...direct]) {
          check(kind, half, end, next, 0, head === "trusted" && kind === 1 && !half && end > 2);
        }
      }
    }
    // A bad second span is reached only on the identifier branch.
    token(1, 7, "trusted");
    bytes.writeInt32LE(129, rows + 76);
    check(1, 0, 3, 63, 0, true);
    check(1, 0, 3, 5, 0, false);
    bytes[kinds + 94] = 1;
    readOnly(() => assert.throws(() => call(p, c), /unreachable|unexpected import call/));
    token(2, 19, "inline");
    bytes.writeUInt32LE(2, c + 28);
    check(1, 0, 2, 1, 0, false);
    check(1, 1, 3, 1, 0, false);
    bytes[c + 37] = 0;
    readOnly(() => assert.throws(() => call(p, c), /unreachable|unexpected import call/));
    // With no matching current token, the subsequent lookup is skipped.
    bytes.writeInt32LE(129, rows + 44);
    check(0, 0, 3, 1, 0, false);
    bytes[c + 32] = 1;
    bytes.writeBigInt64LE(2n, c + 16);
    readOnly(() => assert.throws(() => call(p, c), /unreachable|unexpected import call/));
    console.log(name, "passed", calls, "lookahead calls and three reached faults");
  } else {
    token(1, 7, "const");
    for (const word of variations("assert")) {
      token(2, 19, word);
      for (const kind of [1, 69]) for (const half of [0, 1]) for (const end of [2, 3, 4]) {
        const match = kind === 69 && half === 0 && end > 2 && word === "assert";
        for (let k = 0; k < 256; ++k) {
          check(kind, half, end, k, 0, match && k === 1);
          check(kind, half, end, 1, k, match && (end === 3 || (k !== 13 && k !== 36)));
        }
      }
    }
    // An invalid span is irrelevant when the current or next kind fails.
    token(2, 19, "assert");
    bytes.writeInt32LE(129, rows + 76);
    check(1, 0, 4, 1, 0, false);
    check(69, 0, 4, 0, 0, false);
    bytes[kinds + 94] = 1;
    readOnly(() => assert.throws(() => call(p, c), /unreachable|unexpected import call/));
    token(2, 19, "assert");
    // A logical end must win before an out-of-bounds kind load.
    bytes.writeUInt32LE(3, c + 28);
    check(69, 0, 3, 1, 36, true);
    bytes.writeBigInt64LE(4n, c + 16);
    readOnly(() => assert.throws(() => call(p, c), /unreachable|unexpected import call/));
    console.log(name, "passed", calls, "lookahead calls and two reached faults");
  }
} else if (["parse_coro", "parse_from", "parse_linear_qual", "parse_checkfree", "parse_inline"].includes(name)) {
  const {p, c, bytes} = programTables([], [], []);
  const [keyword, kinds] = {
    parse_inline: ["inline", [61, 65, 62]],
    parse_coro: ["coro", [61]],
    parse_from: ["from", [1, 15]],
    parse_linear_qual: ["linear", [1, 15, 69, ...Array.from({length: 12}, (_, i) => 89 + i)]],
    parse_checkfree: ["checkfree", [61, 65, 62, 64, 68, 1]],
  }[name];
  const inline = name === "parse_inline";
  const base = bytes.length - keyword.length - 4, rows = base - 64, look = rows - 64;
  bytes.writeUInt32LE(1173, p);
  bytes.writeUInt32LE(1213, p + 12);
  tableHeader(bytes, 1173, base, keyword.length + 4);
  tableHeader(bytes, 1213, rows, 2);
  bytes.writeInt32LE(keyword.length, rows + 40);
  bytes.writeInt32LE(keyword.length + 4, rows + 44);
  bytes.writeInt32LE(0, rows + 8);
  bytes.writeInt32LE(keyword.length, rows + 12);
  bytes.writeUInt32LE(look, c + 24);
  bytes.writeUInt32LE(2, c + 28);
  bytes.writeBigInt64LE(0n, c + 8);
  bytes[look + 30] = 255;
  let cases = 0;
  for (const suffix of inline ? ["coro", "cord"] : ["coro"])
  for (const word of [keyword, keyword.slice(0, -1) + "!", "!" + keyword.slice(1)]) {
    bytes.write(suffix, base + keyword.length);
    bytes.write(word, base);
    for (const kind of [1, 40]) for (const half of [0, 1]) for (const end of [1, 2]) {
      bytes[c + 32] = kind;
      bytes[c + 37] = half;
      bytes.writeBigInt64LE(BigInt(end), c + 16);
      for (let next = 0; next < 256; next++) {
        bytes[look + 62] = next;
        const follows = kinds.includes(next) || (inline && next === 1 && suffix === "coro");
        const expected = word === keyword && kind === 1 && !half && end === 2 && follows;
        assert.equal(call(p, c), Number(expected));
        cases++;
      }
    }
  }
  console.log(name, cases, "keyword and next-token cases passed");
} else if (name === "parse_word") {
  const {p, c, bytes} = programTables([], [], []);
  const base = bytes.length - 6, rows = base - 64;
  bytes.writeUInt32LE(1173, p);
  bytes.writeUInt32LE(1213, p + 12);
  tableHeader(bytes, 1173, base, 6);
  tableHeader(bytes, 1213, rows, 2);
  bytes.write(".coro!", base);
  bytes.writeInt32LE(1, rows + 8);
  bytes.writeInt32LE(5, rows + 12);
  bytes.writeInt32LE(6, rows + 40);
  bytes.writeInt32LE(6, rows + 44);
  let cases = 0;
  for (const id of [-1n, 0n, 1n, 2n, 1n << 32n]) for (const kind of [0, 1, 40, 255]) {
    bytes.writeBigInt64LE(id, c + 8);
    bytes[c + 32] = kind;
    for (const half of [0, 1]) {
      bytes[c + 37] = half;
      for (const word of ["", "coro", "cor", "cora", "xoro", "coro!"]) {
        const pos = rows - word.length;
        bytes.write(word, pos);
        assert.equal(call(p, c, BigInt(pos) | (BigInt(word.length) << 32n)),
          Number(!half && kind === 1 && word === (id === 0n ? "coro" : "")));
        cases++;
      }
    }
  }
  console.log(name, cases, "identifier and token comparisons passed");
} else if (name === "life_paged_set") {
  // Keep the headers far apart and reverse their physical order. The
  // second header must never be reached via the first one's address.
  const bytes = Buffer.from(instance.exports.memory.buffer, 0, 32768);
  const dir = 6103, pool = 8219, dirs = 6303, pages = 25613;
  for (const [d, p] of [[311, 3113], [3113, 311]]) {
    bytes.fill(0x5b);
    const table = (header, data, count, arena) => {
      bytes.fill(0, header, header + 24);
      tableHeader(bytes, header, data, count);
      bytes.writeUInt32LE(arena, header + 8);
      bytes.fill(0, arena, arena + 16);
      bytes.writeUInt32LE(data + count * 4, arena);
      bytes.writeUInt32LE(data, arena + 8);
    };
    table(d, dir, 3, dirs);
    table(p, pool, 2, pages);
    [-1, 0, -2147483648].forEach((v, i) => bytes.writeInt32LE(v, dir + i * 4));
    [7, 9].forEach((v, i) => bytes.writeInt32LE(v, pool + i * 4));
    // The existing page starts at slot zero and initially has just two elements.
    assert.throws(() => call(d, p, 1026n, 0n), /unreachable|unexpected import call/);
    const expected = Buffer.from(bytes);
    for (const [k, v] of [[1025, -2], [1023, 2147483647], [2048, -2147483648], [0, 99], [3071, 13]]) {
      const field = dir + 4 * (k >> 10);
      let offset = expected.readInt32LE(field);
      if (offset < 0) {
        offset = expected.readUInt32LE(p + 4);
        expected.writeInt32LE(offset, field);
        expected.writeUInt32LE(offset + 1024, p + 4);
        expected.writeUInt32LE(pool + 4 * (offset + 1024), pages);
        expected.fill(0xff, pool + offset * 4, pool + (offset + 1024) * 4);
      }
      expected.writeInt32LE(v, pool + 4 * (offset + (k & 1023)));
      call(d, p, BigInt(k), BigInt(v));
      assert(bytes.equals(expected));
      assert.equal(instance.exports.a.value, 0);
    }
    for (const k of [-1n, 3072n, 1n << 48n]) {
      assert.throws(() => call(d, p, k, 0n), /unreachable|unexpected import call/);
    }
  }
  console.log(name, "passed disjoint page stores and faults in both header orders");
} else if (["life_paged_get", "life_par_sr_get", "life_par_ss_get"].includes(name)) {
  const record = 131, field = name === "life_par_sr_get" ? 24 : 96;
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const pool = Array.from({length: 2050}, (_, i) => i % 2 ? -i * 3 : i * 7);
  pool[0] = -2147483648;
  pool[1023] = 2147483647;
  const dir = [0, -1, 1024, 2, -2147483648, 2147483647, 2049];
  const keys = [ids[0], -1n, 1n << 32n, ids.at(-1)];
  for (let page = 0n; page <= dir.length; page++) {
    for (const slot of [0n, 1n, 511n, 512n, 1022n, 1023n]) keys.push(page * 1024n + slot);
  }
  let valid = 0, invalid = 0;
  for (const nd of [0, 1, dir.length]) {
    for (const np of [0, 1, 1023, 1024, 2048, pool.length]) {
      const base = bytes.length - 4 * np;
      const start = base - 4 * nd - 9;
      dir.slice(0, nd).forEach((v, i) => bytes.writeInt32LE(v, start + 4 * i));
      pool.slice(0, np).forEach((v, i) => bytes.writeInt32LE(v, base + 4 * i));
      const d = BigInt(start) | (BigInt(nd) << 32n);
      const p = BigInt(base) | (BigInt(np) << 32n);
      const direct = name === "life_paged_get";
      if (!direct) {
        // The two type-compatible pairs live in different parts of the root frame.
        bytes.fill(0x5b, record, record + 632);
        for (const other of [24, 48, 96, 120]) tableHeader(bytes, record + other, base, 0);
        tableHeader(bytes, record + field, start, nd);
        tableHeader(bytes, record + field + 24, base, np);
      }
      const invoke = k => direct ? call(d, p, k) : call(record, k);
      const before = Buffer.from(bytes);
      for (const k of keys) {
        const page = k / 1024n;
        const off = k < 0n || page >= nd ? -1 : dir[page];
        const index = off + Number(k % 1024n);
        if (off >= 0 && index >= np) {
          assert.throws(() => invoke(k), /unreachable|unexpected import call/);
          invalid++;
        } else {
          assert.equal(invoke(k), off < 0 ? -1n : BigInt(pool[index]));
          valid++;
        }
      }
      assert(bytes.equals(before));
    }
  }
  console.log(name, valid, "paged reads and", invalid, "invalid accesses passed");
} else if (name === "life_fn_owned_by" || name === "life_par_dec_root") {
  const owner = name === "life_fn_owned_by";
  const values = owner ? [-2147483648n, -1n, 0n, 2147483647n]
                       : [1n << 34n, -1n, -(1n << 63n), (1n << 63n) - 1n];
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const width = owner ? 4 : 8;
  let cases = 0;
  for (const n of [0, 1, values.length]) {
    const base = bytes.length - n * width;
    const slice = (BigInt(n) << 32n) | BigInt(base);
    for (let j = 0; j < n; ++j) {
      if (owner) bytes.writeInt32LE(Number(values[j]), base + j * width);
      else bytes.writeBigInt64LE(values[j], base + j * width);
    }
    const before = Buffer.from(bytes);
    if (owner) {
      for (const index of [-1n, 0n, 1n, 2n, 3n, 4n, (1n << 32n), (1n << 63n) - 1n]) {
        for (const root of [...values, 4294967295n]) {
          assert.equal(call(slice, index, root),
            Number(index >= 0n && index < n && values[Number(index)] === root));
          ++cases;
        }
      }
    } else {
      for (const enc of [-2147483648, -6, -5, -4, -3, -2, -1, 0, 42, 2147483647]) {
        const index = -2 - enc;
        assert.equal(call(enc, slice), enc >= 0 ? BigInt(enc) :
          index >= 0 && index < n ? values[index] : 0n);
        ++cases;
      }
    }
    assert(bytes.equals(before));
  }
  console.log(`${name} passed ${cases} runtime cases.`);
} else if (wasm.growth_stride) {
  const {memory, a} = instance.exports;
  assert.equal(a.value, 0);
  const width = wasm.growth_stride;
  // Independent expected bytes from the Goose field declarations.
  // Entries give the packed width followed by nonzero runs [start,end,value].
  const layouts = {
    gp_grow_tokens: [32, [24, 25, 1]],
    gp_grow_nodes: [64, [20, 64, 255]],
    gp_grow_parse_idents: [20],
    gp_grow_parse_imports: [21],
    opt_fact: [16, [8, 16, 255]],
    gp_grow_opt_fact_deltas: [16, [0, 8, 255]],
    gp_grow_opt_body_results: [17, [16, 17, 1]],
    gp_grow_cg_scan_results: [76, [19, 27, 255], [67, 68, 1]],
    gp_grow_cg_scan_patches: [8],
    gp_grow_cg_body_results: [122, [10, 42, 255], [46, 62, 255]],
    gp_grow_cg_calls: [40, [24, 40, 255]],
    gp_grow_cg_reqs: [17],
    gp_grow_cg_fixups: [18],
    gp_grow_cc_results: [33],
    gp_grow_cc_edges: [40, [24, 40, 255]],
  };
  const record = layouts[name];
  const field = name === "opt_fact";
  assert.equal(Boolean(signature.writer.growth_field), field);
  assert.equal(Boolean(signature.writer.record), Boolean(record));
  const row = Buffer.alloc(width);
  if (record) {
    assert.equal(width, record[0]);
    for (const [lo, hi, value] of record.slice(1)) row.fill(value, lo, hi);
  } else {
    assert.ok([1, 4, 8].includes(width));
  }
  const start = memory.grow(Math.ceil((width * 8193 + 1024) / 65536)) * 65536;
  const frame = start + 512 + width * 8193;
  const {s, l: limit} = instance.exports;
  if (record) {
    s.value = frame;
    limit.value = frame + wasm.scratch_bytes;
  }
  const bytes = Buffer.from(memory.buffer);
  const header = start + 3;
  const owner = start + 64;
  const base = start + 257;
  let cases = 0;
  for (const [used, target] of [[0, 0n], [3, -(1n << 63n)], [4, -1n], [2, 1n],
                                [5, 5n], [0, 1n], [7, 10n], [3, 260n], [1, 8193n]]) {
    for (const spare of [0, 3, 32]) {
      const length = Math.max(used, Number(target) + Number(field));
      const cursor = base + width * used;
      const end = base + width * length;
      const pool = end + spare;
      bytes.fill(0xa5, start);
      bytes.fill(0, header, header + 24);
      if (field) bytes.writeUInt32LE(header, owner + 10);
      tableHeader(bytes, header, base, used);
      bytes.writeUInt32LE(pool, header + 8);
      bytes.writeUInt32LE(cursor, pool);
      bytes.writeUInt32LE(base, pool + 8);
      for (let i = base; i < cursor; i++) bytes[i] = 37 * i + 1;
      const expected = Buffer.from(bytes.subarray(start));
      for (let at = cursor; at < end; at += width) expected.set(row, at - start);
      if (record && end > cursor) expected.set(row, frame - start);
      expected.writeUInt32LE(length, header + 4 - start);
      expected.writeUInt32LE(end, pool - start);
      assert.equal(call(field ? owner : header, target), undefined);
      if (record) assert.equal(s.value, frame);
      assert.equal(memory.buffer, bytes.buffer);
      assert.ok(bytes.subarray(start).equals(expected), name + " target " + target);
      cases++;
    }
  }
  console.log(name + " passed " + cases + " growth cases with " + width + "-byte elements.");
} else if (wasm.reserved_row_bytes) {
  checkRowPush(original, name, wasm);
} else if (name === "at" && signature.projected) {
  const values = [5n, -8n, ids[0], ids.at(-1), (1n << 32n) + 1n];
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const record = 513;
  for (const n of [0, 1, values.length]) {
    const data = bytes.length - 8 * n;
    bytes.writeUInt32LE(data, record);
    bytes.writeUInt32LE(n, record + 4);
    for (let i = 0; i < n; ++i) bytes.writeBigInt64LE(values[i], data + 8 * i);
    const before = Buffer.from(bytes);
    for (const key of [-2147483648, -1, 0, 1, 2, 3, 4, n, 2147483647]) {
      assert.equal(call(record, key), 0 <= key && key < n ? values[key] : -1n);
    }
    assert(bytes.equals(before));
  }
} else if (name === "lookup" && wasm.empty_pages) {
  const {memory, a, u} = instance.exports;
  const bytes = Buffer.from(memory.buffer);
  const links = [ids[0], -1, 2, 0, 1, 3, 1n << 32n];
  const items = [-1n, (1n << 32n) + 7n, 7n];
  const p = 4099;
  for (const [offset, base, values] of [[0, 5033, links], [24, bytes.length - 24, items]]) {
    tableHeader(bytes, p + offset, base, values.length);
    values.forEach((value, i) => bytes.writeBigInt64LE(BigInt(value), base + i * 8));
  }
  const before = Buffer.from(bytes);
  for (let i = 0; i < 5; i++) {
    assert.equal(call(p, BigInt(i)), Number(items[links[i]] === 7n));
    assert.equal(a.value, 0);
    assert.equal(u.value, 0);
  }
  assert(bytes.equals(before));
  for (const i of [-1, 5, 6, 7, 1n << 32n]) {
    assert.throws(() => call(p, BigInt(i)), /unreachable|unexpected import call/);
  }
} else if (name in widths || name === "wB_control_offset") {
  const {name: flag, address} = signature.globals[0];
  assert.equal(flag, name === "cache_watch_active" ? "watch_active" : "cg_wide");
  const actual = Buffer.from(instance.exports.memory.buffer);
  assert.equal(instance.exports.a.value, 0);
  for (const bit of [1, 0, 1]) {
    actual[address] = bit;
    actual[address + 1] = actual[address - 1] = bit ^ 1;
    const before = Buffer.from(actual);
    if (name === "wB_control_offset") {
      for (const x of ids) assert.equal(call(x), bit && x === 4n ? 8n : x);
    } else assert.equal(call(), widths[name][bit]);
    assert(actual.equals(before));
    assert.equal(instance.exports.a.value, 0);
  }
} else if (name === "cg_fixed_vectors") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const {address} = signature.globals[0];
  const p = bytes.length - 375;
  const sizes = [ids[0], -1n, 0n, 15n, 16n, 17n, 127n, 255n, 256n, 257n, ids.at(-1)];
  for (const wide of [0, 1]) for (const bundled of [0, 1]) {
    bytes[address] = wide;
    bytes[p + 234] = bundled;
    for (const opt of [ids[0], -1n, 0n, 1n, 2n, 3n, ids.at(-1)]) {
      bytes.writeBigInt64LE(opt, p + 136);
      const before = Buffer.from(bytes);
      for (const n of sizes) {
        const use = !wide && bundled && opt >= 2n && n >= 16n && n <= 256n;
        assert.equal(call(p, n), Number(use));
      }
      assert(bytes.equals(before));
    }
  }
} else if (name === "cg_wasm_type") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const {address} = signature.globals[0];
  const p = 131, header = 533;
  bytes.writeUInt32LE(header, p + 20);
  const rows = [];
  for (const tag of [ids[0], -1n, ...ids.slice(2, 17), 1n << 32n, ids.at(-1)]) {
    for (const width of [ids[0], -1n, 0n, 31n, 32n, 33n, 63n, 64n, 65n, ids.at(-1)]) {
      rows.push({tag, width});
    }
  }
  const base = bytes.length - 180 * rows.length;
  assert(base > address);
  rows.forEach(({tag, width}, i) => {
    bytes.writeBigInt64LE(tag, base + 180 * i);
    bytes.writeBigInt64LE(width, base + 180 * i + 16);
  });
  for (const wide of [0, 1]) for (const count of [0, 13, rows.length]) {
    const ptr = wide ? 0x7en : 0x7fn;
    bytes[address] = wide;
    tableHeader(bytes, header, base, count);
    const before = Buffer.from(bytes);
    for (const i of [ids[0], -1n, ...rows.keys(), rows.length, 1n << 32n, ids.at(-1)]) {
      let expected = 0n;
      if (i >= 0 && i < count) {
        const {tag, width} = rows[i];
        const codes = [0n, 0x40n, 0x7fn, width === 64n ? 0x7en : 0x7fn,
          width === 32n ? 0x7dn : 0x7cn, ptr, wide ? 0x7bn : 0x7en,
          ptr, ptr, ptr, 0x7en, 0n, 0n, 0n];
        expected = codes[tag] ?? 0x7fn;
      }
      assert.equal(call(p, BigInt(i)), expected);
    }
    assert(bytes.equals(before));
  }
  assert.equal(instance.exports.a.value, 0);
} else if (name === "cg_size" || name === "cg_slot_size") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const {address} = signature.globals[0];
  const p = 131, header = 533;
  bytes.writeUInt32LE(header, p + 20);
  // Place the same owning array on either side of the reserved ID boundary.
  const rows = Array.from({length: 14}, () => [5n, -1n, 0n, 3n, 1n, 0n]);
  for (const size of [ids[0], -1n, 0n, 7n, ids.at(-1)]) {
    for (const mode of [-1n, 0n, 1n, 2n, 3n, 4n, (1n << 32n) + 2n]) {
      for (const count of [ids[0], -1n, 0n, ids.at(-1)]) rows.push([5n, count, size, mode, 0n, -1n]);
    }
    for (const kind of [0n, 3n, 6n, 7n, 8n, 9n, 10n, (1n << 32n) + 7n]) {
      for (const v of [ids[0], -1n, 0n, 1n, 2n, 1n << 32n, ids.at(-1)]) {
        rows.push([kind, -1n, size, 1n, v, v]);
      }
    }
  }
  for (const wide of [0, 1]) for (const n of [0, 13, 14, rows.length]) {
    const first = bytes.length - 180 * n;
    assert(first > address);
    bytes[address] = wide;
    tableHeader(bytes, header, first, n);
    for (let i = 0; i < n; i++) {
      const row = first + 180 * i;
      [0, 16, 56, 72, 80, 88].forEach((at, j) => bytes.writeBigInt64LE(rows[i][j], row + at));
    }
    const before = Buffer.from(bytes);
    for (const i of [ids[0], -1n, n, 1n << 32n, ids.at(-1)]) assert.equal(call(p, BigInt(i)), 0n);
    for (let i = 0; i < n; i++) {
      const [tag, count, size, mode, storage, length] = rows[i];
      let expected = size;
      if (i >= 13 && [5n, 8n, 9n].includes(tag) && size === 0n) expected = 1n;
      if (tag === 10n || (tag === 3n && storage === 1n)) expected = 8n;
      const owner = [1n, 3n, 4n].includes(mode) || (mode === 2n && count < 0n);
      if (i >= 13 && tag === 5n && owner) expected = wide ? 48n : 24n;
      if (name === "cg_slot_size" && tag === 7n && length === 0n) expected = 10n;
      assert.equal(call(p, BigInt(i)), expected, name + " row " + i);
    }
    assert.equal(instance.exports.memory.buffer, memory);
    assert.equal(instance.exports.a.value, 0);
    assert(bytes.equals(before));
  }
} else if (name === "cg_raw_append_type") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const {address} = signature.globals[0];
  const p = 131, header = 533;
  bytes.writeUInt32LE(header, p + 20);
  const rows = [];
  for (const kind of [5n, 0n, 6n]) for (const element of [6n, 7n]) {
    for (const mode of [3n, 2n, 4n]) for (const length of [-1n, 0n, ids[0]]) {
      for (const size of [24n, 48n, 23n, 49n]) rows.push({kind, element, mode, length, size});
    }
  }
  const base = bytes.length - 180 * rows.length;
  assert(base > address);
  rows.forEach(({kind, element, mode, length, size}, i) => {
    const row = base + 180 * i;
    for (const [at, value] of [[0, kind], [8, element], [56, size], [72, mode], [88, length]]) {
      bytes.writeBigInt64LE(value, row + at);
    }
  });
  for (const wide of [0, 1]) for (const count of [0, 1, rows.length]) {
    bytes[address] = wide;
    tableHeader(bytes, header, base, count);
    const before = Buffer.from(bytes);
    for (const i of [ids[0], -1n, ...rows.keys(), rows.length, 1n << 32n, ids.at(-1)]) {
      const row = i >= 0 && i < count && rows[i];
      const yes = row && row.kind === 5n && row.mode === 3n && row.element === 6n &&
        row.length < 0n && row.size === (wide ? 48n : 24n);
      assert.equal(call(p, BigInt(i)), Number(yes));
    }
    assert(bytes.equals(before));
  }
} else if (name === "diag_edit_distance") {
  diagnosticDistance(original, wasm);
} else if (readyFunctions.includes(name)) {
  readyFunction(name, call, instance.exports.memory, signature);
} else if (buildsRecord(name, signature)) {
  builtRecords(name, call, instance.exports.memory, instance.exports.s, wasm.scratch_bytes);
} else if (byValue(name, signature)) {
  recordValues(name, call, instance.exports.memory);
} else if (fallsThrough(name, signature)) {
  runBranches(name, call, instance.exports.memory);
} else if (placed(name, signature)) {
  recordPositions(name, call, instance.exports.memory);
} else if (["clear", "fill", "copy"].includes(name) && signature.stores) {
  storeByte(name, call, instance.exports.memory, signature, wasm);
} else if (name === "choose" && signature.stores) {
  chooseRecord(name, call, instance.exports.memory, signature, wasm);
} else if (name === "choose") {
  const {configure, memory} = instance.exports;
  assert.deepEqual(signature.globals.map(g => g.name), ["fallback", "override"]);
  const bytes = Buffer.from(memory.buffer);
  for (const fallback of [0, 1]) for (const override of [0, 1]) {
    configure(fallback, override);
    assert.deepEqual(signature.globals.map(g => bytes[g.address]), [fallback, override]);
    for (const enabled of [0, 1]) assert.equal(call(enabled), override ? enabled : fallback);
  }
} else if (name === "gate") {
  assert(exported);
  for (const requested of [0, 1]) for (const ready of [0, 1]) {
    assert.equal(call(requested, ready), requested && ready);
  }
} else if (name === "weekday") {
  assert(exported);
  for (let day = 0; day < 256; day++) {
    assert.equal(call(day), Number(day >= 1 && day <= 5));
  }
} else if (name === "working_day") {
  assert(exported);
  for (const weekday of [0, 1]) for (const holiday of [0, 1]) {
    assert.equal(call(weekday, holiday), holiday ? 0 : weekday);
  }
} else if (name === "select") {
  assert(exported);
  for (const c of [0, 1]) for (const a of [0, 1]) for (const b of [0, 1]) {
    assert.equal(call(c, a, b), c ? a : b);
  }
} else if (name === "overlap") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const a = 131, b = 183;
  const intervals = [[ids[0], -2n], [-5n, -1n], [-1n, 0n], [0n, 1n], [-2n, 1n],
                     [-1n, ids.at(-1)], [3n, 4n], [2n, 2n], [4n, -3n]];
  for (const [lo, hi] of intervals) {
    bytes.writeBigInt64LE(lo, a);
    bytes.writeBigInt64LE(hi, a + 8);
    assert.equal(call(a, a), Number(lo < hi));
    for (const [x, y] of intervals) {
      bytes.writeBigInt64LE(x, b);
      bytes.writeBigInt64LE(y, b + 8);
      const before = Buffer.from(bytes);
      const want = lo < hi && x < y
        ? (lo > x ? lo : x) < (hi < y ? hi : y)
        : lo < y && x < hi;
      assert.equal(call(a, b), Number(want));
      assert.equal(call(b, a), Number(want));
      assert.deepEqual(bytes, before);
      assert.equal(instance.exports.memory.buffer, memory);
    }
  }
} else if (name === "wchk_op_bucket_key") {
  const mask = (1n << 64n) - 1n;
  const absent = {kind: -1n, declaration: -1n};
  const types = [
    {kind: 0n, declaration: 0n}, {kind: 1n, declaration: -1n},
    {kind: 7n, declaration: 321n}, {kind: -37n, declaration: 1n << 57n},
    {kind: -(1n << 63n), declaration: (1n << 63n) - 1n},
  ];
  const indices = [-(1n << 63n), -1n, 0n, 1n, 2n, 3n, 4n, 5n, 1n << 32n, mask >> 1n];
  let cases = 0;
  for (const table of [[], types.slice(0, 1), types]) {
    const {p, readOnly} = programTables([], table, []);
    readOnly(() => {
      for (const op of indices) for (const i of indices) for (const j of indices) {
        const l = table[i] ?? absent, r = table[j] ?? absent;
        const k0 = ((op * 11400714819323198485n ^ l.kind * 2654435761n ^
                     l.declaration * 14029467366897019727n) * 1099511628211n) & mask;
        const k1 = ((r.kind * 2246822519n ^ r.declaration * 3266489917n ^
                     k0 >> 29n) * 11400714819323198485n) & mask;
        const words = call(p, op, i, j);
        assert.deepEqual(words.map(x => x & mask), [k0, k1]);
        ++cases;
      }
    });
  }
  console.log(`${name} passed ${cases} pairs of bucket keys with unchanged memory.`);
} else if (name === "wchk_type_is_unlaid") {
  const nodes = [];
  for (const flags of [0n, 128n, 256n, 512n, -1n, -(1n << 63n)]) {
    for (const third of [-2147483648, -1, 0, 2147483647]) nodes.push({flags, third});
  }
  const min = -(1n << 63n), max = (1n << 63n) - 1n;
  const types = [];
  for (const kind of [8, 9]) {
    for (const declaration of [min, -1, ...nodes.keys(), nodes.length, max]) {
      types.push({kind, declaration, element: max});
    }
  }
  for (const size of [min, -1, 0, max]) types.push({kind: 5, size, element: max});
  types.push({kind: 7, element: 0}, {kind: 6, element: 0}, {kind: 3, declaration: max});
  const base = types.length, boundary = [];
  for (const [kind, size] of [[5, -1], [5, 0], [5, max], [6, 0], [7, 0], [3, 0]]) {
    for (const element of [min, -1, ...Array(base).keys(), max]) types.push({kind, size, element});
    boundary.push({kind, size});
  }
  types.push(...boundary);
  for (const t of boundary) t.element = types.length;
  const {p, readOnly} = programTables(nodes, types, []);
  let count = 0, faults = 0;
  readOnly(() => {
    for (const i of [min, -1, ...types.keys(), types.length, max]) {
      const top = types[i];
      const follow = [5, 6, 7].includes(top?.kind) && !(top.kind === 5 && top.size < 0);
      const t = follow ? types[top.element] : top;
      const declared = [8, 9].includes(t?.kind) && t.declaration >= 0;
      const invoke = () => call(p, BigInt(i));
      if (declared && !nodes[t.declaration]) {
        assert.throws(invoke, /unreachable|unexpected import call/);
        faults++;
      } else {
        const node = declared && nodes[t.declaration];
        const pending = t?.kind === 5 && t.size < 0;
        const open = declared && (node.flags & 256n) === 0n && node.third < 0;
        assert.equal(invoke(), Number(pending || open), `type ${i}`);
        count++;
      }
    }
  });
  console.log(`${name} passed ${count} type cases and ${faults} bounds faults.`);
} else if (name === "opt_print_arg_pure") {
  const extreme = [-(1n << 63n), -1n, (1n << 63n) - 1n];
  const tags = [...extreme, ...Array.from({length: 13}, (_, i) => BigInt(i))];
  const types = tags.map(kind => ({kind, element: -1n}));
  // All scalar and non-scalar elements plus invalid indices. Reuse
  // these rows to distinguish a single unwrap from recursive traversal.
  for (const kind of [5n, 6n, 7n]) {
    for (const element of [...extreme, ...tags.keys()]) types.push({kind, element});
  }
  const end = types.length, boundary = [];
  for (const kind of [5n, 6n, 7n]) {
    for (let element = tags.length; element < end; element++) {
      types.push({kind, element});
    }
    boundary.push({kind});
  }
  types.push(...boundary);
  for (const t of boundary) t.element = types.length;
  const scalar = row => [2n, 3n, 4n].includes(row?.kind);
  const {p, readOnly} = programTables([], types, []);
  let count = 0;
  readOnly(() => {
    for (const id of [...extreme, ...types.keys(), types.length]) {
      const original = types[id];
      const row = original?.kind === 7n ? types[original.element] : original;
      const answer = scalar(row) || ([5n, 6n].includes(row?.kind) && scalar(types[row.element]));
      assert.equal(call(p, BigInt(id)), Number(answer));
      count++;
    }
  });
  console.log(`${name} passed ${count} type and element cases.`);
} else if (["cg_borrowed_sequence", "cg_fresh_aggregate_expr", "cg_temp_node_pins",
            "cg_call_sroa_return", "cg_terminal"].includes(name)) {
  codegenQuery(name, call, programTables);
} else if (name === "cg_hoist_array_types_disjoint") {
  arrayDisjoint(call, programTables, signature.globals[0].address);
} else if (name === "opt_mul_bits") {
  let trials = 0;
  function multiply(a, b) {
    assert.equal(BigInt.asUintN(64, call(a, b)), BigInt.asUintN(64, a * b));
    trials++;
  }
  // Exercise every factor and multiplier bit, including cases where
  // every product bit is shifted away, and long carry chains.
  for (let bit = 0n; bit < 64n; bit++) {
    const power = 1n << bit;
    for (let other = 0n; other < 64n; other++) multiply(power, 1n << other);
    for (const mask of [0n, 1n, power - 1n, power, power + 1n, (1n << 64n) - 1n]) {
      multiply(power - 1n, mask);
      multiply(mask, power - 1n);
    }
  }
  let seed = 0x89371df5n;
  const word = () => (seed = BigInt.asUintN(64, seed * 6364136223846793005n + 1442695040888963407n));
  for (let i = 0; i < 20000; i++) multiply(word(), word());
  console.log(name, trials, "wrapped products");

} else if (name === "opt_isqrt_lt") {
  let trials = 0;
  function expect(upper, answer) {
    assert.equal(call(upper), answer);
    trials++;
  }
  // Sweep the compiler's entire stated range. The expected answer
  // changes only when the upper bound crosses a perfect square.
  let s = 0;
  for (let upper = 1; upper <= 1048577; upper++) {
    if ((s + 1) ** 2 < upper) s++;
    expect(BigInt(upper), BigInt(s));
  }
  for (const upper of [-(1n << 63n), -1n, 0n]) expect(upper, 0n);
  expect(1025n ** 2n, 1024n);
  expect(1025n ** 2n + 1n, 1025n);
  expect((1n << 63n) - 1n, 1025n);
  console.log(name, trials, "strict square roots");
} else if (name === "opt_add_bits") {
  let trials = 0;
  function add(x, y) {
    assert.equal(BigInt.asUintN(64, call(x, y)), BigInt.asUintN(64, x + y));
    trials++;
  }
  // Cover every carry chain length, including all 64 updates before
  // the final test, in both operand orders.
  for (let bits = 0n; bits <= 64n; bits++) {
    const mask = (1n << bits) - 1n;
    add(mask, 0n);
    add(mask, 1n);
    add(1n, mask);
    add(mask, mask);
  }
  let seed = 0x7143ee57n;
  const word = () => (seed = BigInt.asUintN(64, seed * 6364136223846793005n + 1442695040888963407n));
  for (let i = 0; i < 20000; i++) add(word(), word());
  console.log(name, trials, "wrapped sums");
} else if (name === "opt_key_unsigned_raw") {
  const types = [];
  for (const kind of [3, 2, 4, -1, 3n + (1n << 32n)]) {
    for (const flags of [0n, 1n, 2n, -1n, -(1n << 63n)]) types.push({kind, flags});
  }
  const ids = [-1, -2147483648, ...types.keys(), types.length, 2147483647];
  const nodes = ids.map(type => ({type}));
  // A symbol and a field at the same index must give different answers.
  const symbols = [...ids.slice().reverse(), 1n << 32n, -(1n << 63n)].map(type => ({type}));
  const {p, readOnly} = programTables(nodes, types, symbols);
  let count = 0, faults = 0;
  readOnly(() => {
    const indices = [-(1n << 63n), -1n, ...symbols.keys(), symbols.length, 1n << 32n];
    for (const symbol of indices) for (const field of indices) {
      const invoke = () => call(p, BigInt(symbol), BigInt(field));
      if (symbol >= 0 && field < 0 && symbol >= symbols.length) {
        assert.throws(invoke, /unreachable|unexpected import call/);
        faults++;
        continue;
      }
      const row = field < 0 ? symbols[symbol] : nodes[field];
      const ty = types[row?.type];
      const expected = symbol >= 0 && ty?.kind === 3 && (ty.flags & 1n) !== 0n;
      assert.equal(invoke(), +expected);
      count++;
    }
  });
  console.log(name, "passed", count, "field and symbol selections and", faults, "faults");
} else if (name === "life_isl_cmp_fn") {
  compareIsland(name, call, programTables);
} else if (name === "life_isl_enc_root") {
  encodeRoot(name, call, programTables);
} else if (name === "life_isl_enc_cls_ord") {
  classOrdinal(name, call, programTables);
} else if (name === "life_isl_can_decode_set") {
  decodeSet(name, call, programTables, signature.projected);
} else if (name === "life_isl_can_decode_root") {
  decodeRoot(name, call, programTables);
} else if (name === "life_field_killed") {
  rowSlices(name, call, instance.exports);
} else if (spans.includes(name)) {
  compareSlices(name, call, instance.exports, wasm);
} else if (name === "check_numeric_value_type") {
  numericTypes(call, programTables);
} else if (name === "opt_float_value") {
  floatValue(call, programTables);
} else if (name === "float_bits") {
  floatBits(call, instance.exports.s, instance.exports.memory);
} else if (name === "set_token_float" || name === "set_node_float") {
  floatSetter(name, call, instance.exports.s, instance.exports.memory);
} else if (name === "wb_f32" || name === "wb_f64") {
  floatWriter(name, call, instance.exports, wasm.scratch_bytes);
} else if (name === "check_literal_tree") {
  literalTree(call, programTables);
} else if (name === "cg_signature_slot" || name === "cg_data_slot") {
  byteSlots(name === "cg_signature_slot");
} else if (name === "check_effect_remove") {
  effectRemove(call, instance.exports.memory);
} else if (name in loopFunctions) {
  loopFunction(name, call, programTables, instance.exports, dir, wasm.scratch_bytes);
  if (name === "validation_checkfree") {
    const checkfree = 1n << 20n;
    const node = (flags, symbol = -1) => ({flags: BigInt.asIntN(64, flags), symbol});
    const run = (nodes, owners, start, want) => {
      const {p, readOnly} = programTables(nodes, [], owners.map(owner => ({owner})));
      readOnly(() => assert.equal(call(p, BigInt(start)), +want));
    };
    run([], [], -1, false);
    run([node(0n, -2147483648)], [], 0, false);
    // A set flag takes precedence over the symbol, even an invalid one.
    for (let bit = 0n; bit < 64n; bit++) {
      const flag = 1n << bit;
      run([node(flag)], [], 0, flag === checkfree);
      run([node(~flag, -1)], [], 0, flag !== checkfree);
    }
    run([node(checkfree, 2147483647)], [], 0, true);
    run([node(0n, 0)], [-1], 0, false);
    run([node(0n, 0)], [0], 0, false);
    // Node 64 is just beyond the walk from zero and is last from one.
    const path = Array.from({length: 64}, (_, i) => node(0n, i));
    const owners = path.map((_, i) => i + 1);
    run([...path, node(checkfree, 129)], owners, 0, false);
    run([...path, node(checkfree, 129)], owners, 1, true);
    run(path, owners, 0, false);
  }
} else if (name in recursiveQueries) {
  // A trap leaves the stack pointer inside the frames that it cut off.
  const {s} = instance.exports, top = s?.value;
  const framed = (...values) => {
    let after = top;
    try {
      const answer = call(...values);
      after = s.value;
      return answer;
    } finally {
      s.value = top;
      assert.equal(after, top);
    }
  };
  const {l} = instance.exports, size = wasm.scratch_bytes;
  recursiveQuery(name, size ? framed : call, programTables, size && {size, most: Math.floor((l.value - top) / size)});
} else if (name === "check_bottom") {
  bottomCheck(call, programTables);
} else if (name === "check_float_constant_tree") {
  floatTree(call, programTables);
} else if (name === "check_float_literal_tree") {
  floatLiteralTree(call, programTables);
} else if (name === "check_literal_scalar") {
  literalScalar(call, programTables);
} else if (rowSearches.includes(name)) {
  rowSearch(name, call, programTables, instance.exports, wasm);
} else if (name === "parse_find_ns_alias") {
  namespaceAliases(call, programTables, instance.exports, wasm);
} else if (name === "check_resolve_component") {
  resolveComponent(call, programTables, instance.exports);
} else if (name === "validation_contains_binding") {
  nestedCalls(call, programTables, instance.exports);
} else if (name === "validation_fresh_local") {
  nestedEntry(call, programTables, instance.exports);
} else if (["life_find", "life_effect_recursive"].includes(name)) {
  nestedScans(name, call, programTables);
} else if (name === "cg_heap_expr_mentions_sym") {
  heapSearch(call, programTables, instance.exports);
} else if (name === "check_in_defer_body") {
  deferBody(call, programTables, instance.exports.s);
} else if (name === "cg_decl_diverges") {
  declDiverges(call, programTables);
} else if (["life_storage_path", "check_function_cutoff", "opt_unwrap_wide_cast", "life_reached", "life_for_path", "validation_zero_layout", "cg_scalar_only_import", "life_frame_for"].includes(name)) {
  branchingWalk(name, call, programTables);
} else if (name === "cc_cursor_symbol" || name === "validation_array_type" || name === "check_storage_type") {
  afterWalk(name, call, programTables);
} else if (["cg_record_has_self", "check_namespace_in", "life_slice_slot_params"].includes(name)) {
  guardedWalk(name, call, programTables);
} else if (name === "check_init_binding" || name === "cg_record_initializer") {
  initializer(name, call, programTables);
} else if (["life_has_bytes", "life_set_has_nonstatic", "life_has_class_root"].includes(name)) {
  lifetimeWalk(name, call, programTables);
} else if (name === "life_root_class") {
  rootClass(call, programTables);
} else if (name === "life_kill_matches_root" || name === "life_root_is_slot_container") {
  lifetimeRoot(name, call, programTables);
} else if (name === "life_value_roots") {
  const types = [];
  for (const kind of [7, 6, 8, 0, 7n + (1n << 32n)]) {
    for (const length of [-1n, 0n, 1n, -(1n << 63n), 1n << 32n]) types.push({kind, length});
  }
  const {p, bytes, readOnly} = programTables([], types, []);
  const cases = [];
  for (const id of [-2147483648, -1, ...types.keys(), types.length, 2147483647]) {
    for (const refs of [-2147483648, -1, 0, 2147483647]) {
      const contents = ~refs;
      const at = 4099 + 37 * cases.length;
      bytes.writeInt32LE(id, at);
      bytes.writeInt32LE(refs, at + 8);
      bytes.writeInt32LE(contents, at + 12);
      cases.push({at, id, refs, contents});
    }
  }
  let count = 0, faults = 0;
  readOnly(() => {
    for (const {at, id, refs, contents} of cases) {
      if (id >= types.length) {
        assert.throws(() => call(p, at), /unreachable|unexpected import call/);
        faults++;
        continue;
      }
      const t = types[id];
      const expected = t?.kind === 7 && t.length >= 0 ? 0
        : t?.kind === 7 || t?.kind === 6 ? refs : contents;
      assert.equal(call(p, at), BigInt(expected));
      count++;
    }
  });
  console.log(name, "passed", count, "signed lifetime selections and", faults, "faults");
} else if (name === "cc_function_result") {
  const types = [];
  for (const kind of [10, 9, 11, 0, -1, 1n << 32n | 10n]) {
    for (const element of [0n, 123n, -1n, -(1n << 63n), (1n << 63n) - 1n]) {
      types.push({kind, element, count: 93n});
    }
  }
  const nodes = [-1, -2147483648, ...types.keys(), types.length, 2147483647].map(type => ({type}));
  const {p, readOnly} = programTables(nodes, types, []);
  readOnly(() => {
    for (const [i, node] of nodes.entries()) {
      const t = types[node.type];
      assert.equal(call(p, BigInt(i)), t?.kind === 10 ? t.element : 0n);
    }
    for (const i of [-1n, BigInt(nodes.length), 1n << 32n, -(1n << 63n)]) {
      assert.throws(() => call(p, i), /unreachable|unexpected import call/);
    }
  });
  console.log(name, "passed", nodes.length, "type lookups and 4 invalid node indices");
} else if (name === "check_index_value") {
  const types = [
    {kind: 3, indexType: 0}, {kind: 3, indexType: -1}, {kind: 4, indexType: 1},
    {kind: 3, indexType: (1n << 54n) + 1n}, {kind: 3, indexType: -(1n << 63n)},
  ];
  const nodes = [-1, -2147483648, 0, 1, 2, 3, 4, types.length].map(type => ({type}));
  const {p, readOnly} = programTables(nodes, types, []);
  let count = 0, faults = 0;
  readOnly(() => {
    for (const i of [-(1n << 63n), -1n, ...nodes.keys(), nodes.length]) {
      const t = nodes[i]?.type;
      for (const fallback of [-1n, 123n, 1n << 47n, -(1n << 63n)]) {
        const invoke = () => call(p, BigInt(i), fallback);
        if (i >= nodes.length || t >= types.length) {
          assert.throws(invoke, /unreachable|unexpected import call/);
          faults++;
        } else {
          const integer = types[t]?.kind === 3 && types[t].indexType >= 0;
          assert.equal(invoke(), integer ? BigInt(t) : fallback);
          count++;
        }
      }
    }
  });
  console.log(name, "passed", count, "type checks and", faults, "faults");
} else if (name === "opt_branch_cold") {
  const diverges = 1n << 36n;
  const nodes = [];
  for (const flags of [0n, 1n << 35n, diverges, 1n << 37n, -1n]) {
    for (const kind of [0, 32, 33, 34, 35, 36, -1]) nodes.push({kind, flags, last: 9999});
  }
  const end = nodes.length;
  for (const last of [-2147483648, -1, ...nodes.keys()]) nodes.push({kind: 11, flags: 0n, last});
  nodes.push({kind: 11, flags: 0n, last: end + 4}); // do not recurse into the final block
  nodes.push({kind: 11, flags: diverges, last: 9999}); // the first test short-circuits the invalid read
  nodes.push({kind: 11, flags: 0n, last: 9999});
  const {p, readOnly} = programTables(nodes, [], []);
  const terminal = n => !!(n.flags & diverges) || [33, 34, 35].includes(n.kind);
  readOnly(() => {
    assert.equal(call(p, -1n), 0);
    for (const [i, node] of nodes.entries()) {
      if (i === nodes.length - 1) break;
      const expected = terminal(node) || (node.kind === 11 && node.last >= 0 && terminal(nodes[node.last]));
      assert.equal(call(p, BigInt(i)), Number(expected));
    }
    for (const i of [nodes.length - 1, nodes.length]) {
      assert.throws(() => call(p, BigInt(i)), /unreachable|unexpected import call/);
    }
  });
  console.log(name, "passed", nodes.length, "branch tests and two reached faults");
} else if (name === "opt_array_element" || name === "cc_physical_load_name") {
  const rows = [
    {kind: 5, element: (1n << 54n) + 1n, length: 0},
    {kind: 7, element: 0, length: 0},
    {kind: 7, element: 1, length: 1}, // two references must not reach the array
    {kind: 7, element: -1, length: -1},
    {kind: 7, element: 5, length: 0},
    {kind: 3, element: 999, length: 0},
    {kind: 5, element: -9, length: -1},
    {kind: 7, element: 1n << 32n, length: 1n << 32n},
    {kind: 7, element: ids[0], length: ids[0]},
    {kind: (1n << 32n) + 7n, element: 0, length: 0},
  ];
  let valid = 0, invalid = 0;
  for (let n = 0; n <= rows.length; n++) {
    const types = rows.slice(0, n);
    const {p, readOnly, bytes} = programTables([], types, []);
    readOnly(() => {
      for (const i of [ids[0], -1n, ...rows.map((_, j) => BigInt(j)), BigInt(n), 1n << 32n, ids.at(-1)]) {
        const row = types[i];
        if (name === "cc_physical_load_name") {
          const expected = row?.kind === 7 && row.length === 0 ? "g_packed_load_" : "g_load_";
          const view = call(p, i);
          const base = Number(view & 0xffffffffn);
          assert.equal(view >> 32n, BigInt(expected.length));
          assert.deepEqual(bytes.subarray(base, base + expected.length), Buffer.from(expected));
        } else {
          const ty = row?.kind === 7 ? row.element : i;
          if (i >= n || ty >= n) {
            assert.throws(() => call(p, i), /unreachable|unexpected import call/);
            invalid++;
            continue;
          }
          const expected = types[ty]?.kind === 5 ? BigInt(types[ty].element) : -1n;
          assert.equal(call(p, i), expected);
        }
        valid++;
      }
    });
  }
  console.log(name, valid, "lookups and", invalid, "invalid accesses passed");
} else if (name === "opt_local_array_sym" || name === "opt_receiver_stable") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const p = 131, o = 541, symbols = 1297, facts = 2211, types = 2613;
  const receiver = name === "opt_receiver_stable";
  bytes.writeUInt32LE(1033, p + 48);
  bytes.writeUInt32LE(1065, p + 20);
  bytes.writeUInt32LE(facts, o);
  const rows = [
    // symbol flags, address-taken flags, type index
    [0n, 0, 0n], [0n, 0, 1n], [0n, 0, -1n], [2n, 0, 2n], [128n, 0, ids.at(-1)],
    [0n, 4, 2n], [1n, 0x80000000, 1n], [0n, 0, 2n], [0n, 0, 1n << 32n],
  ];
  rows.forEach(([flags, attr, type], i) => {
    bytes.writeBigInt64LE(flags, symbols + 112 * i + 40);
    bytes.writeBigInt64LE(type, symbols + 112 * i + 8);
    bytes.writeUInt32LE(attr, facts + 16 * i);
  });
  const kinds = [6n, 5n];
  kinds.forEach((kind, i) => bytes.writeBigInt64LE(kind, types + 180 * i));
  const indices = [ids[0], -1n, ...rows.map((_, i) => BigInt(i)), 9n, 1n << 32n, ids.at(-1)];
  let checks = 0, excluded = 0;
  for (const [ns, nf, nt] of [[0, 0, 0], [0, 1, 0], [7, 9, 2], [9, 7, 0], [9, 9, 1], [9, 9, 2]]) {
    tableHeader(bytes, 1033, symbols, ns);
    tableHeader(bytes, 1065, types, nt);
    bytes.writeUInt32LE(nf, o + 4);
    const lookup = i => {
      if (i < 0n || i >= nf) return false;
      if (i >= ns) return null;
      const [flags, attr, type] = rows[i];
      if ((flags & 130n) !== 0n || (attr & 4) || type < 0n) return false;
      return type < nt ? kinds[type] === 5n : null;
    };
    for (const i of indices) {
      for (const [field, pure] of receiver ? [[-1n, 0], [0n, 0], [1n, 0], [ids[0], 1], [-1n, 1]] : [[-1n, 0]]) {
        const expected = pure || (field < 0n && lookup(i));
        const invoke = () => receiver ? call(p, o, i, field, pure) : call(p, o, i);
        if (expected === null) {
          assert.throws(invoke, /unreachable|unexpected import call/);
          excluded++;
        } else {
          assert.equal(invoke(), Number(expected));
          checks++;
        }
      }
    }
  }
  assert(checks > 0 && excluded > 0);
  assert.equal(instance.exports.memory.buffer, memory);
  console.log(name, checks, "admitted cases and", excluded, "out-of-contract traps");
} else if (name === "opt_index_safe") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const p = 131, o = 541, symbols = 1297, facts = 2211;
  bytes.writeUInt32LE(1033, p + 48);
  bytes.writeUInt32LE(facts, o);
  const flags = [0n, 2n, 128n, 130n, 1n, -(1n << 63n), -1n];
  for (const [ns, nf] of [[0, 0], [1, 0], [0, 1], [5, 7], [7, 5], [7, 7]]) {
    tableHeader(bytes, 1033, symbols, ns);
    bytes.writeUInt32LE(nf, o + 4);
    for (const mask of [0, 1, 4, 5, 0x80000000, 0xffffffff]) {
      for (let i = 0; i < ns; i++) bytes.writeBigInt64LE(flags[i], symbols + 112 * i + 40);
      for (let i = 0; i < nf; i++) bytes.writeUInt32LE(mask, facts + 16 * i);
      const before = Buffer.from(bytes);
      for (const i of [ids[0], -1n, ...Array.from({length: 8}, (_, k) => BigInt(k)), 1n << 32n, ids.at(-1)]) {
        const expected = i >= 0n && i < ns && i < nf && (flags[i] & 130n) === 0n && (mask & 4) === 0;
        assert.equal(call(p, o, i), Number(expected));
      }
      assert.equal(instance.exports.memory.buffer, memory);
      assert(before.equals(bytes));
    }
  }
} else if (name === "opt_call_default") {
  const symbols = [];
  for (const flags of [0n, 64n, -65n, -1n]) {
    for (const index of [32n, 33n, 34n, 35n, (1n << 32n) + 33n]) symbols.push({flags, index});
  }
  for (const rows of [[], symbols]) {
    const {p, c: node, bytes} = programTables([], [], rows);
    const before = Buffer.from(bytes);
    for (const kind of [-1, 19, 20, 21]) for (const aux of [-2147483648, -1, 0, 1, 2147483647]) {
      for (const symbol of [-2147483648, -1, ...rows.keys(), rows.length, 2147483647]) {
        for (const dst of [bytes, before]) {
          dst.writeInt32LE(kind, node + 16);
          dst.writeInt32LE(symbol, node + 52);
          dst.writeInt32LE(aux, node + 60);
        }
        const entry = rows[symbol];
        const allowed = kind === 20 && aux >= 0 && entry && (entry.flags & 64n)
          && (entry.index === 33n || entry.index === 34n);
        assert.equal(call(p, node), allowed ? BigInt(aux) : -1n);
      }
    }
    assert(bytes.equals(before));
    assert.equal(instance.exports.a.value, 0);
  }
} else if (name === "opt_mul_safe") {
  const high = (1n << 63n) - 1n, low = -high - 1n;
  const values = new Set(lebVectors(true).map(([[v]]) => v));
  for (let k = 0n; k <= 63n; k++) {
    for (const sign of [-1n, 1n]) {
      for (const offset of [-1n, 0n, 1n]) {
        values.add(BigInt.asIntN(64, sign * (1n << k) + offset));
      }
    }
  }
  let accepted = 0, rejected = 0;
  for (const b of values) {
    const edges = b ? [low / b, high / b].flatMap(x => [x - 1n, x, x + 1n]) : [];
    for (const a of [...values, ...edges]) {
      if (a < low || a > high) continue;
      const product = a * b;
      const fits = low <= product && product <= high;
      assert.equal(call(a, b), Number(fits));
      if (fits) accepted++;
      else rejected++;
    }
  }
  assert(accepted && rejected);
  console.log(name, accepted, "representable products,", rejected, "overflows");
} else if (name === "opt_add_safe" || name === "opt_sub_safe") {
  const high = (1n << 63n) - 1n, low = -high - 1n;
  const samples = [low, low + 1n, low + 2n, -2n, -1n, 0n, 1n, 2n, high - 2n, high - 1n, high];
  for (let i = 2n; i < 63n; i++) samples.push(1n << i, -(1n << i));
  for (const b of samples) {
    const delta = name === "opt_add_safe" ? b : -b;
    const edge = (delta > 0n ? high : low) - delta;
    for (const a of [...samples, edge - 1n, edge, edge + 1n]) {
      if (a < low || a > high) continue;
      const result = name === "opt_add_safe" ? a + b : a - b;
      assert.equal(call(a, b), Number(low <= result && result <= high));
    }
  }
} else if (["bit_scan", "offset_mask", "logical_offset", "clear_low", "first_from"].includes(name)) {
  const high = 1n << 63n, mask = 2n * high - 1n;
  const words = new Set([0n, 1n, mask, 0x5555555555555555n, 0xaaaaaaaaaaaaaaaan]);
  const offsets = new Set([-high, -65n, -64n, -1n, 64n, 65n, high - 1n]);
  for (let bit = 0n; bit < 64n; ++bit) {
    offsets.add(bit);
    words.add(1n << bit);
    words.add(mask ^ (1n << bit));
  }
  function first(word, offset) {
    for (let i = offset; i < 64n; ++i) if ((word >> i) & 1n) return i;
    return -1n;
  }
  for (const word of words) {
    if (name === "bit_scan") {
      assert.equal(call(word), word ? first(word, 0n) : 64n);
      continue;
    }
    for (const cell of offsets) {
      const n = cell & 63n;
      const expected = name === "first_from" ? first(word, n)
                     : name === "offset_mask" ? word << n
                     : name === "logical_offset" ? word >> n
                     : word - (word % (1n << n));
      assert.equal(call(word, cell), BigInt.asIntN(64, expected));
    }
  }
  console.log(name, words.size * (name === "bit_scan" ? 1 : offsets.size), "bitmap cases");
} else if (["ratio", "residue", "tens", "units"].includes(name)) {
  const high = 1n << 63n, max = 2n * high - 1n;
  const values = new Set([0n, 1n, 9n, 10n, 99n, 100n, high - 1n, high, high + 1n, max,
                          ...lebVectors(false).map(([[v]]) => BigInt.asUintN(64, v))]);
  const variable = name === "ratio" || name === "residue";
  const mod = name === "residue" || name === "units";
  let exact = 0, traps = 0;
  for (const d of variable ? [0n, 1n, 2n, 3n, 10n, 11n, high - 1n, high, high + 1n, max] : [10n]) {
    for (const v of values) {
      if (!d) {
        assert.throws(() => call(v, d), /unreachable|unexpected import call/);
        traps++;
        continue;
      }
      const result = BigInt.asUintN(64, variable ? call(v, d) : call(v));
      assert.equal(result, mod ? v % d : v / d);
      exact++;
    }
  }
  assert(exact && (!variable || traps));
  console.log(name, exact, "unsigned results,", traps, "traps");
} else if (["ascii_single", "ascii_tens", "ascii_units", "digit_sum"].includes(name)) {
  const values = new Set(lebVectors(true).map(([[v]]) => v));
  for (let x = -12n; x <= 112n; x++) values.add(x);
  for (const v of values) {
    const digits = v.toString();
    const pair = /^[1-9][0-9]$/.test(digits);
    if (name === "digit_sum") {
      assert.equal(call(v), pair ? BigInt(digits[0]) + BigInt(digits[1]) : 0n);
    } else {
      const active = name === "ascii_single" ? /^[0-9]$/.test(digits) : pair;
      assert.equal(call(v), active ? digits.charCodeAt(name === "ascii_units" ? 1 : 0) : 0);
    }
  }
  console.log(name, values.size, "signed inputs including every one- and two-digit number");
} else if (["decimal_tens", "decimal_digit", "repeated_digit"].includes(name)) {
  const values = new Set(lebVectors(true).map(([[v]]) => v));
  for (let x = -12n; x <= 112n; x++) values.add(x);
  for (const v of values) {
    const pair = v >= 10n && v < 100n;
    if (name === "repeated_digit") {
      assert.equal(call(v), Number(pair && v % 11n === 0n));
    } else {
      const expected = pair ? BigInt(v.toString()[name === "decimal_tens" ? 0 : 1]) : 0n;
      assert.equal(call(v), expected);
    }
  }
  console.log(name, values.size, "signed inputs including every two-digit number");
} else if (["remainder", "decimal", "letter"].includes(name)) {
  const moduli = {decimal: 10n, letter: 26n};
  const fixed = moduli[name], min = -(1n << 63n), max = ~min;
  const divisors = fixed ? [fixed] : [min, min + 1n, -26n, -10n, -3n, -1n, 0n, 1n, 2n, 3n, 10n, 26n, max];
  const values = new Set([min, max, ...lebVectors(true).map(([[v]]) => v)]);
  let exact = 0, traps = 0;
  for (const d of divisors) {
    const m = d < 0n ? -d : d;
    for (const x of [...values, d - 1n, d, d + 1n, -d - 1n, -d, -d + 1n]) {
      const v = BigInt.asIntN(64, x);
      if (!d) {
        assert.throws(() => call(v, d), /unreachable|unexpected import call/);
        traps++;
        continue;
      }
      const r = fixed ? call(v) : call(v, d);
      assert(0n <= r && r < m);
      assert.equal((v - r) % d, 0n);
      exact++;
    }
  }
  assert(exact && (fixed || traps));
  console.log(name, exact, "Euclidean residues,", traps, "traps");
} else if (name === "divide" || name === "check_align") {
  const min = -(1n << 63n), max = ~min, wrap = x => BigInt.asIntN(64, x);
  const values = new Set(lebVectors(true).map(([[v]]) => v));
  const divisors = [min, min + 1n, -17n, -3n, -2n, -1n, 0n, 1n, 2n, 3n, 7n, 8n, 16n, 17n, 255n, max];
  let exact = 0, wrapping = 0, traps = 0;
  for (const b of divisors) {
    for (const a of [...values, wrap(max - b), wrap(max - b + 1n), wrap(-b), wrap(b - 1n), b, wrap(b + 1n)]) {
      if (name === "divide") {
        if (b === 0n || (a === min && b === -1n)) {
          assert.throws(() => call(a, b), /unreachable|unexpected import call/);
          traps++;
          continue;
        }
        const q = call(a, b);
        assert.equal(q, a / b);
        assert.equal(q * b + a % b, a);
        exact++;
      } else {
        const value = call(a, b);
        if (b <= 1n) {
          assert.equal(value, a);
          exact++;
          continue;
        }
        const sum = wrap(a + b), end = wrap(sum - 1n);
        const expected = (end / b) * b;
        assert.equal(value, wrap(expected));
        if (sum !== a + b || end !== sum - 1n || expected !== value) {
          wrapping++;
          continue;
        }
        assert.equal(value % b, 0n);
        if (a >= 0n) {
          assert(a <= value && value < a + b);
          assert.equal(value, a + (b - a % b) % b);
        }
        exact++;
      }
    }
  }
  assert(exact && (name === "divide" ? traps : wrapping));
  console.log(name, exact, "in range,", wrapping, "wrapping,", traps, "traps");
} else if (["multiply", "left_stride", "right_stride", "chunk_offset", "four_bytes", "eight_bytes",
            "double_left", "double_right", "unit_stride", "zero_stride"].includes(name)) {
  const factors = {left_stride: 1n << 32n, right_stride: 1n << 32n, chunk_offset: 16n,
                   four_bytes: 4n, eight_bytes: 8n, double_left: 2n, double_right: 2n,
                   unit_stride: 1n, zero_stride: 0n};
  const values = [ids[0], ids.at(-1), -17n, -2n, -1n, 0n, 1n, 2n, 17n];
  let exact = 0, wrapping = 0;
  for (const factor of name === "multiply" ? values : [factors[name]]) {
    const operands = new Set(values);
    if (factor) {
      const bound = (1n << 63n) / factor;
      for (let d = -2n; d <= 2n; d++) {
        operands.add(BigInt.asIntN(64, bound + d));
        operands.add(BigInt.asIntN(64, -bound + d));
      }
    }
    for (const x of operands) {
      const actual = name === "multiply" ? call(x, factor) : call(x);
      assert.equal(actual, BigInt.asIntN(64, x * factor));
      if (actual === x * factor) exact++;
      else wrapping++;
    }
  }
  assert(exact);
  assert.equal(wrapping > 0, name !== "unit_stride" && name !== "zero_stride");
  console.log(name, exact, "in range and", wrapping, "wrapping cases");
} else if (["from_minus_one", "from_minus_two", "from_minus_thousand"].includes(name)) {
  const left = {from_minus_one: -1n, from_minus_two: -2n, from_minus_thousand: -1000n}[name];
  const low = -(1n << 31n), high = -low - 1n;
  const last = left - low;
  let wrapped = 0;
  // Check both signed endpoints and every input that overflows.
  const cases = new Set([low, low + 1n, -1n, 0n, 1n]);
  for (let x = last - 1n; x <= high; x++) cases.add(x);
  for (const x of cases) {
    const answer = left - x;
    if (answer < low) wrapped++;
    assert.equal(BigInt(call(Number(x))), BigInt.asIntN(32, answer));
  }
  assert.equal(BigInt(wrapped), high - last);
} else if (["add_i32", "sub_i32", "add_narrow_left", "add_narrow_right",
            "sub_narrow_left", "sub_narrow_right"].includes(name)) {
  const add = name.startsWith("add"), left = !name.endsWith("right");
  const width = name.endsWith("i32") ? 32 : 64;
  const low = -(1n << BigInt(width - 1)), high = -low - 1n;
  const edges = [low - 1n, low, low + 1n, high - 1n, high, high + 1n];
  const seen = new Set();
  const min = -(1n << 31n), max = -min - 1n;
  const words = [min, min + 1n, -2n, -1n, 0n, 1n, 2n, max - 1n, max];
  for (const x of words) {
    // Solve for y at and just across each output boundary, in both operand orders.
    const near = edges.map(z => add ? z - x : left ? x - z : z + x);
    for (const y of new Set([...words, low, high, ...near])) {
      if (y < low || y > high) continue;
      const [a, b] = left ? [x, y] : [y, x];
      const result = add ? a + b : a - b;
      const wide = width === 32 ? Number(y) : y;
      const actual = left ? call(Number(x), wide) : call(wide, Number(x));
      // The exact proof stops at overflow. Release Wasm wraps there.
      assert.equal(BigInt(actual), BigInt.asIntN(width, result));
      seen.add(result);
    }
  }
  for (const z of edges) assert(seen.has(z));
} else if (["add", "subtract", "cg_binding_result_type", "cg_align"].includes(name)) {
  const high = (1n << 63n) - 1n, low = -high - 1n;
  const inputs = [low, low + 1n, low + 2n, -256n, -2n, -1n, 0n, 1n, 2n, 3n,
    4n, 8n, 15n, 16n, 256n, high - 2n, high - 1n, high];
  for (const a of inputs) {
    if (name === "cg_binding_result_type") {
      assert.equal(call(a), BigInt.asIntN(64, -2n - a));
      continue;
    }
    for (const b of inputs) {
      // BigInt is unbounded. Only truncate at the Wasm boundary.
      let answer;
      if (name === "add") answer = a + b;
      if (name === "subtract") answer = a - b;
      if (name === "cg_align") {
        answer = b <= 1n ? a : (a + b - 1n) & -b;
        if (b > 1n && (b & (b - 1n)) === 0n) {
          const remainder = ((a % b) + b) % b;
          assert.equal(answer, remainder === 0n ? a : a + b - remainder);
        }
      }
      assert.equal(call(a, b), BigInt.asIntN(64, answer));
    }
  }
} else if (name === "ready" || name === "exact") {
  const pattern = (1n << 62n) | (1n << 8n) | 1n;
  const exact = (1n << 63n) - 2n;
  for (const word of [0n, -1n, pattern, exact]) {
    const flags = Array.from({length: 64}, (_, i) => word ^ (1n << BigInt(i)));
    for (const x of [word, ...flags]) {
      const expected = name === "ready" ? (x & pattern) === pattern : x === exact;
      assert.equal(call(x), Number(expected));
    }
  }
} else if (recordWriters.includes(name)) {
  recordWriter(name, call, instance, signature, wasm);
} else if (name === "check_list_at") {
  cachedList(call, instance.exports);
} else if (name === "check_find_member") {
  memberLookup(call, programTables);
} else if (name === "check_binding_at" || name === "check_interval_at") {
  countingRow(name, call, instance.exports, wasm);
} else if (name === "lex_skip_body") {
  skipBody(call, instance.exports.memory);
} else if (name === "token_column") {
  tokenColumn(call, instance.exports.memory);
} else if (name === "check_has_format_hooks") {
  formatHooks(call, instance.exports, wasm);
} else if (name === "driver_daemon_sock") {
  daemonSock(call, instance.exports.memory, {signature, wasm});
} else if (name === "life_prep_ev") {
  prepEvent(call, instance.exports.memory, {signature, wasm});
} else if (name === "check_name_literal") {
  nameLiteral(call, instance.exports);
} else if (name === "lin_fresh_remove") {
  freshRemove(call, instance.exports.memory);
} else if (listRebuilds.has(name)) {
  listRehash(name, call, instance.exports, wasm);
} else if (name === "life_reads_rehash") {
  readRehash(call, instance.exports.memory);
} else if (stepWriters.includes(name)) {
  stepWriter(name, call, instance, {signature, wasm, partial});
} else if (name === "cg_value_array_receiver") {
  const {name: flag, address} = signature.globals[0];
  assert.equal(flag, "cg_dynamic_heap");
  const effect = 1n << 61n;
  const nodes = [], symbols = [], calls = [], targets = [];
  const types = Array.from({length: 13}, () => ({kind: 5, array: 1, length: 4}));
  // Every row in calls uses a separate function, symbol and result type.
  function addCall(result, eligible, {kind = 20, flags = 1, remote = true, present = true} = {}) {
    const type = types.push({element: result}) - 1;
    const functionSymbol = symbols.push({type}) - 1;
    const fn = nodes.push({symbol: functionSymbol, flags: remote ? effect : 0n}) - 1;
    const symbol = symbols.push({flags, node: present ? fn : -1}) - 1;
    const id = nodes.push({kind, symbol}) - 1;
    calls.push({id, eligible});
  }
  const ordinary = types.push({kind: 5, array: 1, length: 4}) - 1;
  addCall(ordinary, true);
  addCall(ordinary, false, {kind: 21});
  addCall(ordinary, false, {flags: 2});
  addCall(ordinary, false, {remote: false});
  addCall(ordinary, false, {present: false});
  for (const id of [-1, 0, 12, 1n << 32n]) addCall(id, false);
  for (const array of [0, 1, 2, 3, 4]) {
    const result = types.push({kind: array === 1 ? 6 : 5, array, length: 4, count: -1}) - 1;
    addCall(result, false);
    for (const length of [4, 8]) {
      const type = types.push({array, length}) - 1;
      for (const elements of [0, 1]) targets.push({type, elements});
    }
  }
  // Recover the copied record from its physical address for every
  // result, including the early returns. The last five bytes are padding.
  const {p, c, bytes} = programTables(nodes, types, symbols, targets);
  const dest = instance.exports.s.value;
  const base = bytes.readUInt32LE(bytes.readUInt32LE(c + 53));
  assert.equal(wasm.scratch_bytes, 72);
  assert(dest >= 1200 && dest + 72 <= base);
  bytes.fill(0x9c, dest, dest + 72);
  const before = Buffer.from(bytes);
  for (const heap of [0, 1]) {
    bytes[address] = before[address] = heap;
    for (const {id, eligible} of calls) for (const [i, t] of targets.entries()) {
      const to = types[t.type];
      const grow = to.array === 3 || to.array === 4;
      const expected = grow ? !heap : t.elements || (to.array === 1 && to.length !== 4);
      assert.equal(call(p, c, BigInt(id), BigInt(i)), Number(eligible && expected));
      assert.equal(instance.exports.s.value, dest);
      assert.equal(instance.exports.a.value, 0);
      const start = base + 67 * i;
      assert(bytes.subarray(dest, dest + 67).equals(before.subarray(start, start + 67)));
    }
  }
  assert(bytes.subarray(0, dest).equals(before.subarray(0, dest)));
  assert(bytes.subarray(dest + 67).equals(before.subarray(dest + 67)));
  for (const [node, at] of [[-1n, 0n], [BigInt(calls[1].id), BigInt(targets.length)]]) {
    assert.throws(() => call(p, c, node, at), /unreachable|unexpected import call/);
    instance.exports.s.value = dest;
  }
} else if (name === "cg_zero_default_scalar") {
  const types = [{kind: 3, storage: 0}, {kind: 3, storage: 32}, {kind: 2}, {kind: 4},
                 {kind: 6}, {kind: 1}, {kind: 7}];
  const nodes = [];
  for (const kind of [12, 13, 15, 24, 25]) for (const first of [-1, 0, 1]) {
    for (const integer of [0n, -(1n << 63n), 1n, -(1n << 63n) + 1n, -1n, 0x7ff0000000000000n]) {
      nodes.push({kind, integer, first});
    }
  }
  const {p, readOnly} = programTables(nodes, types, []);
  const word = Buffer.alloc(8);
  readOnly(() => {
    for (const id of [-1, ...types.keys(), types.length, 1n << 32n]) {
      const t = types[id];
      const tag = t?.storage ? undefined : ({2: 15, 3: 12, 4: 13, 6: 24})[t?.kind];
      for (const i of [-1, ...nodes.keys(), nodes.length]) {
        const node = nodes[i];
        if (tag && i === nodes.length) {
          assert.throws(() => call(p, BigInt(id), BigInt(i)), /unreachable|unexpected import call/);
          continue;
        }
        let expected = !!tag && i < 0;
        if (node && node.kind === tag) {
          word.writeBigInt64LE(node.integer);
          expected = tag === 13 ? word.readDoubleLE() === 0
            : tag === 24 ? node.first < 0 : node.integer === 0n;
        }
        assert.equal(call(p, BigInt(id), BigInt(i)), Number(expected));
      }
    }
  });
} else if (name === "cc_thread_function") {
  const types = [{kind: 10}, {kind: 1}, {kind: 10}];
  const nodes = [];
  for (const kind of [3, 5]) for (const type of [-1, 0, 1, 2, 3]) {
    for (let bits = 0; bits < 16; bits++) {
      const flags = [7n, 8n, 13n, 16n].reduce((acc, bit, i) =>
        bits & (1 << i) ? acc | (1n << bit) : acc, -(1n << 63n));
      nodes.push({kind, type, flags});
    }
  }
  const {p, bytes} = programTables(nodes, types, []);
  const base = bytes.readUInt32LE(bytes.readUInt32LE(p + 16));
  const dest = instance.exports.s.value;
  assert.equal(wasm.scratch_bytes, 64);
  assert(dest >= 1200 && dest + 64 <= base);
  const before = Buffer.from(bytes);
  for (const [i, {flags, kind, type}] of nodes.entries()) {
    const thread = !!(flags & (1n << 16n)), checked = !!(flags & 256n);
    const reachable = !!(flags & (1n << 13n)), generic = !!(flags & 128n);
    const readType = kind === 3 && thread && checked && reachable && !generic && type >= 0;
    if (readType && type >= types.length) {
      assert.throws(() => call(p, BigInt(i)), /unreachable|unexpected import call/);
      instance.exports.s.value = dest;
      continue;
    }
    assert.equal(call(p, BigInt(i)), Number(readType && types[type].kind === 10));
    assert.equal(instance.exports.s.value, dest);
    assert.equal(instance.exports.a.value, 0);
    const at = base + 64 * i;
    assert(bytes.subarray(dest, dest + 64).equals(before.subarray(at, at + 64)));
  }
  assert(bytes.subarray(0, dest).equals(before.subarray(0, dest)));
  assert(bytes.subarray(dest + 64).equals(before.subarray(dest + 64)));
} else if (["cc_physical_cell_width", "ci_index_global", "ci_prefix"].includes(name)) {
  const symbols = [{flags: 2n}, {flags: 1n}, {flags: -3n}, {flags: -1n}];
  const types = [];
  if (name === "cc_physical_cell_width") {
    for (const kind of [3, 5, 6, 7]) for (const array of [0, 1]) for (const element of [6, 7]) {
      for (const storage of [0, 32, -1]) {
        const k = BigInt(types.length);
        types.push({kind, array, element, storage, length: (1n << 48n) + k, size: -97n - k});
      }
    }
  } else if (name === "ci_prefix") {
    for (const kind of [5, 6, 7]) for (const array of [-1, 0, 1, 2, 3, 4, 5]) {
      for (const count of [-1, 0, 10]) for (const length of [-1n, 0n, 1n, 4n, 1n << 44n]) {
        types.push({kind, array, count, length});
      }
    }
  } else {
    for (const indexType of [-1, 0, 1n << 44n]) {
      for (const pool of [-1, ...symbols.keys(), symbols.length, 1n << 32n]) types.push({indexType, pool});
    }
  }
  const {p, bytes} = programTables([], types, symbols);
  const base = bytes.readUInt32LE(bytes.readUInt32LE(p + 20));
  const dest = instance.exports.s.value;
  assert.equal(wasm.scratch_bytes, 184);
  assert(dest >= 1200 && dest + 184 <= base);
  bytes.fill(0xa6, dest, dest + 184);
  const before = Buffer.from(bytes);
  for (const [i, t] of types.entries()) {
    let expected;
    if (name === "cc_physical_cell_width") {
      const byLength = t.kind === 7 || (t.kind === 5 && t.array === 1 && t.element === 6);
      expected = byLength ? t.length : t.kind === 3 && t.storage ? 0n : t.size;
    } else if (name === "ci_prefix") {
      if (t.kind === 6 || [3, 4].includes(t.array)) expected = 8n;
      else if (t.array === 1) expected = t.length;
      else if (t.array === 2 && t.count >= 0) expected = t.length > 0n ? t.length : 1n;
      else expected = 0n;
    } else {
      expected = Number(t.indexType >= 0 && !!((symbols[t.pool]?.flags ?? 0n) & 2n));
    }
    bytes.fill(0xa6, dest, dest + 180);
    assert.equal(call(p, BigInt(i)), expected);
    assert.equal(instance.exports.s.value, dest);
    assert.equal(instance.exports.a.value, 0);
    const start = base + 180 * i;
    assert(bytes.subarray(dest, dest + 180).equals(before.subarray(start, start + 180)));
    assert.equal(bytes.readUInt32LE(dest + 180), 0xa6a6a6a6);
  }
  assert(bytes.subarray(0, dest).equals(before.subarray(0, dest)));
  assert(bytes.subarray(dest + 180).equals(before.subarray(dest + 180)));
  for (const bad of [-1n, BigInt(types.length), 1n << 32n]) {
    assert.throws(() => call(p, bad), /unreachable|unexpected import call/);
    instance.exports.s.value = dest;
  }
} else if (name === "life_same") {
  const types = [];
  for (let kind = 0; kind <= 11; kind++) {
    const row = {kind, declaration: 2, count: 8, element: -1, flags: 4n, array: 1};
    types.push(row, {...row, flags: 6n});
    for (const field of ["declaration", "count", "element", "flags", "array"]) {
      types.push({...row, [field]: BigInt(row[field]) + 1n});
    }
  }
  const {p, readOnly} = programTables([], types, []);
  const equal = (x, y) => {
    if (x.kind !== y.kind) return false;
    switch (x.kind) {
      case 8: case 9: return x.declaration === y.declaration;
      case 3: return x.count === y.count && !((x.flags ^ y.flags) & 1n);
      case 4: return x.count === y.count;
      case 5: return x.array === y.array && x.element === y.element;
      case 6: case 7: return x.element === y.element;
      default: return true;
    }
  };
  readOnly(() => {
    for (const a of [ids[0], -1n, ...types.keys(), 1n << 32n, ids.at(-1)]) {
      assert.equal(call(p, BigInt(a), BigInt(a)), 1);
      assert.equal(call(p, BigInt(a), -1n), Number(a === -1n));
      assert.equal(call(p, -1n, BigInt(a)), Number(a === -1n));
    }
    types.forEach((x, i) => types.forEach((y, j) => {
      assert.equal(call(p, BigInt(i), BigInt(j)), Number(equal(x, y)));
    }));
  });
  for (const bad of [BigInt(types.length), 1n << 32n]) {
    assert.throws(() => call(p, bad, 0n), /unreachable|unexpected import call/);
    assert.throws(() => call(p, 0n, bad), /unreachable|unexpected import call/);
  }
} else if (name === "cc_prefix") {
  const types = [];
  for (const array of [-1, 0, 1, 2, 3]) for (const count of [ids[0], -1n, 0n, ids.at(-1)]) {
    for (const length of [ids[0], -1n, 0n, 1n, 4n, ids.at(-1)]) types.push({array, count, length});
  }
  const {p, readOnly} = programTables([], types, []);
  readOnly(() => {
    types.forEach(({array, count, length}, i) => {
      const expected = array === 1 && length > 0n ? length
        : array === 2 && count >= 0n ? (length > 0n ? length : 1n) : 0n;
      assert.equal(call(p, BigInt(i)), expected);
    });
  });
  for (const id of [-1n, BigInt(types.length), 1n << 32n]) {
    assert.throws(() => call(p, id), /unreachable|unexpected import call/);
  }
} else if (name === "life_elsewhere") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const roots = [], frames = [-1n, 0n, 1n, (1n << 32n) + 1n, ids.at(-1)];
  for (const frame of [-2147483648, -1, 0, 1, 2, 3, 4, 5, 2147483647]) {
    for (const owner of [-2147483648, -1, 0, 1, 2, 2147483647]) roots.push({frame, owner});
  }
  const p = 131, f = bytes.length - 704 * frames.length, r = f - 63 * roots.length;
  tableHeader(bytes, p + 64, r, roots.length);
  tableHeader(bytes, p + 256, f, frames.length);
  roots.forEach(({frame, owner}, i) => {
    bytes.writeInt32LE(frame, r + i * 63 + 4);
    bytes.writeInt32LE(owner, r + i * 63 + 52);
  });
  frames.forEach((island, i) => bytes.writeBigInt64LE(island, f + i * 704 + 334));
  for (const island of frames) {
    bytes.writeBigInt64LE(island, p + 2720);
    const before = Buffer.from(bytes);
    roots.forEach(({frame, owner}, i) => {
      if (frame >= frames.length) return;
      const elsewhere = (frame > 0 && frames[frame] !== island) || (owner >= 0 && BigInt(owner) !== island);
      assert.equal(call(p, BigInt(i)), Number(elsewhere));
    });
    assert.equal(instance.exports.memory.buffer, memory);
    assert.equal(instance.exports.a.value, 0);
    assert(bytes.equals(before));
  }
  for (const root of [-1, roots.length - 1, roots.length]) {
    assert.throws(() => call(p, BigInt(root)), /unreachable|unexpected import call/);
  }
} else if (name === "check_is_value_cfg" || name === "cg_emit_type") {
  const nodes = [];
  for (const kind of [-1, ...Array.from({length: 50}, (_, i) => i), 2147483647]) {
    for (const type of [-2147483648, -1, 0, 7, 2147483647]) {
      for (const flags of [0n, 64n, 1n << 25n, 1n << 36n, -1n]) nodes.push({kind, type, flags});
    }
  }
  const {p, readOnly} = programTables(nodes, [], []);
  readOnly(() => {
    nodes.forEach(({kind, type, flags}, i) => {
      if (name === "cg_emit_type") {
        const diverges = Boolean(flags & (1n << 36n)) && ![3, 43, 12, 13, 14, 15, 16, 17].includes(kind);
        assert.equal(call(p, BigInt(i)), type < 0 && diverges ? 0n : BigInt(type));
      } else {
        for (const breaks of [0, 1]) {
          const yes = kind === 27 || kind === 31 || (kind === 11 && Boolean(flags & 64n))
            || (breaks && (kind === 30 || (kind === 11 && Boolean(flags & (1n << 25n)))));
          assert.equal(call(p, BigInt(i), breaks), Number(yes));
        }
      }
    });
  });
  for (const id of [-1n, BigInt(nodes.length), 1n << 32n]) {
    assert.throws(() => call(p, id, 0), /unreachable|unexpected import call/);
  }
} else if (["lin_holds_nothing", "validation_builtin", "cg_result_channels", "cg_fixed_result_channel"].includes(name)) {
  const nodes = [], symbols = [];
  for (const flags of [0n, 64n, -65n, -1n]) {
    for (const index of [-1n, 14n, 15n, (1n << 32n) + 14n]) symbols.push({flags, index});
  }
  for (const kind of [0, 11, 16, 19, 20, 21, 24, 27, 28, 30, 31, 44]) {
    for (const symbol of [-1, ...symbols.keys(), symbols.length, 2147483647]) {
      for (const flags of [0n, 1n << 33n]) nodes.push({kind, symbol, flags, first: -1, right: -1, third: -1});
    }
  }
  for (const field of ["first", "right", "third"]) {
    nodes.push({kind: 24, first: -1, right: -1, third: -1, [field]: 0, symbol: -1, flags: 0n});
  }
  const {p, readOnly} = programTables(nodes, [], symbols);
  const bad = [];
  const validation = name === "validation_builtin";
  const linear = name === "lin_holds_nothing";
  readOnly(() => {
    if (linear || validation) assert.equal(call(p, -1n, 14n), 0);
    else bad.push(-1);
    nodes.forEach(({kind, symbol, flags, first, right, third}, i) => {
      const dispatch = name === "cg_result_channels" && (flags & (1n << 33n)) !== 0n;
      if (kind === 20 && symbol >= symbols.length && !dispatch) return bad.push(i);
      const builtin = symbol >= 0 && symbol < symbols.length && Boolean(symbols[symbol].flags & 64n);
      if (validation) {
        for (const index of [14n, 15n, -1n, (1n << 32n) + 14n]) {
          const yes = kind === 20 && builtin && symbols[symbol].index === index;
          assert.equal(call(p, BigInt(i), index), Number(yes));
        }
      } else {
        const yes = linear
          ? kind === 16 || (kind === 24 && Math.max(first, right, third) < 0)
            || (kind === 20 && builtin && symbols[symbol].index === 14n)
          : kind === 20 ? !dispatch && !builtin : [11, 27, 28, 30, 31, 44].includes(kind);
        assert.equal(call(p, BigInt(i)), Number(yes));
      }
    });
  });
  for (const i of [...bad, nodes.length, 1n << 32n]) {
    assert.throws(() => call(p, BigInt(i), 14n), /unreachable|unexpected import call/);
  }
} else if (["cg_storage_binding", "cc_storage_binding", "root_struct_type", "check_literal_parameter",
            "validation_optional", "check_own_local"].includes(name)) {
  const nodes = [], types = [], symbols = [];
  const root = 1n << 43n;
  const trap = /unreachable|unexpected import call/;
  // Every valid link reaches an actual row. An invalid link must be
  // skipped on a short circuit and trap when the next field is needed.
  if (name.endsWith("_storage_binding")) {
    for (const kind of [-2147483648, -1, 0, 3, 4, 5, 9, 10, 11, 47, 48, 49, 2147483647]) nodes.push({kind});
    for (const node of [ids[0], -1, ...nodes.map((_, i) => nodes.length - 1 - i)]) symbols.push({node});
    const valid = symbols.length;
    for (const node of [nodes.length, 1n << 32n, ids.at(-1)]) symbols.push({node});
    const {p, readOnly} = programTables(nodes, types, symbols);
    readOnly(() => {
      for (let i = 0; i < valid; i++) {
        const node = symbols[i].node;
        assert.equal(call(p, BigInt(i)), Number(node >= 0 && [4, 10, 48].includes(nodes[node].kind)));
      }
    });
    for (const i of [-1, valid, valid + 1, valid + 2, symbols.length, 1n << 32n]) {
      assert.throws(() => call(p, BigInt(i)), trap);
    }
  } else if (name === "root_struct_type") {
    for (const kind of [-1, 4, 5, 6]) for (const flags of [0n, root, ~root, -1n]) nodes.push({kind, flags});
    for (const kind of [7, 8, 9]) {
      for (const declaration of [-1, ...nodes.keys(), nodes.length, 1n << 32n]) types.push({kind, declaration});
    }
    const {p, readOnly} = programTables(nodes, types, symbols);
    readOnly(() => {
      for (const i of [ids[0], -1n]) assert.equal(call(p, i), 0);
      types.forEach(({kind, declaration}, i) => {
        if (kind === 8 && declaration >= nodes.length) return;
        const row = nodes[declaration];
        const yes = kind === 8 && declaration >= 0 && row.kind === 5 && (row.flags & root) !== 0n;
        assert.equal(call(p, BigInt(i)), Number(yes));
      });
    });
    types.forEach(({kind, declaration}, i) => {
      if (kind === 8 && declaration >= nodes.length) assert.throws(() => call(p, BigInt(i)), trap);
    });
    assert.throws(() => call(p, BigInt(types.length)), trap);
  } else if (name === "validation_optional") {
    for (const kind of [6, 7, 8]) for (const flags of [0n, 2n, -3n, -1n]) types.push({kind, flags});
    for (const type of [-2147483648, -1, ...types.keys(), types.length, 2147483647]) nodes.push({type});
    const {p, readOnly} = programTables(nodes, types, symbols);
    readOnly(() => {
      for (const i of [ids[0], -1n]) assert.equal(call(p, i), 0);
      nodes.forEach(({type}, i) => {
        if (type >= types.length) return;
        const yes = type >= 0 && types[type].kind === 7 && (types[type].flags & 2n) !== 0n;
        assert.equal(call(p, BigInt(i)), Number(yes));
      });
    });
    for (const i of [nodes.length - 2, nodes.length - 1, nodes.length, 1n << 32n]) {
      assert.throws(() => call(p, BigInt(i)), trap);
    }
  } else {
    const own = name === "check_own_local";
    for (const kind of [7, 6, 8]) types.push({kind});
    for (const type of [-1, 1, 0, 2, 3, 1n << 32n]) {
      for (const owner of [-1, 0, 1, (1n << 32n) + 1n]) {
        for (const flags of [0n, 2n, 256n, -1n]) symbols.push({type, owner, flags});
      }
    }
    for (const kind of [16, 17, 18]) {
      for (const symbol of [-2147483648, -1, ...symbols.keys(), symbols.length, 2147483647]) {
        nodes.push({kind, symbol});
      }
    }
    const {p, c, bytes, readOnly} = programTables(nodes, types, symbols);
    for (const fn of own ? [-1n, 0n, 1n, (1n << 32n) + 1n] : [0n]) {
      bytes.writeBigInt64LE(fn, c + 1424);
      const query = index => own ? call(p, c, BigInt(index)) : call(p, BigInt(index));
      const bad = [];
      readOnly(() => {
        for (const i of [ids[0], -1n]) assert.equal(query(i), 0);
        nodes.forEach(({kind, symbol}, i) => {
          let yes = fn >= 0n && kind === 17 && symbol >= 0;
          if (yes) {
            if (symbol >= symbols.length) return bad.push(i);
            const {owner, flags, type} = symbols[symbol];
            if (own) {
              yes = BigInt(owner) === fn && !(flags & 2n) && type >= 0;
              if (yes && type >= types.length) return bad.push(i);
              yes = yes && types[type].kind !== 7;
            } else yes = (flags & 256n) !== 0n;
          }
          assert.equal(query(i), Number(yes));
        });
        if (fn < 0n) assert.equal(query(nodes.length), 0);
      });
      if (fn >= 0n) bad.push(nodes.length, 1n << 32n);
      for (const i of bad) assert.throws(() => query(i), trap);
    }
  }
} else if (["cg_result_type", "cc_pool_mode", "cg_global_pool_stride"].includes(name)) {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const p = 131;
  const table = (offset, header, first, n) => {
    bytes.writeUInt32LE(header, p + offset);
    bytes.writeUInt32LE(first, header);
    bytes.writeUInt32LE(n, header + 4);
    bytes.writeUInt32LE(0, header + 20);
  };
  const stride = name === "cg_global_pool_stride";
  const m = 2041;
  bytes.writeBigInt64LE(0n, m + 476);
  const lookup = i => stride ? call(p, m, BigInt(i)) : call(p, BigInt(i));
  const missing = i => assert.throws(() => lookup(i), /unreachable|unexpected import call/);
  table(16, 1053, bytes.length, 0);
  table(20, 1093, bytes.length, 0);
  table(48, 1133, bytes.length, 0);
  for (const i of [ids[0], -1n]) assert.equal(lookup(i), 0n);
  if (name === "cg_result_type") {
    const returns = [-1n, ids[0], 77n, 0n, ids.at(-1)];
    const typeIDs = [4n, 3n, 1n, 0n, 2n, -1n, 5n, 1n << 32n];
    const symbols = [-1, -2147483648, 2, 4, 0, 3, 1, 8, 2147483647, 5, 6, 7];
    const types = bytes.length - 180 * returns.length;
    const syms = types - 112 * typeIDs.length;
    const nodes = syms - 64 * symbols.length;
    bytes.fill(0x5b, nodes);
    table(16, 1053, nodes, symbols.length);
    symbols.forEach((v, i) => bytes.writeInt32LE(v, nodes + 64 * i + 52));
    for (const i of [0, 1]) assert.equal(lookup(i), 0n);
    table(20, 1093, types, returns.length);
    table(48, 1133, syms, typeIDs.length);
    typeIDs.forEach((v, i) => bytes.writeBigInt64LE(v, syms + 112 * i + 8));
    returns.forEach((v, i) => bytes.writeBigInt64LE(v, types + 180 * i + 8));
    const before = Buffer.from(bytes);
    for (let i = 2; i < 7; i++) assert.equal(lookup(i), returns[Number(typeIDs[symbols[i]])]);
    assert.deepEqual(bytes, before);
    // Bad symbol, bad type and bad original node, respectively.
    for (const i of [7, 8, 9, 10, 11, symbols.length, 1n << 32n]) missing(i);
  } else {
    const flags = [0n, -1n, 1n << 17n, 1n << 18n, 3n << 17n];
    for (let i = 0n; i < 64n; i++) flags.push(1n << i, ~(1n << i));
    const refs = [ids[0], -1n, ...flags.map((_, i) => BigInt(flags.length - i - 1)),
                  BigInt(flags.length), 1n << 32n];
    const nodes = bytes.length - 64 * flags.length;
    const syms = nodes - 112 * refs.length;
    bytes.fill(0x5b, syms);
    table(48, 1133, syms, refs.length);
    refs.forEach((v, i) => bytes.writeBigInt64LE(v, syms + 112 * i + 16));
    for (const i of [0, 1]) assert.equal(lookup(i), 0n);
    table(16, 1053, nodes, flags.length);
    flags.forEach((v, i) => bytes.writeBigInt64LE(BigInt.asIntN(64, v), nodes + 64 * i + 8));
    for (const wide of stride ? [0, 1] : [0]) {
      if (stride) bytes[signature.globals[0].address] = wide;
      for (const pool of stride ? [ids[0], -1n, 0n, ids.at(-1)] : [0n]) {
        bytes.writeBigInt64LE(pool, m + 476);
        const before = Buffer.from(bytes);
        if (stride) {
          for (const i of [ids[0], -1n, 0, 1, refs.length, 1n << 32n, ids.at(-1)]) {
            assert.equal(lookup(i), 0n);
          }
        }
        for (let i = 2; i < refs.length - 2; i++) {
          const mode = Number(flags[Number(refs[i])] >> 17n & 3n);
          const answer = stride ? [0n, wide ? 8n : 4n, 512n, 512n] : [0n, 1n, 0n, 2n];
          assert.equal(lookup(i), pool < 0n ? 0n : answer[mode]);
        }
        assert.deepEqual(bytes, before);
        for (const i of [refs.length - 2, refs.length - 1]) {
          if (pool < 0n) assert.equal(lookup(i), 0n);
          else missing(i);
        }
      }
    }
    if (!stride) for (const i of [refs.length, ids.at(-1)]) missing(i);
  }
  assert.equal(instance.exports.memory.buffer, memory);
  assert.equal(instance.exports.a.value, 0);
} else if (name === "life_covers") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const a = 261, b = bytes.length - 27;
  const values = [-2147483648, -1, 0, 1, 2147483647];
  const check = (x, y, flags, incoming) => {
    for (const [at, fields, bits] of [[a, x, flags], [b, y, incoming]]) {
      for (const [i, off] of [4, 8, 12, 20].entries()) bytes.writeInt32LE(fields[i], at + off);
      bytes[at + 24] = bits & 1;
      bytes[at + 25] = (bits >> 1) & 1;
      bytes[at + 26] = (bits >> 2) & 1;
    }
    const compatible = (flags & ~incoming & 3) === 0 && (incoming & ~flags & 4) === 0;
    const covers = compatible && x[2] >= y[2] && [0, 1, 3].every(i => x[i] < 0 || x[i] === y[i]);
    assert.equal(call(a, b), Number(covers));
    assert.equal(call(a, a), 1);
    assert.equal(call(b, b), 1);
  };
  bytes.fill(0x5b, a, a + 27);
  bytes.fill(0x69, b);
  for (let flags = 0; flags < 8; flags++) for (let incoming = 0; incoming < 8; incoming++) {
    for (let i = 0; i < 4; i++) for (const old of values) for (const fresh of values) {
      const x = [4, 5, 6, 7], y = x.slice();
      x[i] = old;
      y[i] = fresh;
      check(x, y, flags, incoming);
    }
  }
  assert.equal(instance.exports.a.value, 0);
} else if (name === "life_future_hash_match") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const at = bytes.length - 60;
  const hash = 0x8000000000000001n, outer = 0xffffffffffffffffn;
  bytes.writeBigUInt64LE(hash, at);
  bytes.writeBigUInt64LE(outer, at + 8);
  const steps = [-2147483648, -1, 0, 1, 2147483647];
  const sites = [ids[0], -1n, 0n, ids.at(-1)];
  sites.forEach((v, i) => bytes.writeBigInt64LE(v, at + 28 + i * 8));
  for (const seq of [...sites, 1n]) for (const step of steps) {
    bytes.writeBigInt64LE(seq, at + 16);
    bytes.writeInt32LE(step, at + 24);
    const before = Buffer.from(bytes);
    for (const next of steps) for (const h of [hash, 1n]) {
      const args = [h, outer, seq, next, ...sites];
      assert.equal(call(at, ...args), Number(h === hash || (seq > 0n && step >= next)));
      for (const i of [1, 2, 4, 5, 6, 7]) {
        const changed = args.slice();
        changed[i] ^= 1n << 45n;
        assert.equal(call(at, ...changed), Number(h === hash));
      }
    }
    assert.deepEqual(bytes, before);
  }
  assert.equal(instance.exports.a.value, 0);
} else if (["check_context_float", "check_environment_head", "check_nonnegative_get",
            "check_variable_index", "cg_capture_row"].includes(name)) {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const c = 131;
  const offset = {check_context_float: 1008, check_environment_head: 416,
                  check_nonnegative_get: 680, check_variable_index: 116}[name];
  const header = name === "cg_capture_row" ? 2057 : c + offset;
  if (name === "cg_capture_row") bytes.writeUInt32LE(header, c + 146);
  const fallback = name === "check_nonnegative_get" ? -2n : -1n;
  for (const n of [0, 1, ids.length]) {
    const first = bytes.length - 8 * n;
    tableHeader(bytes, header, first, n);
    for (let i = 0; i < n; i++) bytes.writeBigInt64LE(ids[i], first + 8 * i);
    const before = Buffer.from(bytes);
    for (const i of [...ids, BigInt(n - 1), BigInt(n), 1n << 32n]) {
      assert.equal(call(c, i), i >= 0n && i < n ? ids[Number(i)] : fallback);
    }
    assert.deepEqual(bytes, before);
    assert.equal(instance.exports.a.value, 0);
  }
  console.log(name, 3 * (ids.length + 3), "integer array reads and guarded misses");
} else if (name === "cg_function" || name === "cg_elements_function") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const m = 131, header = 2057;
  bytes.writeUInt32LE(header, m + 130);
  const entries = [[-2147483648, -1], [2147483647, -2147483648], [-1, 0],
                   [0, 2147483647], [-123456, 123456], [42, -7]];
  for (const n of [0, 1, entries.length]) {
    const base = bytes.length - 8 * n;
    tableHeader(bytes, header, base, n);
    for (let k = 0; k < n; k++) {
      bytes.writeInt32LE(entries[k][0], base + 8 * k);
      bytes.writeInt32LE(entries[k][1], base + 8 * k + 4);
    }
    const before = Buffer.from(bytes);
    for (const k of [...ids, 1n << 32n]) {
      const [first, elements] = k >= 0n && k < n ? entries[Number(k)] : [-1, -1];
      const result = name === "cg_elements_function" && elements >= 0 ? elements : first;
      assert.equal(call(m, k), BigInt(result));
    }
    assert.deepEqual(bytes, before);
    assert.equal(instance.exports.a.value, 0);
  }
} else if (name === "cg_binding_head") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const m = 131, rows = 2057, lookup = 2101;
  bytes.writeUInt32LE(rows, m + 126);
  bytes.writeUInt32LE(lookup, m + 130);
  bytes.writeBigInt64LE(-101n, m + 190);
  const base = bytes.length - 3 * 103, symbols = base - 16;
  bytes.fill(0x5b, symbols);
  tableHeader(bytes, rows, base, 3);
  tableHeader(bytes, lookup, symbols, 2);
  bytes.writeInt32LE(-1, symbols);
  bytes.writeInt32LE(2, symbols + 8);
  for (let i = 0; i < 3; i++) {
    bytes.writeBigInt64LE(i === 1 ? 1n : -1n, base + i * 103 + 8);
    bytes[base + i * 103 + 65] = Number(i === 1);
    bytes.writeBigInt64LE(BigInt(31 + i), base + i * 103 + 79);
  }
  const before = Buffer.from(bytes);
  for (const [i, expected] of [31n, 33n, 33n, -101n].entries()) {
    assert.equal(call(m, BigInt(i)), expected);
  }
  assert.deepEqual(bytes, before);
  assert.equal(instance.exports.a.value, 0);
  // A missing function link violates the elements-case premise.
  bytes.writeInt32LE(-1, symbols + 8);
  assert.throws(() => call(m, 1n), /unreachable|unexpected import call/);
} else if (name === "cg_capture_head" || name === "cg_capture_count") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const m = 131, rows = 2057, lookup = 2101;
  bytes.writeUInt32LE(rows, m + 142);
  bytes.writeUInt32LE(lookup, m + 146);
  const keys = [2n, -1n, 0n, -(1n << 63n), 1n, 3n, 1n << 32n];
  const first = bytes.length - 24 * 3, start = first - 8 * keys.length;
  keys.forEach((v, i) => bytes.writeBigInt64LE(v, start + 8 * i));
  tableHeader(bytes, lookup, start, keys.length);
  const heads = [0n, 1n << 51n, -1n], counts = [2n, 0n, 32767n];
  bytes.fill(0x5b, first);
  heads.forEach((v, i) => {
    bytes.writeBigInt64LE(v, first + 24 * i);
    bytes.writeBigInt64LE(counts[i], first + 24 * i + 16);
  });
  const result = name === "cg_capture_head" ? heads : counts;
  const fallback = name === "cg_capture_head" ? -1n : 0n;
  for (const n of [0, 1, 3]) {
    tableHeader(bytes, rows, first, n);
    const before = Buffer.from(bytes);
    for (const i of [...ids, 1n << 32n]) {
      const row = i >= 0n && i < keys.length ? keys[Number(i)] : -1n;
      if (row < n) assert.equal(call(m, i), row < 0n ? fallback : result[Number(row)]);
    }
    assert.deepEqual(bytes, before);
    assert.equal(instance.exports.a.value, 0);
  }
  assert.throws(() => call(m, 5n), /unreachable|unexpected import call/);
  console.log(name, "checked missing, negative and out-of-range capture rows");
} else if (name === "check_root_head") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const c = 131;
  const nodes = [2147483647, -8123, -2147483648, 0];
  const symbols = [-2147483648, 207, -17];
  const values = [-(1n << 63n), -(1n << 63n) + 1n, -(1n << 32n) - 1n,
                  -5n, -4n, -3n, -2n, -1n, 0n, 1n, 2n, 3n, 4n, 1n << 32n, (1n << 63n) - 1n];
  let calls = 0;
  for (const n of [0, 1, nodes.length]) {
    for (const s of [0, 2, symbols.length]) {
      const row = bytes.length - 4 * (n + s), sym = row + 4 * n;
      tableHeader(bytes, c + 164, row, n);
      tableHeader(bytes, c + 188, sym, s);
      for (let i = 0; i < n; ++i) bytes.writeInt32LE(nodes[i], row + 4 * i);
      for (let i = 0; i < s; ++i) bytes.writeInt32LE(symbols[i], sym + 4 * i);
      const before = Buffer.from(bytes);
      for (const value of values) {
        const node = value >= 0n, index = node ? value : ~value;
        const expected = index < (node ? n : s) ? BigInt((node ? nodes : symbols)[Number(index)]) : -1n;
        assert.equal(call(c, value), expected);
        ++calls;
      }
      assert.deepEqual(bytes, before);
      assert.equal(instance.exports.a.value, 0);
    }
  }
  console.log(name, "passed", calls, "signed root lookups including the Wasm minimum");
} else if (name === "check_spec_hash_head") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const c = 131;
  const values = [-2147483648, -1, 0, 2147483647, -9001, 3, 5, 7];
  // Include non-power-of-two lengths to distinguish masking from modulo.
  for (const n of [0, 1, 3, 5, values.length]) {
    const base = bytes.length - 4 * n;
    tableHeader(bytes, c + 828, base, n);
    for (let i = 0; i < n; i++) bytes.writeInt32LE(values[i], base + 4 * i);
    const before = Buffer.from(bytes);
    for (const hash of ids) {
      const expected = n ? BigInt(values[Number(hash & BigInt(n - 1))]) : -1n;
      assert.equal(call(c, hash), expected);
    }
    assert.deepEqual(bytes, before);
    assert.equal(instance.exports.a.value, 0);
  }
} else if (name === "check_specialization_head") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const c = 131, header = c + 804;
  for (const n of [0, 1, ids.length]) {
    const first = memory.byteLength - n * 16;
    bytes.writeUInt32LE(first, header);
    bytes.writeUInt32LE(n, header + 4);
    bytes.writeUInt32LE(0, header + 20);
    bytes.fill(0x5b, first);
    for (let i = 0; i < n; i++) bytes.writeBigInt64LE(ids[i], first + i * 16);
    const before = Buffer.from(bytes);
    for (let i = 0; i < n; i++) assert.equal(call(c, BigInt(i)), ids[i]);
    for (const bad of [ids[0], -1n, BigInt(n), 1n << 32n, ids.at(-1)]) assert.equal(call(c, bad), -1n);
    assert.deepEqual(bytes, before);
    assert.equal(instance.exports.a.value, 0);
  }
} else if (name === "life_cyclic") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const p = 131, l = 863, header = 6533;
  const nodes = bytes.length - 64 * 3, frames = nodes - 704 * 4;
  bytes.writeUInt32LE(header, p + 16);
  tableHeader(bytes, header, nodes, 0);
  tableHeader(bytes, l + 256, frames, 0);
  for (const id of [ids[0], -1n, 0n]) assert.equal(call(p, l, id), 0);
  tableHeader(bytes, l + 256, frames, 4);
  bytes.fill(0x5b, frames);
  for (let i = 1; i < 4; i++) {
    bytes.writeBigInt64LE(-1n, frames + 704 * i);
    bytes[frames + 704 * i + 253] = 1;
    assert.equal(call(p, l, BigInt(i)), 1); // no reachable node
    bytes.writeBigInt64LE(BigInt(3 - i), frames + 704 * i);
    bytes[frames + 704 * i + 253] = 0;
  }
  tableHeader(bytes, header, nodes, 3);
  for (let k = 0n; k < 64n; k++) {
    const flags = [1n << k, BigInt.asUintN(64, ~(1n << k)), 0n];
    flags.forEach((v, i) => bytes.writeBigUInt64LE(v, nodes + i * 64 + 8));
    for (let i = 1; i < 4; i++) assert.equal(call(p, l, BigInt(i)), Number((flags[3 - i] & 16n) !== 0n));
  }
  assert.equal(instance.exports.a.value, 0);
  for (const bad of [4n, 1n << 32n, ids.at(-1)]) {
    assert.throws(() => call(p, l, bad), /unreachable|unexpected import call/);
  }
  for (const bad of [-1n, 3n, 1n << 32n]) {
    bytes.writeBigInt64LE(bad, frames + 704);
    assert.throws(() => call(p, l, 1n), /unreachable|unexpected import call/);
  }
} else if (name === "life_leaf_offered" || name === "life_leaf_offered_in") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const current = name === "life_leaf_offered";
  const l = 131, stamps = bytes.length - 24, frames = stamps - 3 * 704;
  bytes.fill(0x5b, frames);
  tableHeader(bytes, l + 256, frames, 3);
  tableHeader(bytes, l + 1168, stamps, 3);
  let exact = 0, overflow = 0;
  const edge = 1n << 31n;
  const activations = [ids[0], -edge-1n, -edge, -edge+1n, -1n, 0n, 1n, edge-1n, edge, edge+1n, ids.at(-1)];
  const epochs = [ids[0], -1n, 0n, 1n, 0xffffffffn, 0x100000000n, ids.at(-1)];
  for (const [j, a] of activations.entries()) for (const [k, e] of epochs.entries()) {
    const base = a << 32n, stamp = BigInt.asIntN(64, base + e);
    const frame = j % 3, leaf = (k + 1) % 3;
    bytes.writeBigInt64LE(a, frames + frame * 704 + 278);
    bytes.writeBigInt64LE(e, l + 1040);
    bytes.writeBigInt64LE(BigInt(frame), l + 2592);
    for (const v of [stamp, stamp ^ 1n, stamp ^ (1n << 32n)]) {
      bytes.writeBigInt64LE(v, stamps + 8 * leaf);
      const before = Buffer.from(bytes);
      const actual = current ? call(l, BigInt(leaf)) : call(l, BigInt(leaf), a, e);
      assert.equal(actual, Number(v === stamp));
      if (base === BigInt.asIntN(64, base) && stamp === base + e) exact++;
      else overflow++;
      assert(bytes.equals(before));
    }
  }
  assert(exact && overflow);
  const fault = /unreachable|unexpected import call/;
  for (const i of [-1n, 3n, 1n << 32n]) {
    assert.throws(() => current ? call(l, i) : call(l, i, 0n, 0n), fault);
    if (current) {
      bytes.writeBigInt64LE(i, l + 2592);
      assert.throws(() => call(l, 0n), fault);
      bytes.writeBigInt64LE(1n, l + 2592);
    }
  }
  console.log(name, exact, "in range and", overflow, "wrapping comparisons");
} else if (name === "life_visible") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const l = 131, frames = bytes.length - 704 * 3, cells = frames - 59 * 3, keys = cells - 21 * 4;
  bytes.fill(0x5b, keys);
  tableHeader(bytes, l + 208, cells, 0);
  tableHeader(bytes, l + 256, frames, 0);
  tableHeader(bytes, l + 1320, keys, 0);
  bytes.writeBigInt64LE(0n, l + 2720);
  for (const id of ids) assert.equal(call(l, id), 1);
  tableHeader(bytes, l + 1320, keys, 4);
  bytes[keys + 21 * 3 + 20] = 1;
  bytes.writeBigInt64LE(1n, l + 2720);
  assert.equal(call(l, 3n), 1); // both downstream tables empty
  tableHeader(bytes, l + 208, cells, 3);
  tableHeader(bytes, l + 256, frames, 3);
  const islands = [ids[0], -1n, (1n << 48n) + 1n];
  islands.forEach((v, i) => {
    bytes[keys + 21 * i + 20] = 0;
    bytes.writeInt32LE(2 - i, cells + 59 * i + 4);
    bytes.writeBigInt64LE(v, frames + 704 * i + 334);
  });
  for (const current of [...ids, ...islands]) {
    bytes.writeBigInt64LE(current, l + 2720);
    for (let i = 0; i < 3; i++) {
      assert.equal(call(l, BigInt(i)), Number(current === 0n || current === islands[2 - i]));
    }
    assert.equal(call(l, 3n), 1);
  }
  assert.equal(instance.exports.a.value, 0);
  for (const bad of [ids[0], -1n, 4n, 1n << 32n, ids.at(-1)]) {
    assert.throws(() => call(l, bad), /unreachable|unexpected import call/);
  }
  bytes[keys + 21 * 3 + 20] = 0;
  assert.throws(() => call(l, 3n), /unreachable|unexpected import call/);
  for (const bad of [-2147483648, -1, 3, 2147483647]) {
    bytes.writeInt32LE(bad, cells + 4);
    assert.throws(() => call(l, 0n), /unreachable|unexpected import call/);
  }
} else if (name === "life_find_exit") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const l = 131, frames = 8001;
  tableHeader(bytes, l + 256, frames, 3);
  const current = i => bytes.writeBigInt64LE(i, l + 2592);
  const entry = (i, start) => bytes.writeBigInt64LE(start, frames + 704 * i + 318);
  entry(0, -1n);
  entry(2, ids[0]);
  for (const n of [0, 1, 2, 17, 257]) {
    const first = bytes.length - n * 53;
    assert(first > frames + 3 * 704);
    tableHeader(bytes, l + 336, first, n);
    bytes.fill(0x5b, first);
    const order = Array.from({length: n}, (_, i) => (i * 73 + 1) % n);
    entry(1, n ? BigInt(order[0]) : -1n);
    const expected = new Map();
    for (const [k, i] of order.entries()) {
      const node = k + 1 === n ? -2147483648 : k % 9 - 3;
      bytes.writeInt32LE(node, first + i * 53);
      bytes.writeInt32LE(order[k + 1] ?? -2147483648, first + i * 53 + 4);
      if (!expected.has(BigInt(node))) expected.set(BigInt(node), BigInt(i));
    }
    for (let frame = 0; frame < 3; frame++) {
      current(BigInt(frame));
      const before = Buffer.from(bytes);
      for (const x of [-2147483648n, -3n, -2n, -1n, ...ids]) {
        const absent = frame === 2 ? ids[0] : frame === 0 || !n ? -1n : -2147483648n;
        assert.equal(call(l, x), frame === 1 ? expected.get(x) ?? absent : absent);
      }
      assert.equal(instance.exports.memory.buffer, memory);
      assert.equal(instance.exports.a.value, 0);
      assert(bytes.equals(before));
    }
  }
  current(1n);
  entry(1, 0n);
  tableHeader(bytes, l + 336, bytes.length - 53, 1);
  bytes.writeInt32LE(-17, bytes.length - 53);
  bytes.writeInt32LE(1, bytes.length - 49);
  assert.equal(call(l, -17n), 0n); // The invalid link is unused.
  assert.throws(() => call(l, 4n), /unreachable|unexpected import call/);
  current(3n);
  assert.throws(() => call(l, -17n), /unreachable|unexpected import call/);
} else if (name === "life_cycle_head") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const l = 131;
  for (const n of [0, 1, 2, 13, 67]) {
    const first = bytes.length - 704 * n;
    assert(first > l + 5304);
    for (const end of ["self", "negative", "zero"]) {
      tableHeader(bytes, l + 256, first, n);
      bytes.fill(0x5b, first);
      const order = Array.from({length: Math.max(n - 1, 0)}, (_, i) => 1 + (i * 17) % (n - 1));
      const last = order.at(-1);
      const target = end === "zero" ? 0n : BigInt(last ?? 0);
      order.forEach((v, k) => {
        const link = k + 1 < order.length ? BigInt(order[k + 1]) : end === "negative" ? ids[0] : target;
        bytes.writeBigInt64LE(link, first + 704 * v + 270);
      });
      const before = Buffer.from(bytes);
      for (const v of [ids[0], -1n, 0n]) assert.equal(call(l, v), v);
      for (const v of order) assert.equal(call(l, BigInt(v)), target);
      assert.equal(instance.exports.memory.buffer, memory);
      assert.equal(instance.exports.a.value, 0);
      assert(bytes.equals(before));
    }
  }
  tableHeader(bytes, l + 256, bytes.length, 0);
  assert.throws(() => call(l, 1n), /unreachable|unexpected import call/);
} else if (name === "lin_scope_is_inside" || name === "coro_scope_is_inside") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const c = 131;
  for (const n of [0, 1, 7, 37, 257]) {
    const first = bytes.length - 120 * n;
    assert(first >= c + 2568);
    for (const branch of [false, true]) {
      const parents = Array.from({length: n}, (_, i) =>
        i === 0 || (branch && i % 23 === 0) ? (branch ? ids[0] : -1n) : BigInt(branch ? (i - 1) >> 1 : i - 1));
      tableHeader(bytes, c + 68, first, n);
      bytes.fill(0x5b, first);
      parents.forEach((v, i) => bytes.writeBigInt64LE(v, first + i * 120));
      const before = Buffer.from(bytes);
      const starts = [ids[0], -1n, ...parents.map((_, i) => BigInt(i))];
      for (const inner of starts) {
        const ancestors = new Set();
        for (let i = inner; i >= 0n; i = parents[Number(i)]) ancestors.add(i);
        for (const outer of [...starts, BigInt(n), ids.at(-1)]) {
          assert.equal(call(c, inner, outer), Number(ancestors.has(outer)));
        }
      }
      assert.equal(instance.exports.memory.buffer, memory);
      assert.equal(instance.exports.a.value, 0);
      assert(bytes.equals(before));
    }
  }
} else if (name === "life_alt_depth") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const l = 131, alt = 5521, n = 257;
  const first = bytes.length - 63 * n;
  bytes.writeUInt32LE(first, l + 64);
  bytes.writeUInt32LE(n, l + 68);
  bytes.writeUInt32LE(0, l + 84);
  bytes.fill(0x5b, first);
  const bounds = [-2147483648, -32769, -1, 0, 1, 32768, 2147483647];
  // Every i16 bit pattern appears once at an independently selected
  // row. The 63-byte stride alternates aligned and unaligned reads.
  for (let depth = -32768; depth <= 32767; depth++) {
    const row = (depth + 32768) % n;
    bytes.writeInt16LE(depth, first + 63 * row + 60);
    bytes.writeInt32LE(row, alt);
    bytes.writeBigInt64LE(0n, l + 2720);
    for (const bound of bounds) {
      bytes.writeInt32LE(bound, alt + 12);
      assert.equal(call(l, alt), BigInt(Math.max(depth, bound)));
    }
    bytes.writeBigInt64LE(depth % 2 ? ids[0] : 1n, l + 2720);
    assert.equal(call(l, alt), BigInt(depth));
    assert.equal(bytes.readInt16LE(first + 63 * row + 60), depth);
  }
  assert.equal(instance.exports.memory.buffer, memory);
  assert.equal(instance.exports.a.value, 0);
  for (const row of [-2147483648, -1, n, 2147483647]) {
    bytes.writeInt32LE(row, alt);
    assert.throws(() => call(l, alt), /unreachable|unexpected import call/);
  }
} else if (name === "life_alt_type") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const p = 131, l = 863, alt = 6251, header = 6533;
  const nodeIDs = [-2147483648, -9, 0, 3, 2147483647];
  const rootIDs = [2147483647, 0, -4, -2147483648];
  bytes.writeUInt32LE(header, p + 16);
  for (const [nn, nr] of [[nodeIDs.length, 0], [0, rootIDs.length], [nodeIDs.length, rootIDs.length]]) {
    const nodes = memory.byteLength - nn * 64;
    const roots = nodes - nr * 63;
    bytes.writeUInt32LE(nodes, header);
    bytes.writeUInt32LE(nn, header + 4);
    bytes.writeUInt32LE(0, header + 20);
    bytes.writeUInt32LE(roots, l + 64);
    bytes.writeUInt32LE(nr, l + 68);
    bytes.writeUInt32LE(0, l + 84);
    bytes.fill(0x5b, roots);
    for (let i = 0; i < nn; i++) bytes.writeInt32LE(nodeIDs[i], nodes + i * 64 + 48);
    for (let i = 0; i < nr; i++) bytes.writeInt32LE(rootIDs[i], roots + i * 63 + 12);
    const before = Buffer.from(bytes);
    for (let i = 0; i < nn; i++) for (const r of [-2147483648, -1, 0, nr, 2147483647]) {
      bytes.writeInt32LE(i, alt + 20);
      bytes.writeInt32LE(r, alt);
      assert.equal(call(p, l, alt), BigInt(nodeIDs[i]));
    }
    for (let i = 0; i < nr; i++) for (const c of [-2147483648, -2, -1]) {
      bytes.writeInt32LE(c, alt + 20);
      bytes.writeInt32LE(i, alt);
      assert.equal(call(p, l, alt), BigInt(rootIDs[i]));
    }
    before.writeInt32LE(bytes.readInt32LE(alt), alt);
    before.writeInt32LE(bytes.readInt32LE(alt + 20), alt + 20);
    assert.deepEqual(bytes, before);
    assert.equal(instance.exports.memory.buffer, memory);
    assert.equal(instance.exports.a.value, 0);
  }
  for (const [component, root] of [[nodeIDs.length, 0], [2147483647, 0], [-1, -1], [-1, rootIDs.length]]) {
    bytes.writeInt32LE(component, alt + 20);
    bytes.writeInt32LE(root, alt);
    assert.throws(() => call(p, l, alt), /unreachable|unexpected import call/);
  }
} else if (["opt_is_index_var", "opt_sym_immutable"].includes(name)) {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const record = 131;
  const values = Array.from({length: 512}, (_, i) => i < 256 ? i : 0xffffff00 + i - 256);
  for (const n of [0, 1, values.length]) {
    const first = memory.byteLength - n * 16;
    bytes.writeUInt32LE(first, record);
    bytes.writeUInt32LE(n, record + 4);
    bytes.fill(0x5b, first);
    for (let i = 0; i < n; i++) bytes.writeUInt32LE(values[i], first + i * 16);
    const before = Buffer.from(bytes);
    for (let i = 0; i < n; i++) {
      const flags = values[i];
      const index = (flags & 8) !== 0;
      const immutable = (flags & 2) === 0 && (flags & 4) === 0;
      assert.equal(call(record, BigInt(i)), Number(name === "opt_is_index_var" ? index : immutable));
    }
    for (const i of [ids[0], -1n, BigInt(n), 1n << 32n, ids.at(-1)]) assert.equal(call(record, i), 0);
    assert.deepEqual(bytes, before);
    assert.equal(instance.exports.memory.buffer, memory);
    assert.equal(instance.exports.a.value, 0);
  }
} else if (["type_is_linear", "cg_nonlocal_target"].includes(name)) {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const linear = name === "type_is_linear";
  const record = 131, header = 1235;
  const [offset, stride, field, mask] = linear ? [20, 180, 40, 8n] : [16, 64, 8, 1n << 61n];
  const flags = [0n, -1n, mask - 1n, mask, mask + 1n, ~mask];
  for (let bit = 0n; bit < 64n; bit++) {
    flags.push(1n << bit, ~(1n << bit));
  }
  bytes.writeUInt32LE(header, record + offset);
  bytes.writeUInt32LE(0, header + 20);
  for (const n of [0, 1, flags.length]) {
    const first = memory.byteLength - n * stride;
    bytes.writeUInt32LE(first, header);
    bytes.writeUInt32LE(n, header + 4);
    bytes.fill(0x5b, first);
    for (let i = 0; i < n; i++) {
      bytes.writeBigInt64LE(BigInt.asIntN(64, flags[i]), first + i * stride + field);
    }
    const before = Buffer.from(bytes);
    for (let i = 0; i < n; i++) {
      assert.equal(call(record, BigInt(i)), Number((flags[i] & mask) !== 0n));
    }
    for (const i of [ids[0], -1n]) assert.equal(call(record, i), 0);
    if (linear) for (const i of [BigInt(n), 1n << 32n, ids.at(-1)]) assert.equal(call(record, i), 0);
    assert.deepEqual(bytes, before);
    assert.equal(instance.exports.memory.buffer, memory);
    assert.equal(instance.exports.a.value, 0);
  }
  if (!linear) assert.throws(() => call(record, BigInt(flags.length)), /unreachable|unexpected import call/);
} else if (name === "parse_at_fatal_eof") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const record = 131, n = 256 * 3, first = memory.byteLength - n * 32;
  bytes.writeUInt32LE(first, record + 24);
  bytes.writeUInt32LE(0, record + 28);
  const cursor = (at, end) => {
    bytes.writeBigInt64LE(at, record + 8);
    bytes.writeBigInt64LE(end, record + 16);
    const result = call(record);
    assert.equal(bytes.readBigInt64LE(record + 8), at);
    assert.equal(bytes.readBigInt64LE(record + 16), end);
    return result;
  };
  // No token storage is needed for an inactive cursor, even when
  // signed and unsigned comparisons would give different answers.
  for (const [at, end] of [[0n, 0n], [0n, -1n], [-1n, ids[0]], [ids.at(-1), 0n]]) {
    assert.equal(cursor(at, end), 0);
  }
  bytes.writeUInt32LE(n, record + 28);
  bytes.fill(0x65, first);
  for (let i = 0; i < n; i++) {
    bytes[first + i * 32 + 30] = [0, 1, 255][Math.floor(i / 256)];
    bytes[first + i * 32 + 31] = i % 256;
  }
  const before = Buffer.from(bytes);
  for (let i = 0; i < n; i++) {
    const at = BigInt(i);
    assert.equal(cursor(at, at), 0);
    assert.equal(cursor(at, BigInt(n)), Number(i < 256 && i % 2 === 1));
  }
  before.copy(bytes, record + 8, record + 8, record + 24);
  assert.deepEqual(bytes, before);
  assert.equal(instance.exports.memory.buffer, memory);
  assert.equal(instance.exports.a.value, 0);
  assert.throws(() => cursor(BigInt(n), BigInt(n + 1)), /unreachable|unexpected import call/);
} else if (name === "cg_same_destination") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const values = [0n, 1n, -1n, (1n << 48n) + 1n, ids[0], ids.at(-1)];
  const rows = values.flatMap(ty => values.map(addr => [ty, addr]));
  rows.push(rows[1]); // matching values in different slots
  const record = 131, header = 1235;
  assert.equal(instance.exports.a.value, 0);
  for (const n of [0, 1, rows.length]) {
    const first = memory.byteLength - n * 67;
    bytes.writeUInt32LE(header, record + 53);
    bytes.writeUInt32LE(first, header);
    bytes.writeUInt32LE(n, header + 4);
    bytes.writeUInt32LE(0, header + 20);
    bytes.fill(0x5b, first);
    for (let i = 0; i < n; i++) {
      bytes.writeBigInt64LE(rows[i][0], first + i * 67);
      bytes.writeBigInt64LE(rows[i][1], first + i * 67 + 8);
    }
    const before = Buffer.from(bytes);
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
      const match = rows[i].every((v, k) => rows[j][k] === v);
      assert.equal(call(record, BigInt(i), BigInt(j)), Number(match));
    }
    for (const bad of [ids[0], -1n]) for (const other of ids) {
      assert.equal(call(record, bad, other), 0);
      assert.equal(call(record, other, bad), 0);
    }
    assert.equal(instance.exports.a.value, 0);
    assert.equal(instance.exports.memory.buffer, memory);
    assert.deepEqual(bytes, before);
  }
  assert.throws(() => call(record, 0n, BigInt(rows.length)), /unreachable|unexpected import call/);
} else if (name === "cg_unforwarded_type") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const record = 131, header = 1235;
  // Row zero names itself. The first four scalar rows follow it.
  // Include non-scalars, invalid element IDs and nested fixed arrays.
  const rows = [
    {kind: 5n, array: 0n, element: 0n},
    {kind: 1n}, {kind: 2n}, {kind: 3n, storage: 0n, index: -1n}, {kind: 4n},
    {kind: 3n, storage: 0n, index: 0n}, {kind: 3n, storage: 1n, index: -1n}, {kind: 7n},
    {kind: 5n, array: 0n, element: 9n}, {kind: 5n, array: 0n, element: 2n},
  ];
  for (const array of [0n, 1n, 3n, 4n, -1n]) {
    for (const element of ids) rows.push({kind: 5n, array, element});
  }
  for (const n of [0, 1, 9, 10, rows.length]) {
    const first = memory.byteLength - n * 180;
    bytes.writeUInt32LE(header, record + 20);
    bytes.writeUInt32LE(first, header);
    bytes.writeUInt32LE(n, header + 4);
    bytes.writeUInt32LE(0, header + 20);
    bytes.fill(0x5b, first);
    for (let i = 0; i < n; i++) {
      const row = first + i * 180;
      const {kind, element = -1n, array = 0n, storage = 0n, index = -1n} = rows[i];
      for (const [at, x] of [[0, kind], [8, element], [72, array], [80, storage], [112, index]]) {
        bytes.writeBigInt64LE(x, row + at);
      }
    }
    const before = Buffer.from(bytes);
    const scalar = id => id >= 1n && id <= 4n && id < BigInt(n);
    for (let i = 0; i < n; i++) {
      const {kind, element, array} = rows[i];
      const accept = scalar(BigInt(i)) || (kind === 5n && array === 0n && scalar(element));
      assert.equal(call(record, BigInt(i)), Number(accept));
    }
    for (const id of [-1n, ids[0], BigInt(n), 1n << 32n, ids.at(-1)]) assert.equal(call(record, id), 0);
    assert.equal(instance.exports.a.value, 0);
    assert.equal(instance.exports.memory.buffer, memory);
    assert.deepEqual(bytes, before);
  }
} else if (["cg_owner", "cc_owner", "cg_static_prefix"].includes(name)) {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const record = 131, header = 1235;
  const rows = [];
  for (const kind of [5n, 6n, 7n, 0n, (1n << 48n) + 5n]) {
    for (const array of [3n, 0n, 1n, 2n, 4n, 5n, -1n, (1n << 48n) + 3n]) {
      for (const count of [ids[0], -1n, 0n, 1n, 255n, 256n, 65535n, 65536n,
                           0xffffffffn, 0x100000000n, ids.at(-1), -17n, 32n, 64n]) {
        rows.push({kind, array, count});
      }
    }
  }
  assert.equal(instance.exports.a.value, 0);
  for (const n of [0, 13, 14, rows.length]) {
    const first = memory.byteLength - n * 180;
    bytes.writeUInt32LE(header, record + 20);
    bytes.writeUInt32LE(first, header);
    bytes.writeUInt32LE(n, header + 4);
    bytes.writeUInt32LE(0, header + 20);
    bytes.fill(0x5b, first);
    for (let i = 0; i < n; i++) {
      const row = first + i * 180;
      bytes.writeBigInt64LE(rows[i].kind, row);
      bytes.writeBigInt64LE(rows[i].count, row + 16);
      bytes.writeBigInt64LE(rows[i].array, row + 72);
    }
    const before = Buffer.from(bytes);
    for (let i = 0; i < n; i++) {
      const {kind, array, count} = rows[i];
      const growing = array === 3n || array === 4n;
      const variable = array === 1n || (array === 2n && count < 0n);
      const owner = name === "cc_owner" ? growing : i >= 13 && (growing || variable);
      if (name === "cg_static_prefix") {
        const width = count < 256n ? 1n : count < 65536n ? 2n : count <= 0xffffffffn ? 4n : 8n;
        assert.equal(call(record, BigInt(i)), array !== 2n || (kind === 5n && owner) ? 0n : width);
      } else {
        assert.equal(call(record, BigInt(i)), Number(kind === 5n && owner));
      }
    }
    if (name !== "cg_static_prefix") {
      for (const id of [-1n, ids[0], BigInt(n), 1n << 32n, ids.at(-1)]) assert.equal(call(record,id), 0);
    }
    assert.equal(instance.exports.a.value, 0);
    assert.equal(instance.exports.memory.buffer, memory);
    assert.deepEqual(bytes, before);
  }
  if (name === "cg_static_prefix") {
    assert.throws(() => call(record, BigInt(rows.length)), /unreachable|unexpected import call/);
  }
} else if (name === "cc_array_kind") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const record = 131, header = 1235;
  const kinds = [0n, 5n, 6n, 7n, 13n, (1n << 48n) + 6n, -1n];
  const rows = kinds.flatMap(kind => ids.map(field => [kind, field]));
  const first = memory.byteLength - rows.length * 180;
  bytes.writeUInt32LE(header, record + 20);
  bytes.writeUInt32LE(first, header);
  bytes.writeUInt32LE(rows.length, header + 4);
  bytes.writeUInt32LE(0, header + 20);
  bytes.fill(0x5b, first);
  for (const [i, [kind, field]] of rows.entries()) {
    bytes.writeBigInt64LE(kind, first + i * 180);
    bytes.writeBigInt64LE(field, first + i * 180 + 72);
  }
  const before = Buffer.from(bytes);
  for (const [i, [kind, field]] of rows.entries()) {
    assert.equal(call(record, BigInt(i)), kind === 6n ? 5n : field);
  }
  assert.equal(instance.exports.a.value, 0);
  assert.equal(instance.exports.memory.buffer, memory);
  assert.deepEqual(bytes, before);
  // A missing type falls through to the unguarded array_kind read.
  assert.throws(() => call(record, -1n), /unreachable|unexpected import call/);
} else if (["check_addressable", "opt_literal", "cc_diverges", "cg_diverges"].includes(name)) {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const record = 131, header = 1235;
  const rows = [];
  const kinds = [-2147483648, -1, ...Array.from({length: 50}, (_, i) => i), 2147483647];
  for (const kind of kinds) for (const integer of [23n, -1n, (1n << 32n) + 23n]) {
    for (const flags of [0n, 1n << 35n, 1n << 36n, ~(1n << 36n), -1n]) {
      rows.push({kind, integer, flags});
    }
  }
  bytes.writeUInt32LE(header, record + 16);
  for (const n of [0, 1, rows.length]) {
    const first = bytes.length - n * 64;
    tableHeader(bytes, header, first, n);
    for (let i = 0; i < n; i++) {
      const row = first + i * 64;
      bytes.writeBigInt64LE(rows[i].integer, row);
      bytes.writeBigInt64LE(rows[i].flags, row + 8);
      bytes.writeInt32LE(rows[i].kind, row + 16);
    }
    const before = Buffer.from(bytes);
    for (const i of [ids[0], -1n]) assert.equal(call(record, i), 0);
    for (let i = 0; i < n; i++) {
      const {kind, integer, flags} = rows[i];
      const yes = name === "check_addressable"
        ? [17, 21, 22].includes(kind) || (kind === 18 && integer === 23n)
        : name === "opt_literal" ? [12, 13, 15, 16].includes(kind)
        : name === "cg_diverges"
          ? (flags & (1n << 36n)) !== 0n && ![3, 43, 12, 13, 14, 15, 16, 17].includes(kind)
          : [33, 34, 35].includes(kind) || (flags & (1n << 36n)) !== 0n;
      assert.equal(call(record, BigInt(i)), Number(yes));
    }
    assert.equal(instance.exports.memory.buffer, memory);
    assert.equal(instance.exports.a.value, 0);
    assert(bytes.equals(before));
    for (const bad of [BigInt(n), 1n << 32n, ids.at(-1)]) {
      assert.throws(() => call(record, bad), /unreachable|unexpected import call/);
    }
  }
} else if (requiredRows.includes(name) || guardedRows.includes(name)) {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const result = name === "cc_value_form" ? BigInt : Number;
  const fields = [-1n, 0n, 1n, ids[0], ids.at(-1)];
  const widths = [8n, 32n, 64n, (1n << 48n) + 32n, -1n];
  const rows = [];
  // Put an array at both sides of the Wasm generator's primitive cutoff.
  const kinds = [5n, 0n, 1n, 2n, 3n, 4n, 6n, 7n, 8n, 9n, 10n, 11n, 12n, 13n, -1n, (1n << 48n) + 7n];
  for (const kind of kinds) {
    for (const storage of fields) for (const length of fields) for (const pool of fields) {
      const flags = [0n, 1n, 1n << 31n, 0x7fffffffn, -1n][fields.indexOf(pool)];
      rows.push({kind, storage, length, pool, index: ~length, flags, width: widths[fields.indexOf(pool)]});
    }
  }
  const matches = ({kind, storage, length, pool, index, flags, width}, id) => {
    switch (name) {
      case "cg_local_slot_type":
        return [2n, 4n, 6n, 10n].includes(kind) || (kind === 3n && storage === 0n)
          || (kind === 7n && length < 0n);
      case "opt_is_rec_pure_type":
        return [1n, 2n, 4n, 6n, 7n].includes(kind) || (kind === 3n && storage === 0n);
      case "cg_unsigned": return kind === 2n || kind === 7n || (flags & 1n) !== 0n;
      case "opt_type_unsigned": return kind === 3n && (flags & 1n) !== 0n;
      case "cg_enum_image": return kind === 9n && (flags & 0x80000000n) !== 0n;
      case "cg_relative_type":
      case "cc_relative_cell": return kind === 7n && length >= 0n;
      case "cg_aggregate": return id >= 13 && [5n, 8n, 9n].includes(kind);
      case "cc_aggregate": return [5n, 8n, 9n, 13n].includes(kind);
      case "cg_scalar_type":
        return [1n, 2n, 4n].includes(kind) || (kind === 3n && storage === 0n && index < 0n);
      case "cg_scalar_slot_type":
        return kind === 2n || kind === 4n ||
          (kind === 3n && storage === 0n && index < 0n && (width === 32n || width === 64n));
      case "cg_encoded_scalar": return storage === 1n || (kind === 7n && length === 0n);
      case "cc_value_form":
        return (kind === 7n && length >= 0n) || (kind === 3n && storage !== 0n);
      case "life_is_ref": return kind === 6n || kind === 7n;
      case "life_type_plain_ref_or_slice":
      case "life_plain_ref": return kind === 6n || (kind === 7n && length < 0n);
      case "validation_varint": return kind === 3n && storage === 1n;
      case "cc_packed_pool_ref": return kind === 7n && length === 0n && pool >= 0n;
    }
  };
  const record = 131, header = 1235;
  assert.equal(instance.exports.a.value, 0);
  for (const n of [0, 1, 13, 14, rows.length]) {
    const first = memory.byteLength - n * 180;
    bytes.writeUInt32LE(header, record + 20);
    bytes.writeUInt32LE(first, header);
    bytes.writeUInt32LE(n, header + 4);
    bytes.writeUInt32LE(0, header + 20);
    bytes.fill(0x6d, first);
    for (let i = 0; i < n; i++) {
      const row = first + i * 180;
      bytes.writeBigInt64LE(rows[i].kind, row);
      bytes.writeBigInt64LE(rows[i].width, row + 16);
      bytes.writeBigInt64LE(rows[i].flags, row + 40);
      bytes.writeBigInt64LE(rows[i].storage, row + 80);
      bytes.writeBigInt64LE(rows[i].length, row + 88);
      bytes.writeBigInt64LE(rows[i].pool, row + 104);
      bytes.writeBigInt64LE(rows[i].index, row + 112);
    }
    const before = Buffer.from(bytes);
    for (const id of [-1n, ids[0]]) assert.equal(call(record, id), result(false));
    for (let i = 0; i < n; i++) assert.equal(call(record, BigInt(i)), result(matches(rows[i], i)));
    if (guardedRows.includes(name)) {
      for (const id of [BigInt(n), 1n << 32n, ids.at(-1)]) assert.equal(call(record, id), result(false));
    }
    assert.equal(instance.exports.a.value, 0);
    assert.equal(instance.exports.memory.buffer, memory);
    assert.deepEqual(bytes, before);
  }
  // The actual body must fail at the first positive index excluded
  // by the contract. Its error path can abort via the host.
  if (requiredRows.includes(name)) {
    assert.throws(() => call(record, BigInt(rows.length)), /unreachable|unexpected import call/);
  }
} else if (name === "opt_pool_path") {
  const values = [-(1n << 63n), -9n, -1n, 0n, 1n, 2n, (1n << 53n) + 1n, (1n << 63n) - 1n];
  const symbols = values.flatMap(owner => values.map(component => ({owner, component})));
  const {p, c, bytes} = programTables([], [], symbols);
  const base = bytes.readUInt32LE(1133);
  for (const [i, {owner, component}] of symbols.entries()) {
    bytes.writeBigInt64LE(owner, base + i * 112 + 96);
    bytes.writeBigInt64LE(component, base + i * 112 + 104);
  }
  bytes.fill(0x5d, c - 1, c + 273);
  const checked = dst => checkRecordOutput({signature, wasm}, instance.exports.memory, [p, dst], dst,
    {addresses: [{symbols: base}]});
  assert.throws(() => checked(p + 8), /overlaps/);
  assert.throws(() => checked(1133), /overlaps/);
  assert.throws(() => checked(base + 93), /overlaps/);
  const expected = Buffer.from(bytes);
  for (const [i, {owner, component}] of symbols.entries()) {
    for (const flag of [0, 1]) {
      bytes.writeBigInt64LE(values[(i + 1) % values.length], c + 229);
      bytes.writeBigInt64LE(values[(i + 2) % values.length], c + 237);
      bytes[c + 245] = flag;
      expected.writeBigInt64LE(owner < 0n ? BigInt(i) : owner, c + 229);
      expected.writeBigInt64LE(owner < 0n ? -1n : component, c + 237);
      expected[c + 245] = 0;
      checked(c);
      assert.equal(call(p, c, BigInt(i)), undefined);
      assert(bytes.equals(expected), "wrong path or unexpected memory change");
    }
  }
  for (const id of [-1n, BigInt(symbols.length), 1n << 32n, -(1n << 63n)]) {
    checked(c);
    assert.throws(() => call(p, c, id), /unreachable|unexpected import call/);
    assert(bytes.equals(expected), "out-of-range symbol changed memory");
  }
  console.log(name, "passed 128 path updates, four traps and three overlap rejections");
} else if (name === "remember") {
  const {memory} = instance.exports;
  const bytes = Buffer.from(memory.buffer);
  const src = 161, dst = 193, data = 277;
  const values = [-(1n << 63n), -1n, 0n, 1n, (1n << 63n) - 1n];
  bytes.writeUInt32LE(data, src);
  for (const [k, x] of values.entries()) bytes.writeBigInt64LE(x, data + 8 * k);
  for (const n of [0, values.length]) {
    bytes.writeUInt32LE(n, src + 4);
    checkRecordOutput({signature, wasm}, memory, [src, dst], dst);
    for (const skip of [0, 1]) for (const prior of values) {
      for (const i of [0n, 1n, 2n, 3n, 4n, -1n, BigInt(n), 1n << 32n]) {
        if (!skip && (i < 0n || i >= n)) continue;
        bytes.fill(0x5a, dst - 1, dst + 18);
        bytes.writeBigInt64LE(99n, dst);
        bytes.writeBigInt64LE(prior, dst + 9);
        const expected = Buffer.from(bytes);
        expected.writeBigInt64LE(skip ? prior : values[Number(i)], dst);
        expected.writeBigInt64LE(skip ? 99n : prior, dst + 9);
        call(src, dst, i, skip);
        assert.deepEqual(bytes, expected);
      }
    }
    for (const i of [-1n, BigInt(n), 1n << 32n]) {
      assert.throws(() => call(src, dst, i, 0), /unreachable|unexpected import call/);
    }
  }
  console.log(name, "passed 105 record edits and six invalid reads");
} else if (["transfer", "reverse", "forward", "copy_current"].includes(name)) {
  const {memory} = instance.exports;
  const bytes = Buffer.from(memory.buffer);
  const x = 119, y = bytes.length - 17;
  const args = name === "reverse" ? [y, x] : [x, y];
  const check = (args, dst) => checkRecordOutput({signature, wasm}, memory, args, dst);
  assert.throws(() => check(args, x), /destination/);
  assert.throws(() => check([101, 105], args[0] === y ? 101 : 105), /overlaps/);
  assert.throws(() => check(args.map(p => p === y ? y + 1 : p), y + 1), /outside memory/);
  const values = [-(1n << 63n), -1n, 0n, 1n, (1n << 63n) - 1n];
  const expected = Buffer.from(bytes);
  for (const value of values) for (const prior of values) {
    bytes.fill(0x5a, x - 1, x + 19);
    bytes.fill(0xba, y - 1);
    bytes.writeBigInt64LE(value, x + (name === "copy_current" ? 9 : 1));
    bytes.writeBigInt64LE(prior, y + 9);
    bytes.copy(expected, x - 1, x - 1, x + 19);
    bytes.copy(expected, y - 1, y - 1);
    if (name !== "copy_current") expected.writeBigInt64LE(name === "forward" ? value : prior, y);
    expected.writeBigInt64LE(value, y + 9);
    check(args, y);
    assert.equal(call(...args), undefined);
    assert(bytes.equals(expected), "wrong record output or unexpected write");
  }
  console.log(name, "passed 25 calls and rejected three invalid pointer configurations");
} else if (["fallback", "absent", "override"].includes(name)) {
  const values = [-(1n << 63n), -1n, 0n, 1n, (1n << 63n) - 1n];
  for (const x of values) {
    if (name === "absent") assert.equal(call(x), -1n);
    else for (const y of values) {
      if (name === "fallback") {
        assert.equal(call(x, y, 0), x);
        assert.equal(call(x, y, 1), y);
      } else assert.equal(call(x, y), y);
    }
  }
} else if (["width", "key_width"].includes(name)) {
  const view = n => (BigInt(n) << 32n) | 1024n;
  for (let n = 0; n <= 8; ++n) {
    if (name === "key_width") assert.equal(call(view(n)), +(n === 3));
    else for (let m = 0; m <= 8; ++m) assert.equal(call(view(n), view(m)), +(n === m));
  }
} else if (name === "ordinary") {
  for (const enabled of [0, 1]) assert.equal(call(enabled), enabled);
} else if (["small", "bounded", "after"].includes(name)) {
  for (const i of [-2147483648, -1, 0, 1, 2, 3, 4, 299, 300, 301, 2147483647]) {
    if (name === "bounded") assert.equal(call(i), +(i > 2 && i < 300));
    else if (name === "after") assert.equal(call(i), +(i >= 300));
    else for (const enabled of [0, 1]) for (const bypass of [0, 1]) {
      assert.equal(call(enabled, i, bypass), +(enabled && (bypass || i === 3)));
    }
  }
} else if (name === "visit_nodes" || name === "visit_from") {
  const {memory} = instance.exports;
  const bytes = Buffer.from(memory.buffer);
  const p = 131, n = 301, t = 341;
  const types = bytes.length - 4 * 16;
  const nodes = types - 16 * 16;
  bytes.writeUInt32LE(n, p);
  bytes.writeUInt32LE(t, p + 4);
  let hits = 0, misses = 0, faults = 0;
  for (const left of [0, 1, 3, 11]) for (const right of [0, 1, 4]) {
    tableHeader(bytes, n, nodes, left);
    tableHeader(bytes, t, types, right);
    checkReceiver({signature, wasm}, memory, p, {addresses: {nodes, types}});
    for (const id of [-1, 0, 1, 2, left, 2 ** 32]) {
      for (let found = -1; found < left; found++) {
        for (let j = 0; j < left; ++j) {
          bytes.writeBigInt64LE(j === found ? 1n : (1n << 48n) + BigInt(j), nodes + 16 * j);
          const next = j === left - 1 ? -(1n << 63n) : BigInt(j + 1);
          bytes.writeBigInt64LE(next, nodes + 16 * j + 8);
        }
        bytes.fill(0x9b, types);
        const expected = Buffer.from(bytes);
        const invoke = () => call(p, BigInt(id));
        const hit = id >= 0 && found >= id;
        if (id >= left || (hit && id >= right)) {
          assert.throws(invoke, /unreachable|unexpected import call/);
          ++faults;
        } else if (hit) {
          const at = nodes + 16 * id;
          expected.writeBigInt64LE(bytes.readBigInt64LE(at), types + 16 * id + 8);
          assert.equal(invoke(), expected.readBigInt64LE(at + 8));
          ++hits;
        } else {
          assert.equal(invoke(), 0n);
          ++misses;
        }
        assert(bytes.equals(expected), `${name} corrupted a row or header`);
      }
    }
  }
  console.log(name, "passed", hits, "hits,", misses, "misses and", faults, "faults");
} else if (["copy_width", "read_node", "read_if", "read_else"].includes(name)) {
  const {memory} = instance.exports;
  const bytes = Buffer.from(memory.buffer);
  const p = 131, n = 301, t = 341;
  const types = bytes.length - 4 * 16;
  const nodes = types - 4 * 16;
  const addresses = {nodes, types};
  bytes.writeUInt32LE(n, p);
  bytes.writeUInt32LE(t, p + 4);
  tableHeader(bytes, n, nodes, 4);
  tableHeader(bytes, t, types, 4);
  const validate = options => checkReceiver({signature, wasm}, memory, p, options);
  for (const [at, wrong, why] of [
    [p + 4, n, /header overlaps/], [p + 4, p, /overlaps receiver/],
    [t, nodes, /payload overlaps/], [n, types - 1, /payload overlaps/],
    [t, n, /overlaps nodes header/], [t + 4, 0x10000000, /outside memory/],
    [n + 20, 1, /nonempty pool/],
  ]) {
    const saved = bytes.readUInt32LE(at);
    bytes.writeUInt32LE(wrong, at);
    assert.throws(() => validate(), why);
    bytes.writeUInt32LE(saved, at);
  }
  bytes.writeUInt32LE(types, n);
  bytes.writeUInt32LE(nodes, t);
  assert.throws(() => validate({addresses}), /wrong payload/);
  let total = 0, faults = 0;
  for (const left of [0, 1, 4]) for (const right of [0, 2, 4]) {
    tableHeader(bytes, n, nodes, left);
    tableHeader(bytes, t, types, right);
    for (const id of [-1n, 0n, 1n, 2n, 3n, 4n, 1n << 32n, (1n << 63n) - 1n]) {
      for (let j = 0; j < 4; ++j) {
        bytes.writeBigInt64LE(-(1n << 63n) + BigInt(j), nodes + 16 * j);
        bytes.writeBigInt64LE((1n << 57n) + BigInt(j), nodes + 16 * j + 8);
        bytes.writeBigInt64LE(-101n - BigInt(j), types + 16 * j);
        bytes.writeBigInt64LE(-205n - BigInt(j), types + 16 * j + 8);
      }
      const expected = Buffer.from(bytes);
      const layout = validate({addresses});
      assert.deepEqual(layout.map(x => [x.writable, x.rows]), [[false, left], [true, right]]);
      const conditional = name === "read_if" || name === "read_else";
      if (conditional) {
        const skip = Number(name === "read_else");
        assert.equal(call(p, id, skip), skip ? id : 0n);
        assert(bytes.equals(expected), "skipped call changed memory");
        ++total;
      }
      const invoke = () => conditional ? call(p, id, Number(name === "read_if")) : call(p, id);
      if (id < 0n || id >= BigInt(Math.min(left, right))) {
        assert.throws(invoke, /unreachable|unexpected import call/);
        ++faults;
      } else {
        const offset = Number(id) * 16;
        expected.writeBigInt64LE(bytes.readBigInt64LE(nodes + offset), types + offset + 8);
        const old = bytes.readBigInt64LE(nodes + offset + 8);
        assert.equal(invoke(), name === "copy_width" ? undefined : old);
        ++total;
      }
      assert(bytes.equals(expected), `${name} corrupted a table, field or header`);
    }
  }
  console.log(name, "passed", total, "returns,", faults, "faults and 8 layout rejections");
} else if (["save_width", "read_back", "read_live", "read_copy", "cached_width", "repeated"].includes(name)) {
  // Probe the same table with a borrowed row and a copied row. Values
  // on the two sides of the write deliberately include different high words.
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const p = 131, header = 301, data = bytes.length - 16 * 4;
  const sp = instance.exports.s?.value ?? 0;
  if (wasm.scratch_bytes) {
    assert.equal(wasm.frame_limits, 2);
    assert(header + 24 <= sp && sp + wasm.scratch_bytes <= Math.min(data, 8 << 20));
  }
  bytes.writeUInt32LE(header, p);
  const classify = name === "cached_width" || name === "repeated";
  const first = [-(1n << 63n), -1n, 0n, 1n, 1n << 34n, (1n << 63n) - 1n];
  const cases = classify ? Array.from({length: name === "repeated" ? 8 : 4},
    (_, k) => [k >> 2, (k >> 1) & 1, k & 1]) : first.map(v => [0, 0, 0, v]);
  let total = 0, faults = 0;
  for (const n of [0, 1, 4]) {
    tableHeader(bytes, header, data, n);
    if (wasm.scratch_bytes) {
      const validate = stack => checkReceiver({signature, wasm}, instance.exports.memory, p, {stack});
      validate(sp);
      assert.throws(() => validate(header), /overlaps scratch/);
    }
    for (const old of first) {
      for (let j = 0; j < 4; j++) {
        bytes.writeBigInt64LE(first[(j + 1) % first.length], data + 16 * j);
        bytes.writeBigInt64LE(-0x3030303030303030n + BigInt(j), data + 16 * j + 8);
      }
      const baseline = Buffer.from(bytes);
      for (const id of [-1n, 0n, 1n, 3n, BigInt(n), 1n << 32n, first.at(-1)]) {
        const valid = 0n <= id && id < BigInt(n);
        const offset = valid ? data + 16 * Number(id) : data;
        for (const [pad, image, run, value] of cases) {
          const args = name === "repeated" ? [pad, image, run] : classify ? [image, run] : [value];
          baseline.copy(bytes, data, data);
          bytes.writeBigInt64LE(old, offset);
          const expected = Buffer.from(bytes);
          if (!valid && !pad) {
            assert.throws(() => call(p, id, ...args), /unreachable|unexpected import call/);
            faults++;
          } else {
            const size = old >= 0n ? old : image ? 24n : run ? 32n : 8n;
            if (!pad) expected.writeBigInt64LE(classify ? size : value, offset);
            const want = pad ? 0n : classify ? size :
              name === "save_width" ? undefined : name === "read_copy" ? old : value;
            assert.equal(call(p, id, ...args), want);
            total++;
          }
          if (wasm.scratch_bytes) {
            // A trapped Wasm call unwinds control, not the global stack cursor.
            if (valid || pad) assert.equal(instance.exports.s.value, sp);
            else instance.exports.s.value = sp;
            bytes.copy(expected, sp, sp, sp + wasm.scratch_bytes);
          }
          assert.equal(instance.exports.u.value, 0);
          assert.equal(instance.exports.a.value, 0);
          assert(bytes.equals(expected), `${name} changed another row, column or header`);
        }
      }
    }
  }
  console.log(name, "passed", total, "returns and", faults, "out-of-range cases");
} else if (name === "frame_width") {
  let cases = 0;
  for (const hit of [0, 1]) for (const image of [0, 1]) for (const run of [0, 1]) {
    for (const cached of ids) {
      const plain = ~cached;
      assert.equal(call(hit, cached, image, run, plain), hit ? cached : image ? 24n : run ? 32n : plain);
      cases++;
    }
  }
  console.log(name, "passed", cases, "cache and join cases");
} else if (name === "has_region") {
  for (let mask = 0; mask < 32; ++mask) {
    const args = Array.from({length: 5}, (_, i) => (mask >> i) & 1);
    assert.equal(call(...args), Number((mask & 1) !== 0 || mask === 2));
  }
  console.log(name, "passed all 32 classifications");
} else if (name === "high_valid") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const expected = Buffer.from(bytes);
  for (const flags of [0, 1, 0x7fffffff, 0x80000000, 0x80000001, 0xffffffff,
                        ...Array.from({length: 32}, (_, i) => 2 ** i)]) {
    assert.equal(call(flags), flags >>> 31);
    assert.equal(instance.exports.u.value, 0);
    assert.equal(instance.exports.a.value, 0);
    assert(bytes.equals(expected));
  }
} else if (["region_valid", "frame_valid", "remember_region", "remember_frame"].includes(name)) {
  const mask = 1 << (name.includes("region") ? 20 : 21);
  const reader = name.endsWith("_valid");
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const p = 131, header = 2033, rows = bytes.length - 48;
  bytes.writeUInt32LE(header, p);
  tableHeader(bytes, header, rows, 3);
  bytes.fill(0xa6, rows);
  const expected = Buffer.from(bytes);
  for (let i = 0; i < 3; i++) {
    const tag = rows + 16 * i;
    for (const id of [-2147483648, -1, i, (i + 1) % 3, 2147483647]) {
      for (const flags of [0, 1, 0x100000, 0x200000, 0x300000, 0x80000000,
                           0xaaaaaaaa, 0x55555555, ~mask >>> 0, 0xffffffff]) {
        bytes.writeInt32LE(id, tag);
        bytes.writeUInt32LE(flags, tag + 4);
        expected.writeInt32LE(id, tag);
        expected.writeUInt32LE(reader ? flags : (flags | mask) >>> 0, tag + 4);
        for (let repeat = 0; repeat < 2; ++repeat) {
          const value = reader ? Number(id === i && (flags & mask) !== 0) : undefined;
          assert.equal(call(p, BigInt(i)), value);
          assert(bytes.equals(expected));
          assert.equal(instance.exports.a.value, 0);
        }
      }
    }
  }
  assert.throws(() => call(p, 3n), /unreachable|unexpected import call/);
} else if (name === "cc_memo_prepare") {
  const {p, bytes} = programTables([], [{}, {}, {}], []);
  const first = bytes.readUInt32LE(bytes.readUInt32LE(p + 20));
  const expected = Buffer.from(bytes);
  for (let i = 0; i < 3; ++i) {
    const tag = first + i * 180 + 160;
    for (const id of [-1, i, (i + 1) % 3, -2147483648, 2147483647]) {
      for (const flags of [0, 0x15555555, 0x80000000, 0xffffffff]) {
        bytes.writeInt32LE(id, tag);
        bytes.writeUInt32LE(flags, tag + 4);
        expected.writeInt32LE(i, tag);
        expected.writeUInt32LE(id === i ? flags : 0, tag + 4);
        for (let repeat = 0; repeat < 2; ++repeat) {
          assert.equal(call(p, BigInt(i)), undefined);
          assert(bytes.equals(expected));
          assert.equal(instance.exports.a.value, 0);
        }
      }
    }
  }
  assert.throws(() => call(p, 3n), /unreachable|unexpected import call/);
} else if (name === "cc_memo_set2" || name === "cc_memo_set_bool") {
  const {p, bytes} = programTables([], [{}, {}, {}], []);
  const first = bytes.readUInt32LE(bytes.readUInt32LE(p + 20));
  const expected = Buffer.from(bytes);
  const bool = name === "cc_memo_set_bool";
  const counts = [...Array(32).keys(), 32, 63, 64, 0x80000000, 0xffffffff];
  const values = bool ? [0, 1] : [0, 1, 2, 3, 5, 0x80000000, 0xffffffff];
  for (let i = 0; i < 3; ++i) {
    const tag = first + i * 180 + 160;
    for (const id of [-1, i, (i + 1) % 3]) {
      for (const flags of [0, 0xaaaaaaaa, 0x55555555, 0xffffffff]) {
        for (const shift of counts) {
          for (const val of values) {
            bytes.writeInt32LE(id, tag);
            bytes.writeUInt32LE(flags, tag + 4);
            const code = bool ? val + 1 : val;
            const k = shift % 32;
            const old = id === i ? flags : 0;
            // Write the two positions independently, then account for
            // higher bits when the caller supplied more than two bits.
            let result = old;
            for (let j = k; j < 32; ++j) {
              if (j < k + 2) result &= ~(1 << j);
              if ((code >>> (j - k)) & 1) result |= 1 << j;
            }
            assert.equal(call(p, BigInt(i), shift, val), undefined);
            assert.equal(bytes.readInt32LE(tag), i);
            assert.equal(bytes.readUInt32LE(tag + 4), result >>> 0);
            expected.writeInt32LE(i, tag);
            expected.writeUInt32LE(result >>> 0, tag + 4);
          }
          assert.equal(instance.exports.memory.buffer, bytes.buffer);
          assert.equal(instance.exports.a.value, 0);
          assert(bytes.equals(expected));
        }
      }
    }
  }
  assert.throws(() => call(p, 3n, 0, 1), /unreachable|unexpected import call/);
} else if (name === "select_key" || name === "update_key") {
  receiverQueries(name, call, instance.exports.memory, signature, wasm);
} else if (name === "opt_bound_proven") {
  boundProven(name, call, instance.exports.memory, signature, wasm);
} else if (name === "cg_scan_node_flag" || name === "cg_scan_symbol_flag") {
  scanFlags(name, call, instance.exports.memory, signature, wasm);
} else if (name === "cg_scan_region") {
  scanRegion(name, call, instance.exports.memory, signature, wasm);
} else if (name === "publish_key" || name === "relay_key") {
  recordAnswers(name, call, instance.exports.memory, signature, wasm);
} else if (name === "opt_index_key_into") {
  indexKey(call, instance.exports.memory, programTables, signature, wasm);
} else if (name === "opt_sym_const_ub") {
  constantBound(call, programTables, instance.exports);
} else if (name === "opt_length_le") {
  lengthQuery(call, programTables, instance.exports);
} else if (name === "opt_has_len_min_raw") {
  lengthMinimum(call, programTables, instance.exports);
} else if (name === "opt_array_path_into") {
  arrayPath(call, instance.exports.memory, programTables, signature, wasm);
} else if (name === "opt_len_target_into") {
  lenTarget(call, instance.exports.memory, programTables, tableHeader, signature, wasm);
} else if (name === "cg_scan_patch" || name === "cg_scan_print_root") {
  scanPatch(name, call, instance.exports.memory, signature, wasm);
} else if (name === "cc_image_type" || name === "cc_variable_enum_image") {
  imageCaller(name, call, instance.exports.memory, programTables, signature, wasm);
} else if (name === "cc_size_class" || name === "cc_image_fields") {
  recursiveLayout(name, call, instance.exports.memory, programTables, signature, wasm);
} else if (name === "cg_byte_record") {
  byteRecord(call, instance.exports.memory, programTables, signature, wasm);
} else if (name === "cg_frame_owner") {
  frameOwner(call, instance.exports.memory, programTables, signature, wasm);
} else if (name === "cg_record_image") {
  recordImage(call, instance.exports.memory, programTables, signature, wasm);
} else if (["cg_memo_write", "cg_memo_set"].includes(name)) {
  const setter = name === "cg_memo_set";
  const terms = setter ? [0, 1] : [0n, 1n, 2n, 3n, 4n, -1n, -(1n << 63n)];
  const types = [0x1a5a5n, 0x2ffffn, 0x3n, 0x5acden, -1n, 0x60000n].map(memo => ({memo}));
  const {p, bytes, readOnly} = programTables([], types, []);
  const rows = bytes.readUInt32LE(bytes.readUInt32LE(p + 20));
  const [freeze] = signature.globals;
  assert.equal(freeze.name, "cg_type_memos_frozen");
  let cases = 0;
  for (const frozen of [0, 1]) {
    bytes[freeze.address] = frozen;
    const validate = () => checkReceiver({signature, wasm}, instance.exports.memory, p);
    const [layout] = validate();
    assert.deepEqual([layout.writable, layout.data, layout.rows], [true, rows, types.length]);
    bytes.writeUInt32LE(freeze.address, layout.header);
    assert.throws(validate, /overlaps cg_type_memos_frozen/);
    bytes.writeUInt32LE(rows, layout.header);
    readOnly(() => {
      for (let i = 0; i < types.length; i++) {
        const {memo} = types[i];
        const at = rows + 180 * i + 152;
        const id = BigInt(i);
        const tag = (id + 1n) * 65536n;
        const base = memo >= tag && memo < tag + 65536n ? memo : tag;
        for (let n = 0n; n < 32n; ++n) for (const v of terms) {
          const value = setter ? (v ? 3n : 1n) : v;
          const weight = 4n ** n;
          const keep = base - ((base / weight) % 4n) * weight;
          const expected = frozen ? memo : BigInt.asIntN(64, keep | value * weight);
          assert.equal(call(p, id, n, v), setter ? v : undefined);
          assert.equal(bytes.readBigInt64LE(at), expected);
          bytes.writeBigInt64LE(memo, at);
          ++cases;
        }
      }
      if (frozen) {
        // A load through either bad receiver would trap before the final store.
        for (const bad of [bytes.length - 1, bytes.length]) for (const id of [-1n, 0n, 6n, 1n << 32n]) {
          for (const v of terms) {
            assert.equal(call(bad, id, -1n, v), setter ? v : undefined);
            ++cases;
          }
        }
      }
    });
  }
  console.log(`${name} passed ${cases} cases with frozen, stale and matching keys.`);
} else if (["cc_memo_get2", "cg_memo_bits", "cg_memo_get"].includes(name)) {
  const types = [0n, 1n, 2n, 3n, 0xace4n, 0xffffn, 0x80000000n, -1n].map((flags, i) => ({
    memoId: i, memoFlags: Number(BigInt.asIntN(32, flags)),
    memo: (BigInt(i + 1) << 16n) | (flags & 65535n)
  }));
  types.push({memoId: -1, memoFlags: -1, memo: -1n}, {memoId: 0, memoFlags: -1, memo: 0x1ffffn});
  const {p, readOnly} = programTables([], types, []);
  readOnly(() => {
    types.forEach(({memo, memoId, memoFlags}, i) => {
      const id = BigInt(i);
      const counts = Array.from({length: 32}, (_, i) => i);
      if (name === "cc_memo_get2") counts.push(32, 33, 63, 64, 0x80000000, 0xffffffff);
      for (const j of counts) {
        if (name === "cc_memo_get2") {
          assert.equal(call(p, id, j), memoId === i ? (memoFlags >>> (j % 32)) & 3 : 0);
        } else {
          const n = BigInt(j);
          const bits = (memo >> 16n) === id + 1n ? (memo >> (2n * n)) & 3n : 0n;
          assert.equal(call(p, id, n), name === "cg_memo_bits" ? bits : (bits & 1n) ? bits >> 1n : -1n);
        }
      }
    });
  });
} else if (["cg_type_kind", "cc_kind", "opt_may_contain_array"].includes(name)) {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const values = [0n, 3n, 6n, 7n, -1n, ids[0], ids.at(-1), 0x7f0080ff3322n,
                  4n, 5n, 8n, 9n, 10n, (1n << 48n) + 5n];
  assert.equal(instance.exports.a.value, 0);
  for (const n of [0, 1, 2, values.length]) for (const end of [false, true]) {
    const record = end ? 131 : memory.byteLength - 374;
    const header = 1235;
    const first = end ? memory.byteLength - 180 * n : 2071;
    bytes.fill(0x5b, record, record + 374);
    bytes.writeUInt32LE(header, record + 20);
    bytes.writeUInt32LE(first, header);
    bytes.writeUInt32LE(n, header + 4);
    bytes.writeUInt32LE(0, header + 20);
    bytes.fill(0x6d, first, first + n * 180);
    for (let i = 0; i < n; i++) bytes.writeBigInt64LE(values[i], first + 180 * i);
    const before = Buffer.from(bytes);
    for (const id of ids) {
      const valid = id >= 0n && id < BigInt(n);
      const kind = valid ? values[Number(id)] : 0n;
      const expected = name === "opt_may_contain_array"
        ? Number(!valid || [5n, 6n, 7n, 8n, 9n].includes(kind)) : kind;
      assert.equal(call(record, id), expected, name + "(" + id + ")");
    }
    assert.equal(instance.exports.a.value, 0);
    assert.equal(instance.exports.memory.buffer, memory);
    assert.deepEqual(bytes, before);
  }
} else if (name === "life_mark_set") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const expected = Buffer.from(bytes);
  const header = 131;
  for (const count of [0, 1, 2, 19, 257]) {
    for (const data of [501, memory.byteLength - count]) {
      bytes.fill(0xa5, header, header + 24);
      tableHeader(bytes, header, data, count);
      bytes.copy(expected, header, header, header + 24);
      for (let j = 0; j < count; j++) bytes[data + j] = 2 + (j % 254);
      bytes.copy(expected, data, data, data + count);
      const n = BigInt(count);
      for (const i of [-(1n << 63n), -1n, 0n, n, n + 1n, (1n << 32n) + 1n,
                       (1n << 63n) - 1n, 1n, n - 1n, 1n, n / 2n]) {
        if (i > 0n && i < n) expected[data + Number(i)] = 1;
        assert.equal(call(header, i), undefined);
        assert.equal(instance.exports.memory.buffer, memory);
        assert.ok(bytes.equals(expected), `memory differs after marking ${i} in array of length ${n}`);
      }
    }
  }
} else if (name === "ws_restore_prog_scalars" || name === "ws_save_prog_scalars") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const save = name === "ws_save_prog_scalars";
  // Packed Program offset, aligned WatchSession offset and optional byte width.
  const fields = [[104,40], [112,48], [211,56,1], [212,57,1], [240,64], [88,80], [36,88],
                  [256,96,1], [257,104], [265,112], [273,120], [281,128]];
  if (save) fields.push([76, 72]); // type_indexed is saved only
  const copies = save ? fields.map(([a, b, width]) => [b, a, width]) : fields;
  for (const [p, ws] of [[131, bytes.length - 1792], [bytes.length - 374, 2048], [4099, 4480]]) {
    const [target, source] = save ? [ws, p] : [p, ws];
    for (let flags = 0; flags < 8; flags++) {
      bytes.fill(0xa5, p, p + 374);
      bytes.fill(0x5a, ws, ws + 1792);
      let bit = 0;
      copies.forEach(([dest, src, width], i) => {
        if (width === 1) {
          const value = (flags >>> bit++) & 1;
          bytes[source + src] = value;
          bytes[target + dest] = 1 - value;
        } else {
          bytes.writeBigInt64LE(ids[(i + flags) % ids.length] ^ (BigInt(i) << 54n), source + src);
        }
      });
      const expected = Buffer.from(bytes);
      for (const [dest, src, width = 8] of copies) bytes.copy(expected, target + dest, source + src, source + src + width);
      assert.equal(call(p, ws), undefined);
      assert.equal(instance.exports.memory.buffer, memory);
      assert(bytes.equals(expected));
    }
  }
} else if (name === "life_mask_has") {
  const masks = new Set([0n, -1n, -2n, 0x5555555555555555n]);
  for (let bit = 0n; bit < 64n; bit++) masks.add(1n << bit);
  for (const mask of masks) for (let index = 0n; index < 64n; index++) {
    const expected = mask === -1n || (index < 62n && (mask & (1n << index)) !== 0n);
    assert.equal(call(mask, index), Number(expected));
  }
  console.log(name, masks.size * 64, "mask comparisons");
} else if (name === "life_reset_validation") {
  // Independent packed LifeFrame layout, including both embedded LifeValues.
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const expected = Buffer.from(bytes);
  const size = 704;
  for (const base of [131, memory.byteLength - size]) {
    for (const epoch of [-(1n << 63n), -1n, 0n, 1n, (1n << 53n) + 1n, (1n << 63n) - 2n]) {
      for (let i = 0; i < size; i++) bytes[base + i] = (i * 13 + 19) & 255;
      for (const offset of [196, 659, 660, 661]) bytes[base + offset] = 1;
      bytes.writeBigInt64LE(epoch, base + 213);
      bytes.copy(expected, base, base, base + size);
      for (const offset of [196, 659, 660, 661]) expected[base + offset] = 0;
      for (const offset of [180, 188, 221, 229, 237, 245]) expected.writeBigInt64LE(-1n, base + offset);
      expected.writeBigInt64LE(epoch + 1n, base + 213);
      assert.equal(call(base), undefined);
      assert.equal(instance.exports.memory.buffer, memory);
      assert.deepEqual(bytes.subarray(base, base + size), expected.subarray(base, base + size));
    }
    assert.deepEqual(bytes, expected);
  }
} else if (name === "pop_instantiation" || name === "set_depth") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const expected = Buffer.from(bytes);
  const size = name === "pop_instantiation" ? 374 : 18;
  for (const base of [131, memory.byteLength - size]) {
    const set = (offset, value) => {
      bytes.writeBigInt64LE(value, base + offset);
      expected.writeBigInt64LE(value, base + offset);
    };
    const check = () => {
      assert.equal(instance.exports.memory.buffer, memory);
      assert.deepEqual(bytes.subarray(base, base + size), expected.subarray(base, base + size));
    };
    bytes.fill(0x5b, base, base + size);
    expected.fill(0x5b, base, base + size);
    if (name === "pop_instantiation") {
      for (const depth of ids) {
        set(221, depth);
        assert.equal(call(base), undefined);
        if (depth > 0n) expected.writeBigInt64LE(depth - 1n, base + 221);
        check();
      }
    } else {
      for (const depth of ids) for (const flag of [0, 1]) {
        for (const next of [depth, ~depth, depth ^ (1n << 48n)]) {
          bytes[base] = flag;
          set(1, depth);
          set(10, ~depth);
          assert.equal(call(base, next), undefined);
          expected.writeBigInt64LE(depth, base + 10);
          expected.writeBigInt64LE(next, base + 1);
          expected[base] = Number(depth === next);
          check();
        }
      }
    }
    assert.deepEqual(bytes, expected);
  }
} else if (name === "check_primitive_token") {
  const table = [1n, 5n, 2n, 3n, 4n, 5n, 6n, 7n, 8n, 9n, 10n, 11n];
  for (const id of ids) {
    assert.equal(call(id), table[Number(id - 89n)] ?? -1n);
  }
} else if (name === "lex_hex") {
  for (let c = 0; c < 256; c++) {
    const ch = String.fromCharCode(c);
    const value = /^[0-9a-f]$/i.test(ch) ? parseInt(ch, 16) : -1;
    assert.equal(call(c), BigInt(value), "lex_hex(" + c + ")");
  }
} else if (name === "token_ident_key") {
  identifierKeys();
} else if (name === "bytes_hash") {
  const {memory, a} = instance.exports;
  const bytes = Buffer.from(memory.buffer);
  const before = Buffer.alloc(bytes.length);
  assert(wasm.empty_channels);
  function check(data, expected) {
    const start = bytes.length - data.length;
    bytes.set(data, start);
    bytes.copy(before);
    const hash = hash32(data);
    if (expected !== undefined) assert.equal(hash, expected);
    assert.equal(call(BigInt(start) | (BigInt(data.length) << 32n)), hash);
    assert.equal(memory.buffer, bytes.buffer);
    assert(bytes.equals(before));
    assert.equal(a.value, 0);
  }
  // RFC 9923's 32-bit test vectors, without a string terminator.
  check([], 0x811c9dc5n);
  check(Buffer.from("a"), 0xe40c292cn);
  check(Buffer.from("foobar"), 0xbf9cf968n);
  for (let c = 0; c < 256; ++c) check([c]);
  for (const length of [2, 10, 11, 127, 128, 256, 4097, 16385]) {
    check(Buffer.from(Array.from({length}, (_, i) => (i * 197 + (i >> 7)) & 255)));
  }
} else if (name === "node_extra_slot") {
  const memory = instance.exports.memory.buffer;
  const bytes = Buffer.from(memory);
  const p = 131, slotHeader = 2301, rowHeader = 2401;
  bytes.writeUInt32LE(slotHeader, p + 24);
  bytes.writeUInt32LE(rowHeader, p + 32);
  let checks = 0, wrapped = 0;
  for (const n of [1, 2, 4, 8, 32, 256]) {
    const slots = bytes.length - 4 * n;
    const rows = slots - 32 * n;
    tableHeader(bytes, slotHeader, slots, n);
    for (const key of [...ids, -2147483648n, 2147483647n]) {
      const hash = BigInt.asUintN(64, key * 0x9e3779b97f4a7c15n);
      const start = Number((hash ^ (hash >> 32n)) % BigInt(n));
      // Leave one hole. For signed i32 keys also arrange two possible
      // matches so that the implementation must select the earlier one.
      for (const found of [false, true]) {
        if (found && (n === 1 || BigInt.asIntN(32, key) !== key)) continue;
        const hole = (start + n - 1) % n;
        const entries = Array.from({length: n}, (_, i) => i === hole ? 0 : n - i);
        const nodes = Array(n).fill(key === -1n ? 0 : -1);
        if (found) {
          for (const distance of [Math.floor((n - 2) / 2), n - 2]) {
            nodes[entries[(start + distance) % n] - 1] = Number(key);
          }
        }
        tableHeader(bytes, rowHeader, rows, n === 1 ? 0 : n);
        bytes.fill(0x5b, rows, slots);
        nodes.forEach((v, i) => bytes.writeInt32LE(v, rows + 32 * i));
        entries.forEach((v, i) => bytes.writeInt32LE(v, slots + 4 * i));
        const path = entries.slice(start).concat(entries.slice(0, start));
        const distance = path.findIndex(x => x === 0 || BigInt(nodes[x - 1]) === key);
        assert(distance >= 0);
        const expected = (start + distance) % n;
        if (expected < start) wrapped++;
        assert.equal(call(p, key), BigInt(expected));
        entries.forEach((v, i) => assert.equal(bytes.readInt32LE(slots + 4 * i), v));
        checks++;
      }
    }
  }
  assert(wrapped > 0);
  assert.equal(instance.exports.memory.buffer, memory);
  assert.equal(instance.exports.a.value, 0);
  // A nonzero invalid link must fault on the row read. A full table
  // with no match is excluded by the contract and could run forever.
  const slot = bytes.length - 4;
  tableHeader(bytes, slotHeader, slot, 1);
  tableHeader(bytes, rowHeader, slot, 0);
  for (const invalid of [-1, 1, -2147483648]) {
    bytes.writeInt32LE(invalid, slot);
    assert.throws(() => call(p, 0n), /unreachable|unexpected import call/);
  }
  console.log(name, checks, "probes including", wrapped, "wraparounds");
} else if (name === "cg_vector_offset" || name === "life_assume_hash") {
  const wrap = x => BigInt.asIntN(64, x);
  const vectors = new Set(lebVectors(true).map(([[v]]) => v));
  const stop = 1n << (name === "life_assume_hash" ? 62n : 59n);
  for (let d = -2n; d <= 2n; d++) {
    vectors.add(-stop + d);
    vectors.add(stop + d);
  }
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const before = Buffer.from(bytes);
  let exact = 0, overflow = 0;
  for (const x of vectors) {
    if (name === "life_assume_hash") {
      const frame = wrap(x * 37n), index = wrap(~x), subject = wrap(x + 493n);
      for (const flag of [0, 1]) {
        const key = x * 2n + BigInt(flag);
        const seed = BigInt.asUintN(64, (frame * 11400714819323198485n) ^
          (key * 14029467366897019727n) ^ (index * 1609587929392839161n) ^
          (subject * 9650029242287828579n));
        const actual = call(frame, x, index, subject, flag);
        assert.equal(actual, (seed ^ (seed >> 29n)) >> 1n);
        assert(actual >= 0n);
        if (key === wrap(key)) exact++;
        else overflow++;
      }
    } else {
      const start = wrap(16n * x), end = wrap(start + 16n);
      for (const size of [ids[0], -1n, 0n, 15n, 16n, 17n, wrap(end - 1n), end, wrap(end + 1n), ids.at(-1)]) {
        const expected = end > size ? size - 16n : start;
        assert.equal(call(x, size), wrap(expected));
        if (start === x * 16n && end === start + 16n && expected === wrap(expected)) exact++;
        else overflow++;
      }
    }
  }
  assert(exact && overflow);
  assert(bytes.equals(before));
  console.log(name, exact, "in range and", overflow, "wrapping cases");
} else if (name === "ww") {
  const {name: flag, address} = signature.globals[0];
  assert.equal(flag, "cg_wide");
  const bytes = Buffer.from(instance.exports.memory.buffer);
  let exact = 0, overflow = 0;
  for (const wide of [0, 1]) {
    const stride = wide ? 8n : 4n;
    const stop = (1n << 63n) / stride;
    const words = new Set(lebVectors(true).map(([[v]]) => v));
    for (let d = -2n; d <= 2n; d++) {
      words.add(-stop + d);
      words.add(stop + d);
    }
    bytes[address] = wide;
    bytes[address + 1] = bytes[address - 1] = wide ^ 1;
    const before = Buffer.from(bytes);
    for (const n of words) {
      const expected = n * stride;
      const admitted = -stop <= n && n < stop;
      assert.equal(admitted, BigInt.asIntN(64, expected) === expected);
      assert.equal(call(n), BigInt.asIntN(64, expected));
      if (admitted) exact++;
      else overflow++;
    }
    assert(bytes.equals(before));
    assert.equal(instance.exports.a.value, 0);
  }
  assert(exact && overflow);
  console.log(name, exact, "in range and", overflow, "wrapping products");
} else if (["node_extra_bucket", "check_effect_slot", "life_root_hash", "life_frame_hash",
            "life_span_hash", "life_walk_hash", "life_typed_hash"].includes(name)) {
  const scale = (x, k) => BigInt.asUintN(64, x * k);
  const two = ["life_frame_hash", "life_span_hash", "life_walk_hash", "life_typed_hash"].includes(name);
  const factor = name === "life_root_hash" ? 0x100000001b3n : 0x9e3779b97f4a7c15n;
  const shift = name === "node_extra_bucket" ? 32n : name === "check_effect_slot" ? 31n : 29n;
  const masks = [0n, 1n, 7n, 0x12345n, 0x100000001n, 0x7fffffffffffffffn];
  if (name === "node_extra_bucket") masks.push(-1n, -(1n << 63n));
  for (const x of ids) {
    for (const y of two ? [0n, 1n, -1n, ~x, ids[0], ids.at(-1)] : [0n]) {
      const h = scale(x, factor) ^ scale(y, 0xc2b2ae3d27d4eb4fn);
      for (const mask of masks) {
        const expected = BigInt.asIntN(64, (h ^ (h >> shift)) & mask);
        assert.equal(two ? call(x, y, mask) : call(x, mask), expected);
      }
    }
  }
} else if (name === "check_name_bucket" || name === "life_index_bucket") {
  const nameTable = name === "check_name_bucket";
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const c = 131, header = c + (nameTable ? 296 : 1060);
  for (const n of [1, 2, 3, 5, 16, 255, 512]) {
    const data = bytes.length - 4 * n;
    bytes.fill(0x5b, data);
    tableHeader(bytes, header, data, n);
    const before = Buffer.from(bytes);
    for (const [i, x] of ids.entries()) {
      const y = ids[(19 * i + 41) % ids.length];
      const h = BigInt.asUintN(64, (x * 11400714819323198485n) ^ (y * 14029467366897019727n));
      const actual = nameTable ? call(c, x, y) : call(c, x);
      assert.equal(actual, (nameTable ? h ^ (h >> 31n) : x) & BigInt(n - 1));
      assert(actual >= 0n && actual < n);
    }
    assert.deepEqual(bytes, before);
    assert.equal(instance.exports.a.value, 0);
  }
  console.log(name, 7 * ids.length, "indices with embedded table lengths");
} else if (name === "life_pair_bucket" || name === "life_read_bucket") {
  const read = name === "life_read_bucket";
  for (const [i, x] of ids.entries()) {
    const y = ids[(13 * i + 19) % ids.length], z = ids[(17 * i + 11) % ids.length];
    const h = BigInt.asUintN(64, (x * 11400714819323198485n) ^ (y * 14029467366897019727n)
      ^ (read ? z * 1099511628211n : 0n));
    for (const count of [1n, 2n, 3n, 7n, 8n, 65537n, 1n << 61n, ids.at(-1)]) {
      const actual = read ? call(x, y, z, count) : call(x, y, count);
      assert.equal(actual, (h ^ (h >> 29n)) & (count - 1n));
      assert(actual >= 0n && actual < count);
    }
  }
} else if (name === "life_alt_hash_step" || name === "life_atom_hash") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const step = name === "life_alt_hash_step";
  const edges = [0, -1, 1, -2147483648, 2147483647, -2, 0x12345678, -987654321];
  let seed = 0x817cc1b7, checks = 0;
  function next() {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed | 0;
  }
  for (let i = 0; i < 256; i++) {
    const p = bytes.length - (i % 2 ? 27 : 32);
    const alt = bytes.subarray(p, p + 27);
    alt.fill(0xa5);
    for (const [j, offset] of [0, 4, 8, 12, 20].entries()) {
      alt.writeInt32LE(i < 8 ? edges[(i + 3 * j) % 8] : next(), offset);
    }
    const h = step ? (i < 4 ? [0n, -1n, 1n << 63n, (1n << 63n) - 1n][i]
      : BigInt(next()) << 32n | BigInt(next() >>> 0)) : 1469598103934665603n;
    const x = BigInt.asUintN(64, (h ^ alt.readBigUInt64LE(0)) * 11400714819323198485n);
    const y = BigInt.asUintN(64, (x ^ alt.readBigUInt64LE(8)) * 14029467366897019727n);
    for (let mask = 0; mask < 8; mask++) {
      for (let j = 0; j < 3; j++) alt[24 + j] = mask >> j & 1;
      const z = y ^ BigInt(alt.readUInt32LE(20)) ^ (BigInt(mask) << 32n);
      const mixed = BigInt.asUintN(64, (z ^ (z >> 29n)) * 1099511628211n);
      const expected = step ? BigInt.asIntN(64, z) : (mixed ^ (mixed >> 31n)) >> 1n;
      // Changing the unprojected field must leave both results alone.
      for (const unused of [0, -1]) {
        alt.writeInt32LE(unused, 16);
        const before = Buffer.from(alt);
        assert.equal(step ? call(h, p) : call(p), expected);
        assert.deepEqual(alt, before);
        checks++;
      }
    }
  }
  console.log(name, "matched", checks, "packed records");
} else if (name === "life_alt_flags") {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const p = bytes.length - 27;
  bytes.fill(0xa5, p);
  for (let mask = 0; mask < 8; mask++) {
    for (let i = 0; i < 3; i++) bytes[p + 24 + i] = (mask >> i) & 1;
    const before = Buffer.from(bytes.subarray(p));
    assert.equal(call(p), mask);
    assert.deepEqual(bytes.subarray(p), before);
  }
} else if (name === "same_flag" || name === "different_flag") {
  for (const a of [0, 1]) for (const b of [0, 1]) {
    assert.equal(call(a, b), Number((a === b) === (name === "same_flag")));
  }
  console.log(name, "passed its four-entry truth table");
} else if (name === "or_unset") {
  const cases = [0, 6, 7, 8, -1, -7, 0x7fffffff, -2147483648];
  for (const x of cases) assert.equal(call(x), x === 7 ? -1 : x);
  console.log(name, "passed", cases.length, "signed returns");
} else if (["is_sentinel", "is_set", "is_lowest"].includes(name)) {
  const expected = {
    is_sentinel: x => x === -3,
    is_set: x => x !== -1,
    is_lowest: x => x === -2147483648,
  }[name];
  const cases = [0, 1, 3, 0x7ffffffd, 0x7fffffff, -2147483648, -2147483647, -65536, -4, -3, -2, -1];
  for (let bit = 0; bit < 32; bit++) cases.push(1 << bit, ~(1 << bit), -3 ^ (1 << bit));
  for (const x of cases) assert.equal(call(x), Number(expected(x)), `${name}(${x})`);
  console.log(name, "passed", cases.length, "signed comparisons");
} else if (name === "life_alt_same") {
  const {p, c, bytes, readOnly} = programTables([], [], []);
  const fields = [0, 4, 8, 12, 20];
  const values = [0, -1, 0x7fffffff, -2147483648, 17];
  for (const base of [p, c]) {
    fields.forEach((offset, i) => bytes.writeInt32LE(values[i], base + offset));
    bytes.fill(0, base + 24, base + 27);
  }
  // LifeAlt.next participates in list storage but not the equality.
  bytes.writeInt32LE(32, p + 16);
  bytes.writeInt32LE(-1, c + 16);
  let cases = 0;
  readOnly(() => {
    for (let a = 0; a < 8; ++a) for (let b = 0; b < 8; ++b) {
      for (let bit = 0; bit < 3; ++bit) {
        bytes[p + 24 + bit] = (a >> bit) & 1;
        bytes[c + 24 + bit] = (b >> bit) & 1;
      }
      assert.equal(call(p, c), Number(a === b));
      assert.equal(call(c, p), Number(a === b));
      assert.equal(call(p, p), 1);
      cases += 3;
      for (const offset of fields) {
        bytes[c + offset + 3] ^= 128;
        assert.equal(call(p, c), 0);
        ++cases;
        bytes[c + offset + 3] ^= 128;
      }
    }
    bytes.fill(0, p + 24, p + 27);
    bytes.fill(0, c + 24, c + 27);
  });
  console.log(name, "passed", cases, "alias, flag and record comparisons");
} else if (name === "add_byte64") {
  let cases = 0;
  for (const x of [0n, 123n, (1n << 63n) - 1n, -256n, -255n, -2n, -1n]) {
    for (let b = 0; b < 256; ++b) {
      assert.equal(call(x, b), BigInt.asIntN(64, x + BigInt(b)));
      ++cases;
    }
  }
  console.log(`${name} passed ${cases} zero-extended byte sums.`);
} else if (name === "add_u32" || name === "add_u64") {
  const width = name === "add_u32" ? 32 : 64;
  const arg = x => width === 32 ? Number(x) : x;
  const high = 1n << BigInt(width - 1);
  const values = [0n, 1n, 2n, high - 1n, high, high + 1n, 2n * high - 2n, 2n * high - 1n];
  for (const x of values) for (const y of values) {
    const observed = BigInt.asUintN(width, BigInt(call(arg(x), arg(y))));
    assert.equal(observed, (x + y) % (2n * high));
  }
  console.log(`${name} passed ${values.length ** 2} boundary sums.`);
} else if (name === "join_flags") {
  for (let a = 0; a < 256; ++a) for (let b = 0; b < 256; ++b) {
    assert.equal(call(a, b), a | b);
  }
  console.log(`${name} passed all 65,536 ordered byte pairs.`);
} else if (name === "shift_i64" || name === "flip_u64") {
  let admitted = 0, outside = 0;
  for (const x of [0n, 1n, -1n, -2n, 0x7fffffffffffffffn, -0x8000000000000000n,
                   0x5555555555555555n, -0x5555555555555556n]) {
    if (name === "flip_u64") {
      assert.equal(call(x), BigInt.asIntN(64, -1n - x));
      ++admitted;
    } else {
      for (const n of [-0x8000000000000000n, -1n, 0n, 1n, 7n, 31n, 32n, 63n, 64n, 65n]) {
        const factor = 2n ** BigInt.asUintN(6, n);
        assert.equal(call(x, n), BigInt.asIntN(64, x * factor));
        if (n >= 0n && n < 64n) ++admitted;
        else ++outside;
      }
    }
  }
  console.log(`${name} passed ${admitted} checked inputs and ${outside} Wasm-only counts.`);
} else if (name === "life_assume_meta") {
  // Evaluate the layout in infinite two's complement, then take machine widths.
  const scopes = [-1n, -(1n << 25n), 0n, 1n, (1n << 25n) - 1n, 1n << 25n,
                  (1n << 58n) + 1n, -(1n << 63n), (1n << 63n) - 1n];
  let admitted = 0, outside = 0;
  for (const frame of scopes) for (const query of [-1n, 0n, 1n, 7n, 8n, 1n << 28n, 1n << 61n]) {
    for (const flag of [0, 1]) for (const state of [-1n, 0n, 1n, 3n, 4n, 8n, 64n, 1n << 31n]) {
      const packed = BigInt.asIntN(64, frame * 64n | query * 8n | BigInt(flag * 4) | state);
      const low = BigInt.asIntN(32, packed);
      if (packed === low) ++admitted;
      else ++outside;
      assert.equal(call(frame, query, flag, state), Number(low));
    }
  }
  assert(admitted > 0 && outside > 0);
  console.log(`${name} passed ${admitted} checked casts and ${outside} Wasm-only truncations.`);
} else if (/^cache_get_(u8|u32|i32|u64)$/.test(name)) {
  byteCursor(name, call, instance.exports.memory);
} else if (name === "cache_expect") {
  cursorMatch(name, call, instance.exports.memory);
} else if (name === "life_isl_get_len") {
  boundedLength(name, call, instance.exports.memory);
} else if (name === "parse_rebase_index") {
  // Only an index into this file moves. The negative ones mean "none".
  const edges = [-(2 ** 31), -(2 ** 31) + 1, -65537, -2, -1, 0, 1, 2, 65536, 2 ** 30, 2 ** 31 - 2, 2 ** 31 - 1];
  let moved = 0, kept = 0;
  for (const index of edges) for (const base of edges) {
    const sum = index < 0 ? index : index + base;
    // The entry condition excludes sums past i32, which -O2 doesn't check.
    if (sum > 2 ** 31 - 1) continue;
    assert.equal(call(index, base), sum, `${index} from ${base}`);
    index < 0 ? kept++ : moved++;
  }
  assert(moved > 0 && kept > 0);
  console.log(name, {moved, kept});
} else if (name === "cg_numeric_opcode") {
  // Opcodes from the Wasm specification, signed and unsigned. Floats have no
  // integer-only operators, and any other operator has no opcode.
  const operators = {eq: [37, 19], ne: [38, 20], lt: [39], gt: [40], le: [41], ge: [42], add: [21], sub: [22],
                     mul: [23], div: [24], rem: [25], and: [49], or: [50], xor: [51], shl: [43], shr: [44]};
  const i32 = {eq: [0x46], ne: [0x47], lt: [0x48, 0x49], gt: [0x4a, 0x4b], le: [0x4c, 0x4d], ge: [0x4e, 0x4f],
               add: [0x6a], sub: [0x6b], mul: [0x6c], div: [0x6d, 0x6e], rem: [0x6f, 0x70], and: [0x71], or: [0x72],
               xor: [0x73], shl: [0x74], shr: [0x75, 0x76]};
  const i64 = {eq: [0x51], ne: [0x52], lt: [0x53, 0x54], gt: [0x55, 0x56], le: [0x57, 0x58], ge: [0x59, 0x5a],
               add: [0x7c], sub: [0x7d], mul: [0x7e], div: [0x7f, 0x80], rem: [0x81, 0x82], and: [0x83], or: [0x84],
               xor: [0x85], shl: [0x86], shr: [0x87, 0x88]};
  const f32 = {eq: [0x5b], ne: [0x5c], lt: [0x5d], gt: [0x5e], le: [0x5f], ge: [0x60],
               add: [0x92], sub: [0x93], mul: [0x94], div: [0x95]};
  const f64 = {eq: [0x61], ne: [0x62], lt: [0x63], gt: [0x64], le: [0x65], ge: [0x66],
               add: [0xa0], sub: [0xa1], mul: [0xa2], div: [0xa3]};
  const tokens = new Map(Object.entries(operators).flatMap(([key, ids]) => ids.map(id => [BigInt(id), key])));
  const others = [-(1n << 63n), -1n, 1n << 32n, (1n << 32n) + 21n, (1n << 63n) - 1n];
  let opcodes = 0, none = 0;
  for (const op of [...Array(80).keys()].map(BigInt).concat(others)) {
    for (const [width, table] of [[0x7fn, i32], [0x7en, i64], [0x7dn, f32], [0x7cn, f64], [0n, i32], [-1n, i32]]) {
      for (const unsigned of [0, 1]) {
        // The compiler spells .== and .!= only for integers.
        const key = table === f32 || table === f64 ? op !== 19n && op !== 20n && tokens.get(op) : tokens.get(op);
        const codes = table[key];
        assert.equal(call(op, width, unsigned), BigInt(codes ? codes.at(unsigned * (codes.length - 1)) : 0),
                     `${key ?? op} at ${width}, unsigned ${unsigned}`);
        codes ? opcodes++ : none++;
      }
    }
  }
  assert(opcodes > 0 && none > 0);
  console.log(name, {opcodes, none});
} else if (["wchk_decode_node", "wchk_decode_scope"].includes(name)) {
  // -1 means "none", other codes count up from one base or down from another.
  const node = name === "wchk_decode_node";
  const edges = [-(2 ** 31), -(2 ** 31) + 1, -65537, -4, -3, -2, -1, 0, 1, 2, 65536, 2 ** 31 - 1];
  const bases = [-(1n << 40n), -(1n << 31n), -1n, 0n, 1n, 77n, 1n << 30n, (1n << 31n) - 1n, 1n << 40n];
  let answers = 0;
  for (const code of edges) for (const one of bases) for (const two of bases) {
    const n = BigInt(code);
    const expected = code === -1 ? -1n
      : node ? (code >= 0 ? one + n : two - n - 2n)
      : code === -2 ? one : code >= 0 ? n : two - n - 3n;
    // The entry condition excludes answers outside i32, which -O2 doesn't check.
    if (BigInt.asIntN(32, expected) !== expected) continue;
    assert.equal(call(code, one, two), Number(expected), `${code} from ${one} or ${two}`);
    answers++;
  }
  assert(answers > 300);
  console.log(name, answers, "decoded references passed");
} else if (name === "cg_inline_array_receiver") {
  // Type IDs below 13 are builtins, whatever their row holds.
  const [variable, limited, grow, growShrink] = [1n, 2n, 3n, 4n];
  const shapes = [];
  for (const kind of [5n, 6n, 0n]) for (const array of [0n, variable, limited, grow, growShrink, 5n, -1n]) {
    for (const count of [-1n, 0n, 9n]) shapes.push({kind, array, count});
  }
  const types = [...Array(13).fill({kind: 5n, array: variable, count: -1n}), ...shapes];
  const {p, bytes, readOnly} = programTables([], types, []);
  const destination = 1501;
  assert(bytes.length - 180 * types.length > destination + 100);
  const probes = [-(1n << 63n), -1n, 0n, 12n, ...shapes.map((_, i) => BigInt(13 + i)),
                  BigInt(types.length), 1n << 32n, (1n << 63n) - 1n];
  const owner = id => {
    if (id < 13n || id >= BigInt(types.length)) return null;
    const type = types[Number(id)];
    const owned = [variable, grow, growShrink].includes(type.array) || (type.array === limited && type.count < 0n);
    return type.kind === 5n && owned ? type.array : null;
  };
  let yes = 0, no = 0;
  for (const target of probes) for (const elements of [0, 1]) {
    bytes.fill(0x5b, destination, destination + 67);
    bytes.writeBigInt64LE(target, destination);
    bytes.writeUInt8(elements, destination + 24);
    const receiving = owner(target);
    readOnly(() => {
      for (const natural of probes) {
        const expected = owner(natural) === variable && receiving !== null
          && (elements === 1 || receiving !== variable);
        assert.equal(call(p, natural, destination), Number(expected), `${natural} into ${target}`);
        expected ? yes++ : no++;
      }
    });
  }
  assert(yes > 0 && no > 0);
  console.log(name, {yes, no});
} else if (name === "cc_parse_helper_id") {
  helperId(call, instance.exports.memory);
} else if (["cache_parse_uint", "driver_number", "driver_size"].includes(name)) {
  decimal(name, call, instance.exports.memory);
} else if (["cache_sip_round", "cache_sp_i64", "cache_sp_u8", "cache_sp_bytes"].includes(name)) {
  cacheRound(name, call, instance.exports.memory, signature);
} else if (signature.keyed) {
  ({set_live: liveCell, set_cell: cellMasks, reserve: idleGrowth, hold: innerRead, set_contents: islandCount,
    mark_cell: dirtyList, mark_root: dirtyList, life_mark_dirty_gcell: dirtyList, life_mark_dirty_groot: dirtyList, life_set_live: setLive,
    life_set_refs: setRefs,
  }[name] ?? pairWrites)(name, call, instance.exports.memory, signature, wasm);
} else if (name === "life_fpw_field_ord") {
  fieldOrd(name, call, instance.exports.memory, signature);
} else if (name === "life_fpw_hash_type") {
  typeHash(name, call, instance.exports.memory, signature);
} else if (name === "cache_rotr32" || name === "cache_rotl64") {
  // Rotate a fixed-length string. This avoids reproducing the compiler's
  // subtraction, shift masks and OR in the runtime oracle.
  const right = name === "cache_rotr32";
  const width = right ? 32 : 64;
  const words = [0n, -1n, 0x829e5174f0a3bc6dn, 0xaaaaaaaaaaaaaaaan];
  for (let bit = 0; bit < width; ++bit) words.push(1n << BigInt(bit));
  const counts = Array.from({length: 2 * width + 1}, (_, i) => BigInt(i));
  counts.push(1n << BigInt(width - 1), (1n << BigInt(width)) - 1n);
  for (const word of words) {
    const bits = BigInt.asUintN(width, word).toString(2).padStart(width, "0");
    for (const count of counts) {
      const offset = Number(count % BigInt(width));
      const cut = right ? width - offset : offset;
      const expected = BigInt("0b" + bits.slice(cut) + bits.slice(0, cut));
      const actual = right ? BigInt(call(Number(BigInt.asUintN(32, word)), Number(count))) : call(word, count);
      assert.equal(BigInt.asUintN(width, actual), expected);
    }
  }
} else if (["life_hash_step", "life_hash_finish", "life_summary_key", "life_mix"].includes(name)) {
  const samples = [...ids];
  let seed = 0x517cc1b727220a95n;
  for (let i = 0; i < 128; ++i) {
    seed = BigInt.asUintN(64, seed * 6364136223846793005n + 1442695040888963407n);
    samples.push(seed);
  }
  for (const h of samples) {
    if (name === "life_hash_finish") {
      const u = BigInt.asUintN(64, h);
      const x = BigInt.asUintN(64, (u ^ (u >> 29n)) * 0x100000001b3n);
      assert.equal(call(h), (x ^ (x >> 31n)) >> 1n);
      continue;
    }
    for (const part of [0n, 1n, -1n, 1n << 29n, ids[0], ids.at(-1), h, ~h]) {
      if (name === "life_summary_key") {
        const x = BigInt.asUintN(64, (h * 0x9e3779b97f4a7c15n) ^ part);
        assert.equal(call(h, part), (x ^ (x >> 29n)) >> 1n);
      } else if (name === "life_mix") {
        assert.equal(call(h, part), hashFields([h, part]));
      } else {
        const x = BigInt.asUintN(64, (h ^ part) * 0x100000001b3n);
        assert.equal(call(h, part), BigInt.asIntN(64, x ^ (x >> 29n)));
      }
    }
  }
} else if (name === "check_place_root" || name === "check_reference_kind") {
  const reference = name === "check_reference_kind";
  const links = reference ? [18, 21, 45] : [18, 21, 22, 23];
  const terminals = reference ? [22, 23, 17, 19, 20, -1, null] : [17, 16, 19, 20, 24, -1, null];
  const absent = reference ? 0n : -2n;
  for (const n of [0, 1, 2, 9, 257]) {
    const order = Array.from({length: n}, (_, i) => (i * 73) % n);
    for (const end of terminals) {
      const nodes = [], expected = [];
      let result = absent;
      for (let k = n - 1; k >= 0; --k) {
        const i = order[k];
        const terminal = end !== null && (k === n - 1 || (n > 9 && k % 29 === 27));
        const kind = terminal ? end : links[k % links.length];
        const symbol = [-2147483648, -1, 0, 127, 2147483647][i % 5];
        // A terminal link may be cyclic or dangling. It must not be used.
        const left = terminal ? (i % 2 ? i : n + 4) : (order[k + 1] ?? -2147483648);
        nodes[i] = {kind, symbol, left};
        if (terminal) result = reference ? BigInt(kind === 22 || kind === 23) : kind === 17 ? BigInt(symbol) : -2n;
        expected[i] = result;
      }
      const {p, readOnly} = programTables(nodes, [], []);
      readOnly(() => {
        for (const [i, value] of expected.entries()) assert.equal(call(p, BigInt(i)), value);
        for (const i of [ids[0], -1n]) assert.equal(call(p, i), absent);
      });
    }
  }
  const {p} = programTables([{kind: 21, left: 1}], [], []);
  assert.throws(() => call(p, 0n), /unreachable|unexpected import call/);
} else if (["lin_var_named", "lin_is_storage_place"].includes(name)) {
  linearLookup(assert, name, call, programTables);
} else if (["cg_hoist_unwrap", "opt_unwrap_deref", "lin_unwrap_synth"].includes(name)) {
  const synth = name === "lin_unwrap_synth";
  const flag = 1n << 34n;
  for (const n of [0, 1, 2, 29, 257]) {
    const order = Array.from({length: n}, (_, i) => (i * 73) % n);
    for (const mixed of [false, true]) {
      const nodes = [], endpoints = [];
      let endpoint = -2147483648n;
      for (let k = n - 1; k >= 0; --k) {
        const i = order[k];
        // Mutually distinguish an unrelated node, a real dereference,
        // a synthetic non-dereference and a synthetic dereference.
        const kind = mixed && k % 17 === 0 ? -1 : 18;
        const integer = mixed && k % 17 === 5 ? 24n : 23n;
        const flags = mixed && k % 17 === 8 ? ~flag : -1n;
        const take = kind === 18 && (synth ? (flags & flag) !== 0n : integer === 23n);
        if (!take) endpoint = BigInt(i);
        endpoints[i] = endpoint;
        nodes[i] = {kind, integer, flags, left: take ? (order[k + 1] ?? -2147483648) : i};
      }
      const {p, readOnly} = programTables(nodes, [], []);
      readOnly(() => {
        for (const [i, expected] of endpoints.entries()) assert.equal(call(p, BigInt(i)), expected);
        for (const i of [ids[0], -1n]) assert.equal(call(p, i), i);
      });
    }
  }
  const {p} = programTables([{kind: 18, integer: 23n, flags: flag, left: 1}], [], []);
  assert.throws(() => call(p, 0n), /unreachable|unexpected import call/);
} else if (name === "operation_value_type") {
  for (const n of [0, 1, 2, 11, 257]) {
    // Multiplication by a unit permutes the IDs. Exercise forward and
    // backward edges, a sentinel after the last row, and early stops.
    const order = Array.from({length: n}, (_, i) => (i * 73) % n);
    for (const stops of [false, true]) {
      const types = [];
      for (const [k, i] of order.entries()) {
        const terminal = stops && (k === n - 1 || k % 17 === 9);
        types[i] = terminal ? {kind: 4n, element: BigInt(i)} :
          {kind: 7n, element: k + 1 < n ? BigInt(order[k + 1]) : ids[0]};
      }
      const {p, readOnly} = programTables([], types, []);
      readOnly(() => {
        let expected = ids[0];
        for (const i of order.slice().reverse()) {
          if (types[i].kind !== 7n) expected = BigInt(i);
          assert.equal(call(p, BigInt(i)), expected);
        }
        for (const i of [ids[0], -1n]) assert.equal(call(p, i), i);
      });
    }
  }
  const {p} = programTables([], [{kind: 7n, element: 1n}], []);
  assert.throws(() => call(p, 0n), /unreachable|unexpected import call/);
} else if (name === "type_hash_of") {
  const types = ids.map((x, i) => ({
    kind: i % 3 === 0 ? 5n : ids[(19 * i + 2) % ids.length],
    element: ids[(11 * i + 7) % ids.length], count: ids[(13 * i + 1) % ids.length],
    flags: ids[(17 * i + 5) % ids.length], declaration: x,
  }));
  const {p, readOnly} = programTables([], types, []);
  readOnly(() => {
    for (const [i, t] of types.entries()) {
      const expected = hashFields([t.kind, t.element, t.count, t.flags, t.kind === 5n ? -1n : t.declaration]);
      assert.equal(call(p, BigInt(i)), expected);
    }
  });
} else if (name === "type_hash") {
  for (const [i, x] of ids.entries()) {
    const element = ids[(i * 13 + 19) % ids.length];
    const count = ids[(i * 17 + 7) % ids.length];
    const flags = ids[(i * 31 + 1) % ids.length];
    for (const kind of [x, 5n, 6n]) {
      const expected = hashFields([kind, element, count, flags, kind === 5n ? -1n : x]);
      assert.equal(call(kind, element, count, flags, x), expected);
    }
  }
} else if (name === "validation_c_identifier") {
  const {memory, a} = instance.exports;
  const bytes = Buffer.from(memory.buffer);
  const before = Buffer.alloc(bytes.length);
  assert(wasm.empty_channels);
  function check(input) {
    const data = Buffer.from(input, "latin1");
    const start = bytes.length - data.length;
    data.copy(bytes, start);
    bytes.copy(before);
    const expected = /^[A-Za-z_][A-Za-z0-9_]*$/.test(data.toString("latin1"));
    assert.equal(call(BigInt(start) | (BigInt(data.length) << 32n)), Number(expected));
    assert.equal(memory.buffer, bytes.buffer);
    assert(bytes.equals(before));
    assert.equal(a.value, 0);
  }
  for (const text of ["", "0", "9", "_", "do", "aa_0", "4_a", "a0b", "_".repeat(4097)]) check(text);
  for (let c = 0; c < 256; ++c) {
    check([c, 95]);
    check([65, 122, 57, 48, c]);
  }
} else if (name === "same_name") {
  const {p, bytes, readOnly} = programTables([], [], []);
  const n = 8193, length = 2 * n + 1024, base = bytes.length - length;
  const tokens = [
    // The same key can stand for different bytes in an inconsistent
    // table. Different positive keys can also have the same spelling.
    [1, 4, 17, 1], [2, 5, 17, 1], [1, 4, 18, 1], [1, 4, 0, 1],
    [1, 4, -1, 1], [1, 4, -2147483648, 1], [2, 5, 17, 255],
    [1, 4, 2147483647, 1], [1, 4, 17, 0], [1, 4, 0, 0],
    [0, 0, 0, 1], [length, length, 0, 1], [0, n, 0, 1], [n, 2 * n, 0, 1],
    [1, n + 1, 0, 1], [2 * n, length - 1, 0, 1], [2 * n + 1, length, 0, 1],
    // A bad span is harmless on the index and interned-key shortcuts.
    [-1, 0, 17, 1], [5, 4, 18, 1], [0, length + 1, 17, 1],
    [0, -2147483648, 0, 1], [2, 1, 17, 2], [0, 2147483647, 0, 0],
  ];
  const rows = base - tokens.length * 32 - 6;
  assert(rows > 4100 && wasm.empty_channels);
  bytes.writeUInt32LE(1173, p);
  bytes.writeUInt32LE(1213, p + 12);
  tableHeader(bytes, 1173, base, length);
  tableHeader(bytes, 1213, rows, tokens.length);
  bytes.fill(0x5b, rows, base);
  const text = bytes.subarray(base);
  for (let i = 0; i < n; i++) text[i] = Math.imul(i, 97) ^ (i >>> 4);
  text.copy(text, n, 0, n);
  text.fill(0xcf, 2 * n);
  tokens.forEach(([start, stop, key, kind], i) => {
    const row = rows + i * 32;
    bytes.writeInt32LE(start, row + 8);
    bytes.writeInt32LE(stop, row + 12);
    bytes.writeInt32LE(key, row + 16);
    bytes[row + 30] = kind;
  });
  const key = t => t && t[3] === 1 && t[2] > 0;
  const valid = t => !t || (t[0] >= 0 && t[0] <= t[1] && t[1] <= length);
  const spelling = t => t ? text.subarray(t[0], t[1]) : Buffer.alloc(0);
  const ids = [-(1n << 63n), -1n, ...tokens.map((_, i) => BigInt(i)),
               BigInt(tokens.length), 1n << 32n, (1n << 63n) - 1n];
  function compare(a, b) {
    const x = tokens[a], y = tokens[b];
    if (a === b) assert.equal(call(p, a, b), 1);
    else if (key(x) && key(y)) assert.equal(call(p, a, b), Number(x[2] === y[2]));
    else if (!valid(x) || !valid(y)) {
      assert.throws(() => call(p, a, b), /unreachable|unexpected import call/);
    } else {
      const expected = Number(spelling(x).equals(spelling(y)));
      assert.equal(call(p, a, b), expected);
    }
  }
  readOnly(() => {
    for (const a of ids) for (const b of ids) compare(a, b);
  });
  for (const at of [0, n >> 1, n - 1]) {
    text[n + at] ^= 0x80;
    readOnly(() => {
      compare(12n, 13n);
      compare(13n, 12n);
    });
    text[n + at] ^= 0x80;
  }
  // Keep the token table fixed. Relocate the text, append arbitrary
  // bytes and overwrite the old storage to expose a stale address.
  const defined = [];
  readOnly(() => {
    for (const a of ids) for (const b of ids) {
      const x = tokens[a], y = tokens[b];
      if (a === b || (key(x) && key(y)) || (valid(x) && valid(y))) {
        defined.push([a, b, call(p, a, b)]);
      }
    }
  });
  const moved = 4111, extra = 257;
  assert(moved + length + extra <= rows);
  text.copy(bytes, moved);
  bytes.fill(0x9d, moved + length, moved + length + extra);
  tableHeader(bytes, 1173, moved, length + extra);
  text.fill(0);
  readOnly(() => {
    for (const [a, b, result] of defined) assert.equal(call(p, a, b), result);
    // Token 19 previously extended one byte past the text. That call
    // trapped in the original matrix and now returns a defined false.
    assert.equal(call(p, 19n, 3n), 0);
  });
  console.log("same_name", defined.length, "defined comparisons preserved after text growth");
  tableHeader(bytes, 1213, bytes.length, 0);
  readOnly(() => assert.equal(call(p, 0n, 1n), 1));
  console.log("same_name", ids.length ** 2 + 7, "name comparisons");
} else if (["token_text", "token_text_ro", "token_is"].includes(name)) {
  const {p, bytes, readOnly} = programTables([], [], []);
  const tokens = [[0, 0], [1, 4], [4, 4], [0, 16385], [16385, 16385],
    [127, 256], [10000, 16385], [0, 16386], [1, 0], [-1, 1], [-1, -1],
    [0, -2147483648], [0, 2147483647], [-2147483648, -2147483648]];
  const end = bytes.length, base = end - 16385;
  const rows = base - tokens.length * 32 - 6;
  bytes.writeUInt32LE(1173, p);
  bytes.writeUInt32LE(1213, p + 12);
  tableHeader(bytes, 1173, base, end - base);
  tableHeader(bytes, 1213, rows, tokens.length);
  bytes.fill(0x5b, rows, base);
  for (let i = base; i < end; i++) bytes[i] = Math.imul(i, 97) ^ (i >>> 4);
  tokens.forEach(([start, stop], i) => {
    bytes.writeInt32LE(start, rows + 32 * i + 8);
    bytes.writeInt32LE(stop, rows + 32 * i + 12);
  });
  assert(wasm.empty_channels);
  const slice = (p, n) => BigInt(p) | (BigInt(n) << 32n);
  const compare = (id, ptr, n, expected) => {
    const before = Buffer.from(bytes.subarray(ptr, ptr + n));
    const equal = Number(expected.equals(before));
    assert.equal(call(p, id, slice(ptr, n)), equal);
    assert(bytes.subarray(ptr, ptr + n).equals(before));
  };
  readOnly(() => {
    for (const id of ids) {
      if (name === "token_is") {
        if (id < 0n || id >= BigInt(tokens.length)) {
          compare(id, end, 0, Buffer.alloc(0));
          compare(id, base, 1, Buffer.alloc(0));
          continue;
        }
        const [start, stop] = tokens[Number(id)];
        if (start < 0 || stop < start || stop > end - base) {
          assert.throws(() => call(p, id, slice(end, 0)), /unreachable|unexpected import call/);
          continue;
        }
        const expected = bytes.subarray(base + start, base + stop);
        const n = expected.length, q = rows - n - 7;
        compare(id, base + start, n, expected);
        compare(id, base, n, expected);
        compare(id, base, n === 0 ? 1 : n - 1, expected);
        const saved = Buffer.from(bytes.subarray(q, q + n));
        expected.copy(bytes, q);
        compare(id, q, n, expected);
        if (n) {
          for (const at of [0, n >> 1, n - 1]) {
            bytes[q + at] ^= 0x80;
            compare(id, q, n, expected);
            bytes[q + at] ^= 0x80;
          }
        }
        saved.copy(bytes, q);
        continue;
      }
      if (id < 0n || id >= BigInt(tokens.length)) {
        assert.equal(call(p, id) >> 32n, 0n);
        continue;
      }
      const [start, stop] = tokens[Number(id)];
      if (start < 0 || stop < start || stop > end - base) {
        assert.throws(() => call(p, id), /unreachable|unexpected import call/);
        continue;
      }
      const result = call(p, id);
      assert.equal(Number(result & 0xffffffffn), base + start);
      assert.equal(Number(result >> 32n), stop - start);
    }
  });
  tableHeader(bytes, 1213, end, 0);
  readOnly(() => {
    if (name === "token_is") compare(0n, end, 0, Buffer.alloc(0));
    else assert.equal(call(p, 0n) >> 32n, 0n);
  });
} else if (name === "expansion_query") {
  const tags = new Map([["has_default", 1n], ["same", 2n], ["holds_linear", 3n]]);
  const inputs = [Buffer.alloc(0), Buffer.alloc(513, 255), Buffer.from("SAME")];
  for (const word of tags.keys()) {
    const input = Buffer.from(word);
    inputs.push(input, Buffer.concat([input, Buffer.of(0)]));
    for (let j = 0; j < input.length; ++j) {
      const wrong = Buffer.from(input);
      wrong[j] ^= 0x80;
      inputs.push(input.subarray(0, j), wrong);
    }
  }
  // Place every token between nonzero bytes. The start and end are
  // offsets in Program.text, independent of the token and node indices.
  const text = [];
  const tokens = inputs.map(value => {
    text.push(0xfe);
    const start = text.length;
    text.push(...value);
    return {start, end: text.length};
  });
  tokens.push({start: -1, end: 0}, {start: 1, end: 0}, {start: 0, end: text.length + 1},
              {start: -2147483648, end: -2147483648});
  const ids = [-2147483648, -1, ...tokens.keys(), tokens.length, 2147483647];
  const nodes = [];
  for (const token of ids) {
    for (const [kind, first, aux] of [[17, 0, -1], [17, 2147483647, -2147483648],
                                      [18, 0, -1], [17, -1, -1], [17, 1, 0]]) {
      nodes.push({kind, first, aux, token});
    }
  }
  const {p, bytes, rows} = programTables([], [], []);
  rows(16, 1053, 64, nodes, [["kind", 16, 32], ["token", 20, 32], ["first", 24, 32], ["aux", 60, 32]]);
  rows(12, 1213, 32, tokens, [["start", 8, 32], ["end", 12, 32]]);
  rows(0, 1173, 1, text.map(value => ({value})), [["value", 0, 8]]);
  const frame = instance.exports.s.value;
  const start = bytes.readUInt32LE(1053);
  assert(wasm.empty_channels && wasm.scratch_bytes === 64);
  assert(frame >= 1300 && frame + 64 <= bytes.readUInt32LE(1173));
  const before = Buffer.from(bytes);
  let passed = 0, traps = 0;
  function expectTrap(id) {
    assert.throws(() => call(p, id), /unreachable|unexpected import call/);
    instance.exports.s.value = frame;
    ++traps;
  }
  for (const i of [-1n, -(1n << 63n)]) {
    assert.equal(call(p, i), 0n);
    assert.equal(instance.exports.s.value, frame);
    ++passed;
  }
  for (const [i, {kind, first, aux, token}] of nodes.entries()) {
    const reads = kind === 17 && first >= 0 && aux < 0 && token >= 0 && token < tokens.length;
    if (reads && token >= inputs.length) {
      expectTrap(BigInt(i));
      continue;
    }
    const result = reads ? tags.get(inputs[token].toString("latin1")) ?? 0n : 0n;
    assert.equal(call(p, BigInt(i)), result);
    assert.equal(instance.exports.s.value, frame);
    assert.equal(instance.exports.a.value, 0);
    const at = start + 64 * i;
    assert(bytes.subarray(frame, frame + 64).equals(before.subarray(at, at + 64)));
    ++passed;
  }
  for (const i of [BigInt(nodes.length), (1n << 63n) - 1n]) expectTrap(i);
  assert(bytes.subarray(0, frame).equals(before.subarray(0, frame)));
  assert(bytes.subarray(frame + 64).equals(before.subarray(frame + 64)));
  console.log(name, "passed", passed, "returns and", traps, "traps");
} else if (name === "source_blessed") {
  const {p, bytes, readOnly} = programTables([], [], []);
  const words = new Set(["physics", "gfx", "audio", "ui"]);
  const cases = [Buffer.alloc(0), Buffer.alloc(513, 255)];
  for (const word of words) {
    const input = Buffer.from(word);
    cases.push(input, Buffer.concat([input, Buffer.of(0)]));
    for (let j = 0; j < input.length; j++) {
      const wrong = Buffer.from(input);
      wrong[j] ^= 0x80;
      cases.push(input.subarray(0, j), wrong);
    }
  }
  const total = cases.reduce((n, value) => n + value.length + 1, 0);
  const base = bytes.length - total;
  let next = 0;
  const tokens = cases.map(value => {
    const start = ++next;
    value.copy(bytes, base + start);
    next += value.length;
    return [start, next];
  });
  tokens.push([-1, 0], [1, 0], [0, total + 1], [-2147483648, -2147483648]);
  const rows = base - tokens.length * 32 - 7;
  bytes.writeUInt32LE(1173, p);
  bytes.writeUInt32LE(1213, p + 12);
  tableHeader(bytes, 1173, base, total);
  tableHeader(bytes, 1213, rows, tokens.length);
  bytes.fill(0x5b, rows, base);
  tokens.forEach(([start, stop], i) => {
    bytes.writeInt32LE(start, rows + 32 * i + 8);
    bytes.writeInt32LE(stop, rows + 32 * i + 12);
  });
  assert(wasm.empty_channels);
  const outside = [-(1n << 63n), -1n, BigInt(tokens.length), (1n << 63n) - 1n];
  readOnly(() => {
    cases.forEach((value, i) => assert.equal(call(p, BigInt(i)), Number(words.has(value.toString("latin1")))));
    for (const id of outside) assert.equal(call(p, id), 0);
    for (let i = cases.length; i < tokens.length; ++i) {
      assert.throws(() => call(p, BigInt(i)), /unreachable|unexpected import call/);
    }
  });
  tableHeader(bytes, 1213, bytes.length, 0);
  readOnly(() => assert.equal(call(p, 0n), 0));
  console.log(name, "passed", cases.length + outside.length + 1, "calls and", tokens.length - cases.length, "invalid spans");
} else if (name === "cc_compiler_parallel_used") {
  const marker = Buffer.from("GP_COMPILER_PARALLEL_MARKER");
  assert.equal(marker.length, 27);
  const {s} = instance.exports;
  const frame = s.value;
  let checked = 0, traps = 0;
  function check(text, tokens, symbols, answer) {
    const {p, rows, readOnly} = programTables([], [], symbols.map(([token, flags]) => ({token, flags})));
    rows(0, 1201, 1, Array.from(text, value => ({value})), [["value", 0, 8]]);
    rows(12, 1241, 32, tokens.map(([start, end]) => ({start, end})), [["start", 8, 32], ["end", 12, 32]]);
    if (answer === null) {
      assert.throws(() => call(p), /unreachable|unexpected import call/);
      s.value = frame;
      traps++;
    } else {
      readOnly(() => assert.equal(call(p), Number(answer)));
      assert.equal(s.value, frame);
      checked++;
    }
  }
  check([], [], [], false);
  const global = [0, 2n];
  for (const token of [-1n, -(1n << 63n), 1n, 1n << 32n, (1n << 63n) - 1n]) {
    check(marker, [[0, 27]], [[token, 2n]], false);
  }
  for (const flags of [0n, 1n, 2n, 3n, 4n, -1n, 1n << 61n]) {
    check(marker, [[0, 27]], [[0, flags]], (flags & 2n) !== 0n);
  }
  // The skipped row must not decide how many bytes the next row compares.
  for (const end of [0, 1, 26, 27, 28]) {
    check(marker, [[0, end], [0, 27]], [[0, 0], [1, 2]], true);
  }
  const both = [[0, 27], [28, 55]];
  for (let i = 0; i < marker.length; i++) {
    const changed = Buffer.from(marker);
    changed[i] ^= 0x80;
    check(changed, [[0, 27]], [global], false);
    check(Buffer.concat([changed, Buffer.from([0]), marker]), both, [global, [1, 2]], true);
  }
  check(marker, [[0, 26]], [global], false);
  check(marker, [[0, 28]], [global], false);
  check(marker, [[-1, 26]], [[0, 0]], false);
  check(marker, both, [global, [1, 2]], true);
  check(marker, [[1, 28]], [global], null);
  check(marker, [[-1, 26]], [global], null);
  assert.equal(checked, 76);
  assert.equal(traps, 2);
} else if (name === "source_shader_stage" || name === "cc_parallel_range_name") {
  const {memory, a} = instance.exports;
  const bytes = Buffer.from(memory.buffer);
  const stages = name === "source_shader_stage";
  const names = stages ? ["vert", "frag", "comp"] :
    ["parse", "parse_spmd", "wasm", "opt_collect", "opt_body", "check", "life", "life_val", "cgen"];
  const dispatch = new Map(names.map(str => stages ? [str, 1] : ["gp_" + str + "_dispatch", "gp_" + str + "_range"]));
  const before = Buffer.from(bytes);
  let count = 0;
  function check(input, ptr = bytes.length - input.length) {
    const text = input.toString("latin1");
    const expected = dispatch.get(text) ?? (stages ? 0 : "");
    input.copy(bytes, ptr);
    const packed = BigInt(ptr) | (BigInt(input.length) << 32n);
    const actual = call(packed);
    if (stages) {
      assert.equal(actual, expected);
    } else {
      const base = Number(actual & 0xffffffffn), width = Number(actual >> 32n);
      assert.equal(width, expected.length);
      assert(base + width <= bytes.length);
      assert.equal(bytes.toString("latin1", base, base + width), expected);
    }
    assert.equal(a.value, 0);
    assert.equal(memory.buffer, bytes.buffer);
    assert(bytes.subarray(ptr, ptr + input.length).equals(input));
    before.copy(bytes, ptr, ptr, ptr + input.length);
    count++;
  }
  for (const word of dispatch.keys()) {
    const input = Buffer.from(word);
    check(input);
    // Include a read alias with the very literal being compared.
    const image = wasm.static_views.find(v => Buffer.from(v.bytes).equals(input));
    check(input, image.address);
    for (let j = 0; j < input.length; j++) {
      check(input.subarray(0, j));
      input[j] ^= 0x80;
      check(input);
      input[j] ^= 0x80;
    }
    check(Buffer.concat([input, Buffer.of(0)]));
  }
  check(Buffer.alloc(4097, 0xff));
  assert(bytes.equals(before));
  console.log(name, "passed", count, "runtime calls");
} else if (name === "same_bytes") {
  const {memory, a} = instance.exports;
  const bytes = Buffer.from(memory.buffer);
  const before = Buffer.alloc(bytes.length);
  const slice = (p, n) => BigInt(p) | (BigInt(n) << 32n);
  assert(wasm.empty_channels);
  let seed = 8093;
  function compare(p, n, q, m) {
    bytes.copy(before);
    const equal = before.subarray(p, p + n).equals(before.subarray(q, q + m));
    assert.equal(call(slice(p, n), slice(q, m)), Number(equal));
    assert.equal(memory.buffer, bytes.buffer);
    assert(bytes.equals(before));
    assert.equal(a.value, 0);
  }
  for (const n of [0, 1, 2, 3, 10, 11, 127, 128, 255, 256, 4097, 16385]) {
    const p = 131, q = bytes.length - n;
    assert(p + n < q);
    for (let i = 0; i < n; ++i) {
      seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
      bytes[p + i] = seed >>> 24;
    }
    bytes.copy(bytes, q, p, p + n);
    compare(p, n, q, n);
    compare(q, n, q, n);
    compare(p, n + 1, q, n);
    if (!n) continue;
    compare(q, n, p, n - 1);
    for (const j of new Set([0, n >> 1, n - 1])) {
      bytes[q + j] ^= 0x80;
      compare(p, n, q, n);
      bytes[q + j] ^= 0x80;
    }
    bytes.fill(0x5a, p, p + n + 1);
    compare(p, n, p + 1, n);
    bytes[p + n] = 0;
    compare(p + 1, n, p, n);
  }
} else if (name.startsWith("gp_")) {
  const bytes = Buffer.from(instance.exports.memory.buffer);
  const initial = Buffer.from(bytes);
  const view = n => (n << 32n) | 131n;
  const cases = {
    gp_native_available: () => assert.equal(call(), 0),
    gp_default_jobs: () => assert.equal(call(), 1n),
    gp_effective_jobs: n => {
      for (const request of [n, -n, n + 32n, ids[0], ids.at(-1)]) assert.equal(call(request), 1n);
    },
    gp_watch_daemon_check: () => assert.equal(call(), 0),
    gp_watch_output_matches: n => assert.equal(call(view(n)), 0),
    gp_watch_probe_events: n => {
      for (const setup of [0, 1]) assert.equal(call(view(n), setup), 0);
    },
    gp_daemon_client: n => {
      for (const mode of ids) assert.equal(call(mode, view(n), view(16n - n)), -1n);
    },
    gp_wtime_aot_emit: n => {
      for (const id of ids) assert.equal(call(id, ~id, n, view(n), view(0n), view(16n - n)), -1n);
    },
  };
  assert(Object.hasOwn(cases, name));
  for (let n = 0n; n <= (call.length ? 16n : 0n); n++) cases[name](n);
  assert.equal(instance.exports.memory.buffer, bytes.buffer);
  assert.deepEqual(bytes, initial);
} else if (["lex_digit", "cc_split_word", "cc_word_byte", "is_space"].includes(name)) {
  const oracle = {lex_digit: /[0-9]/, is_space: /[\t-\r ]/}[name] ?? /[A-Za-z0-9_]/;
  for (let c = 0; c < 256; c++) {
    assert.equal(call(c), Number(oracle.test(String.fromCharCode(c))), name + "(" + c + ")");
  }
} else if (["life_equal", "life_same_list", "life_dest_reached", "life_cls_global_ok"].includes(name)) {
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(memory.slice(0));
  const sample = [ids[0], -2n, -1n, 0n, 1n, 2n, ...ids.slice(-2)];
  for (const base of [131, memory.byteLength - 5048]) {
    const set = (offset, value) => {
      actual.writeBigInt64LE(value, base + offset);
      expected.writeBigInt64LE(value, base + offset);
    };
    actual.fill(0x5b, base, base + 5048);
    expected.fill(0x5b, base, base + 5048);
    if (name === "life_dest_reached") {
      for (const dest of ids) for (const reach of sample) {
        set(2792, dest);
        set(2800, reach);
        for (const place of [0n, dest, dest ^ 1n]) {
          assert.equal(call(base, place), place !== 0n && place === dest ? reach : -1n);
        }
      }
    } else if (name === "life_cls_global_ok") {
      for (const current of sample) for (const settled of sample) {
        set(1696, current);
        set(2456, settled);
        const refs = current ^ 1n;
        const live = settled ^ 2n;
        set(2440, refs);
        set(2448, live);
        for (const olderRefs of [refs, refs ^ 2n]) for (const olderLive of [live, live ^ 1n]) {
          set(2464, olderRefs);
          set(2472, olderLive);
          for (const dep of [current, settled, settled ^ 1n]) {
            const ok = dep === current ||
              (settled >= 0n && dep === settled && olderRefs === refs && olderLive === live);
            assert.equal(call(base, dep), Number(ok));
          }
        }
      }
    } else {
      for (const a of ids) for (const b of [a, a ^ 1n, a ^ (1n << 48n)]) {
        assert.equal(call(base, a, b), Number(a === b));
      }
    }
    assert.equal(instance.exports.memory.buffer, memory);
    if (wasm.empty_channels) assert.equal(instance.exports.a.value, 0);
    assert.deepEqual(actual, expected);
  }
} else if (["parse_kind", "cg_raw_value", "opt_bound_stopped"].includes(name)) {
  // The concrete byte offsets below come from the compiler record
  // declarations. They are intentionally independent of the receipt.
  const size = {parse_kind: 86, cg_raw_value: 361, opt_bound_stopped: 18}[name];
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(memory.slice(0));
  assert.equal(instance.exports.a.value, 0);
  for (const base of [131, memory.byteLength - size]) {
    actual.fill(0x5b, base, base + size);
    expected.fill(0x5b, base, base + size);
    if (name === "parse_kind") {
      for (let kind = 0; kind < 256; kind++) for (const half of [0, 1]) {
        actual[base + 32] = expected[base + 32] = kind;
        actual[base + 37] = expected[base + 37] = half;
        assert.equal(call(base), BigInt(half ? 40 : kind));
      }
    } else if (name === "cg_raw_value") {
      for (const stored of ids) {
        actual.writeBigInt64LE(stored, base + 289);
        expected.writeBigInt64LE(stored, base + 289);
        for (const node of [stored, stored ^ 1n, stored ^ (1n << 48n), -1n]) {
          assert.equal(call(base, node), Number(node >= 0n && node === stored));
        }
      }
    } else {
      for (const serial of [0, 1]) {
        actual[base + 17] = expected[base + 17] = serial;
        assert.equal(call(base), serial);
      }
    }
    assert.equal(instance.exports.memory.buffer, memory);
    assert.equal(instance.exports.a.value, 0);
    assert.deepEqual(actual, expected);
  }
} else if (name === "source_absolute" || name === "source_path_spelling") {
  assert.equal(instance.exports.a.value, 0);
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(actual);
  // Check spelling, with no platform-specific path normalization. Use
  // Latin-1 to give each byte exactly one code unit including NUL.
  const test = bytes => {
    const text = Buffer.from(bytes).toString("latin1");
    const rooted = /^[/\\]|^.:./s.test(text);
    const relative = /^\.{1,2}(?:[/\\]|$)/.test(text);
    const matches = rooted || (name === "source_path_spelling" && relative);
    for (const base of [131, memory.byteLength - bytes.length]) {
      actual.set(bytes, base);
      expected.set(bytes, base);
      const slice = (BigInt(bytes.length) << 32n) | BigInt(base);
      assert.equal(call(slice), Number(matches), name + "(" + bytes + ")");
    }
  };
  test([]);
  for (let i = 0; i < 256; i++) {
    for (const bytes of [[i], [46, i], [46, 46, i], [i, 58], [i, 58, 0], [46, i, 97, 98]]) {
      test(bytes);
    }
  }
  assert.equal(instance.exports.memory.buffer, memory);
  assert.equal(instance.exports.a.value, 0);
  assert.deepEqual(actual, expected);
} else if (Object.hasOwn(classifiers, name)) {
  for (const id of ids) assert.equal(call(id), Number(classifiers[name](id)), name + "(" + id + ")");
} else if (name === "check_min" || name === "check_max") {
  for (const id of ids) {
    // The upper query itself returns a signed i64, even for a u64.
    const signed = 2n <= id && id <= 5n;
    const unsigned = 6n <= id && id <= 9n;
    const bits = signed || unsigned ? 8n << ((id - 2n) % 4n) : 64n;
    const low = unsigned ? 0n : -(1n << (bits - 1n));
    const high = (1n << (unsigned && bits < 64n ? bits : bits - 1n)) - 1n;
    assert.equal(call(id), name === "check_min" ? low : high, name + "(" + id + ")");
  }
} else if (name === "check_constant_wrap") {
  // BigInt.asIntN/asUintN implement the width conversion independently of
  // the compiler's sequence of masks, shifts and sign tests.
  const values = new Set([0n, 1n, -1n, 0x55aa55aa55aa55aan]);
  for (const width of [8n, 16n, 32n, 64n]) for (const size of [width - 1n, width]) {
    const boundary = 1n << size;
    for (const delta of [-1n, 0n, 1n]) {
      values.add(boundary + delta);
      values.add(-boundary + delta);
    }
  }
  let seed = 0x74939c4aeff2635bn;
  for (let n = 0; n < 256; n++) {
    seed = BigInt.asIntN(64, seed * 6364136223846793005n + 1442695040888963407n);
    values.add(seed);
  }
  const widths = new Map([[2n, 8], [3n, 16], [4n, 32], [6n, 8], [7n, 16], [8n, 32]]);
  const types = [...Array.from({length: 17}, (_, i) => BigInt(i)), -1n, 0x100000002n,
                 -(1n << 63n), (1n << 63n) - 1n, (1n << 64n) + 2n];
  for (const id of types) for (const x of values) {
    const ty = BigInt.asIntN(64, id);
    const bits = widths.get(ty);
    const expected = !bits ? BigInt.asIntN(64, x)
      : ty < 6n ? BigInt.asIntN(bits, x) : BigInt.asUintN(bits, x);
    assert.equal(call(x, id), expected);
  }
  console.log(`${name} passed ${values.size * types.length} signed, unsigned and fallback conversions.`);
} else if (name === "check_integer_bits") {
  for (const id of ids) {
    const width = 2n <= id && id <= 9n ? 8n << ((id - 2n) % 4n) : 64n;
    assert.equal(call(id), width, name + "(" + id + ")");
  }
} else if (name === "cg_assignment_operator") {
  for (const id of ids) {
    let operator = id;
    if (26n <= id && id <= 30n) operator -= 5n;
    if (31n <= id && id <= 33n) operator += 18n;
    if (34n <= id && id <= 35n) operator -= 13n;
    if (45n <= id && id <= 46n) operator -= 2n;
    assert.equal(call(id), operator, name + "(" + id + ")");
  }
} else if (name === "opt_flip_cmp" || name === "cg_invert_comparison") {
  const flip = name === "opt_flip_cmp";
  const pairs = flip ? [[39, 40], [41, 42]] : [[19, 20], [37, 38], [39, 42], [40, 41]];
  const mapping = new Map(pairs.flatMap(([a, b]) => [[BigInt(a), BigInt(b)], [BigInt(b), BigInt(a)]]));
  for (const token of ids) {
    assert.equal(call(token), mapping.get(token) ?? (flip ? token : 0n), name + "(" + token + ")");
  }
} else if ((name === "read_i8" && wasm.record) || /^(read_[iuf]|u)(16|32|64)(le|be)$/.test(name)) {
  const helper = !name.startsWith("read_");
  const [, sign, bits, order] = /^(?:read_)?([iuf])(8|16|32|64)(le|be)?$/.exec(name);
  const width = Number(bits) / 8;
  const signed = sign === "i";
  const read = sign === "f" ? bitResults(call, width === 8, wasm.record) : call;
  const bytes = Uint8Array.of(0xff, 0x80, 0, 0x7f, 0x42, 0x33, 0x19, 0x99,
    0x48, 0x23, 0x97, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff);
  const view = new DataView(bytes.buffer);
  const get = "get" + (width === 8 ? "Big" : "") + (signed ? "Int" : "Uint") + bits;
  const offsets = [-(1n << 63n), -1n, ...Array.from({ length: bytes.length + 2 }, (_, i) => BigInt(i)),
    (1n << 32n) + 1n, (1n << 63n) - 1n];
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(actual);
  for (let size = 0; size <= bytes.length; ++size) {
    for (const [base, record] of [[1025, actual.length - 16], [actual.length - size, 257]]) {
      const slice = (BigInt(size) << 32n) | BigInt(base);
      for (const mem of [actual, expected]) {
        mem.set(bytes.subarray(0, size), base);
        if (wasm.record) mem.writeBigUInt64LE(slice, record);
      }
      for (const offset of offsets) {
        const ok = offset >= 0n && offset + BigInt(width) <= size;
        if (helper && !ok) continue; // These six functions require a complete field.
        const want = ok ? view[get](Number(offset), order === "le") : width === 8 ? 0n : 0;
        if (wasm.record) {
          actual.writeBigInt64LE(offset, record + 8);
          expected.writeBigInt64LE(ok ? offset + BigInt(width) : offset, record + 8);
        }
        const result = wasm.record ? read(record) : read(slice, offset);
        let [value, flag] = helper ? [result, 1] : result;
        // Wasm i32 and i64 cross the JS boundary as signed integers.
        if (!signed && width === 4) value >>>= 0;
        if (!signed && width === 8) value = BigInt.asUintN(64, value);
        const context = name + " at " + offset + ", length " + size;
        assert.deepEqual([value, flag], [want, Number(ok)], context);
        assert.equal(instance.exports.memory.buffer, memory);
        assert(actual.equals(expected), "memory mismatch for " + context);
      }
    }
  }
  if (sign === "f") {
    const patterns = width === 4
      ? [0, 0x80000000, 1, 0x7f800000, 0xff800000, 0x7fc01234, 0x7f801234, 0xff800123]
      : [0n, 0x8000000000000000n, 1n, 0x7ff0000000000000n, 0xfff0000000000000n,
        0x7ff8000000001234n, 0x7ff0000000001234n, 0xfff0000000000123n];
    const record = 257;
    const base = actual.length - width;
    const slice = (BigInt(width) << 32n) | BigInt(base);
    for (const raw of patterns) {
      for (const mem of [actual, expected]) {
        new DataView(mem.buffer, mem.byteOffset, mem.length)[get.replace("get", "set")](base, raw, order === "le");
        if (wasm.record) {
          mem.writeBigUInt64LE(slice, record);
          mem.writeBigInt64LE(mem === expected ? BigInt(width) : 0n, record + 8);
        }
      }
      const [value, flag] = wasm.record ? read(record) : read(slice, 0n);
      assert.equal(flag, 1);
      assert.equal(width === 4 ? value >>> 0 : BigInt.asUintN(64, value), raw);
      assert(actual.equals(expected));
    }
  }
} else if (sizeHelper) {
  const local = name === "wb_local_len";
  const before = Buffer.from(new Uint8Array(instance.exports.memory.buffer));
  const sp = instance.exports.p.value;
  for (const [[value], bytes] of lebVectors(name === "wb_s_width")) {
    const expected = local ? (value < 0n ? 2 : 1 + bytes.length) : bytes.length;
    assert.equal(call(value), BigInt(expected), name + " of " + value);
    assert.equal(instance.exports.p.value, sp);
  }
  assert(before.equals(Buffer.from(instance.exports.memory.buffer)));
} else if (["wb_name", "wb_section", "wb_counted_section_header", "wb_signature", "wb_import", "wb_export"].includes(name)) {
  const layouts = {
    wb_name: [10, [1]], wb_section: [11, [2]], wb_signature: [21, [1, 2]],
    wb_export: [21, [1]], wb_import: [31, [1, 2]], wb_counted_section_header: [21, []],
  };
  const [fixed, inputs] = layouts[name];
  assert.equal(wasm.spare_bytes, fixed);
  assert.deepEqual(wasm.spare_lengths ?? [], inputs);
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(actual);
  const sp = instance.exports.s.value;
  const limit = sp + wasm.scratch_bytes;
  const end = actual.length - 32;
  const lengths = [0, 1, 2, 63, 64, 126, 127, 128, 129, 255, 256, 16383, 16384, 16385, 65535, 65536, 65537];
  const indices = lebVectors(false);
  let checks = 0;
  for (let i = 0; i < 256; i++) {
    const prefix = [0, 1, 19, 257][i % 4];
    const a = inputs.length ? lengths[i % lengths.length] : 0;
    const b = inputs.length === 2 ? lengths[(i * 3 + 5) % lengths.length] : 0;
    const spare = fixed + a + b;
    // Alternate exact-fit payloads and source slices ending at the last
    // byte of memory. All source ranges are disjoint from scratch space.
    const [header, base, pool, src] = i % 2
      ? [257, end - prefix - spare, end, 1025]
      : [769, 2049, 196609, actual.length - a - b];
    assert(sp > 196625 && limit < end - prefix - spare);
    const dst = base + prefix;
    for (const mem of [actual, expected]) {
      mem.fill(0, header, header + 24);
      mem.writeUInt32LE(base, header);
      mem.writeUInt32LE(prefix, header + 4);
      mem.writeUInt32LE(pool, header + 8);
      mem.writeUInt32LE(dst, pool);
      mem.writeUInt32LE(base, pool + 8);
      mem.fill(0xa6, dst, dst + spare);
      for (let j = 0; j < prefix; j++) mem[base + j] = 17 + 53 * j;
      for (let j = 0; j < a + b; j++) mem[src + j] = 103 * j + (j >> 7) + i;
    }
    const slice = (pos, len) => (BigInt(len) << 32n) | BigInt(pos);
    const first = slice(src, a), second = slice(src + a, b);
    const kind = BigInt(i) - (i % 3 === 0 ? 1n << 63n : 0n);
    const [[index], encoded] = indices[i % indices.length];
    const field = (pos, len) => Buffer.concat([Buffer.from(lebBytes(BigInt(len))), expected.subarray(pos, pos + len)]);
    const x = field(src, a), y = field(src + a, b);
    const tag = Buffer.of(i);
    const tail = Buffer.from(encoded);
    // Check transitions where the length of the count changes the
    // length of the payload field, plus the highest admitted payload.
    const width = BigInt(tail.length);
    const payload = [0n, 128n - width - 1n, 128n - width, 16384n - width - 1n,
                     16384n - width, 2n ** 32n - 11n, 2n ** 63n - 1n, -1n][i % 8];
    const [args, parts] = {
      wb_counted_section_header: [[kind, index, payload], [tag, Buffer.from(lebBytes(payload + width)), tail]],
      wb_name: [[first], [x]],
      wb_section: [[kind, first], [tag, x]],
      wb_signature: [[first, second], [Buffer.of(0x60), x, y]],
      wb_import: [[first, second, index], [x, y, Buffer.of(0), tail]],
      wb_export: [[first, kind, index], [x, tag, tail]],
    }[name];
    const data = Buffer.concat(parts);
    assert(data.length <= spare);
    expected.set(data, dst);
    expected.writeUInt32LE(prefix + data.length, header + 4);
    expected.writeUInt32LE(dst + data.length, pool);
    for (let j = 0; j < data.length; j++) actual[dst + j] = data[j] ^ 255;
    actual.fill(0xa5, sp, limit);
    assert.equal(call(header, ...args), undefined);
    assert.equal(instance.exports.s.value, sp);
    assert.equal(instance.exports.a.value, 0);
    assert.equal(instance.exports.memory.buffer, memory);
    expected.set(actual.subarray(sp, limit), sp);
    assert(actual.equals(expected), `${name} prefix ${prefix} lengths ${a} and ${b}, index ${index}`);
    checks++;
  }
  console.log(name, checks, "memory comparisons");
} else if (["wb_raw", "cc_text", "driver_ansi"].includes(name)) {
  const ansi = name === "driver_ansi";
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(actual);
  const fixed = ansi ? 3 : 0;
  assert.equal(wasm.spare_bytes, fixed);
  assert.deepEqual(wasm.spare_lengths, [ansi ? 2 : 1]);
  const end = actual.length - 32;
  const middle = Math.floor(end / 2);
  assert(middle > 70000);
  let checks = 0;
  for (const prefix of [0, 1, 257]) {
    for (const len of [0, 1, 2, 3, 4, 7, 8, 15, 16, 47, 48, 49, 255, 256, 4095, 65535, 65536, 65537]) {
      // The first destination ends exactly at the allocator. The
      // second source ends at the very last byte of linear memory.
      const spare = fixed + len;
      const layouts = [[end - spare - prefix, end, 1025], [1025, middle, actual.length - len]];
      for (const color of ansi ? [0, 1] : [null]) for (const [base, pool, src] of layouts) {
        const header = 257;
        const dst = base + prefix;
        for (const mem of [actual, expected]) {
          mem.fill(0, header, header + 24);
          mem.writeUInt32LE(base, header);
          mem.writeUInt32LE(prefix, header + 4);
          mem.writeUInt32LE(pool, header + 8);
          mem.writeUInt32LE(dst, pool);
          mem.writeUInt32LE(base, pool + 8);
          for (let i = 0; i < prefix; i++) mem[base + i] = 17 + 53 * i;
          for (let i = 0; i < len; i++) mem[src + i] = 97 * i + (i >> 8);
        }
        let next = dst;
        if (color !== 0) {
          if (ansi) {
            expected[next++] = 27;
            expected[next++] = 91;
          }
          expected.copy(expected, next, src, src + len);
          next += len;
          if (ansi) expected[next++] = 109;
        }
        expected.writeUInt32LE(prefix + next - dst, header + 4);
        expected.writeUInt32LE(next, pool);
        for (let i = dst; i < next; i++) actual[i] = expected[i] ^ 255;
        const slice = (BigInt(len) << 32n) | BigInt(src);
        assert.equal(ansi ? call(header, color, slice) : call(header, slice), undefined);
        assert.equal(instance.exports.a.value, 0);
        assert.equal(instance.exports.memory.buffer, memory);
        assert(actual.equals(expected), `${name} length ${len} prefix ${prefix}`);
        checks++;
      }
    }
  }
  console.log(name, checks, "memory comparisons");
} else if (name === "wb_slice_s" || name === "wb_slice_u") {
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(actual);
  const base = actual.length - 173, cell = base - 21;
  const vectors = lebVectors(name === "wb_slice_s");
  const widths = new Map();
  let passed = 0, rejected = 0;
  assert.equal(instance.exports.a.value, 0);
  for (const [[value], encoded] of vectors) {
    widths.set(encoded.length, value);
    for (const [at, size] of [[0, 10], [1, 21], [13, 23], [7, 7 + encoded.length]]) {
      for (let i = cell - 8; i < base + 48; i++) actual[i] = expected[i] = (i * 37 + passed) & 255;
      actual.writeBigUInt64LE(BigInt(at), cell);
      expected.writeBigUInt64LE(BigInt(at + encoded.length), cell);
      expected.set(encoded, base + at);
      const slice = (BigInt(size) << 32n) | BigInt(base);
      assert.equal(call(slice, cell, value), undefined);
      assert.equal(instance.exports.memory.buffer, memory);
      assert.equal(instance.exports.a.value, 0);
      assert.deepEqual(actual.subarray(cell - 8, base + 48), expected.subarray(cell - 8, base + 48));
      passed++;
    }
  }
  assert(actual.equals(expected));
  // One byte short at each length. Earlier stores can have happened,
  // but no byte beyond the supplied slice may be touched.
  for (const [length, value] of widths) {
    const at = 5, size = at + length - 1;
    actual.fill(0x5c, base - 4, base + 32);
    actual.writeBigUInt64LE(BigInt(at), cell);
    const slice = (BigInt(size) << 32n) | BigInt(base);
    assert.throws(() => call(slice, cell, value), /unreachable|unexpected import call/);
    assert.equal(actual.readBigUInt64LE(cell), BigInt(size));
    assert.deepEqual(actual.subarray(base - 4, base + at), Buffer.alloc(4 + at, 0x5c));
    assert.deepEqual(actual.subarray(base + size, base + 32), Buffer.alloc(32 - size, 0x5c));
    rejected++;
  }
  console.log(name, passed, "writes and", rejected, "expected bounds traps");
} else if (name in wordOps || name in memarg || ["wa_op", "wb_u", "wb_s", "wb_signed_op", "wb_i32", "wb_i64", "wa_const", "wa_add", "cg_const_integer", "cg_scale_index", "wb_op", "wb_mem", "wb_pair", "wb_triplet", "wb_copy", "wb_fill", ...fixedWriters].includes(name)) {
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(actual);
  const literal = {wb_copy: [0xfc, 10, 0, 0], wb_fill: [0xfc, 11, 0]}[name];
  const integer = name === "wb_u" || name === "wb_s";
  const immediate = {wb_op: 11, wb_mem: 12}[name];
  const bits = {wb_i32: 32, wb_i64: 64}[name];
  const scale = name === "cg_scale_index";
  const field = name === "cg_const_integer" || scale;
  const binary = name === "wa_add" || scale;
  const address = name === "wa_const" || name === "wa_add" || field;
  const reserve = {wb_i32: 11, wb_i64: 11, wb_signed_op: 11, wa_const: 11, wa_add: 12, cg_const_integer: 11,
                   cg_scale_index: 12,
                   ws_ptr: 12, ws_count: 12, ws_len: 13, wa_op: 1, wa_truth: 2,
                   wa_load: 12, wa_store: 12, wc_load: 12, wc_store: 12,
                   ws_load: 31, ws_store: 31,
                   cg_allocator_body: 278, cg_float_wrap_body: 394, cg_header_publish_body: 407,
                   cg_prefix_mapping_body: 353, cg_resolver_body: 498};
  const width = literal?.length ?? immediate ?? reserve[name] ??
    (name in wordOps ? 1 : integer ? 10 : name === "wb_pair" ? 2 : 3);
  const vectors = [];
  if (name === "wa_op") {
    assert.equal(signature.globals[0].name, "cg_wide");
    const mapped = new Map();
    for (let i = 0; i < 11; i++) mapped.set(BigInt(0x45 + i), 0x50 + i);
    for (let i = 0; i < 18; i++) mapped.set(BigInt(0x67 + i), 0x79 + i);
    const values = Array.from({length: 256}, (_, i) => BigInt(i));
    values.push(-1n, -(1n << 63n), (1n << 63n) - 1n, 0x145n, -0x99n);
    for (const op of values) {
      const byte = Number(BigInt.asUintN(8, op));
      vectors.push([[op], [byte], 0], [[op], [mapped.get(op) ?? byte], 1]);
    }
  } else if (name === "wc_load" || name === "wc_store") {
    assert.equal(signature.globals[0].name, "cg_wide");
    for (const wide of [0, 1]) {
      const stride = wide ? 8n : 4n;
      const limit = wide ? 1n << 60n : 1n << 30n;
      const indices = [0n, 1n, 5n, limit - 1n];
      for (let offset = 128n; offset < limit * stride; offset *= 128n) {
        indices.push(offset / stride - 1n, offset / stride);
      }
      for (const word of indices) {
        vectors.push([[word], [...memarg[name][wide], ...lebBytes(word * stride)], wide]);
      }
    }
  } else if (name in memarg) {
    assert.equal(signature.globals[0].name, "cg_wide");
    for (const [args, encoded] of lebVectors(false)) {
      for (const bit of [0, 1]) vectors.push([args, [...memarg[name][bit], ...encoded], bit]);
    }
  } else if (fixedWriters.includes(name)) {
    if (name === "cg_float_wrap_body") {
      assert.equal(signature.globals, undefined);
      vectors.push([[], fixedWriter(name, false)]);
    } else {
      assert.equal(signature.globals[0].name, "cg_wide");
      for (const bit of [0, 1]) vectors.push([[], fixedWriter(name, Boolean(bit)), bit]);
    }
  } else if (name in wordOps) {
    assert.equal(signature.globals[0].name, "cg_wide");
    for (const bit of [0, 1]) vectors.push([[], wordOps[name][bit], bit]);
  } else if (bits || address) {
    assert.equal(wasm.scratch_bytes, 56);
    if (field) {
      assert.equal(signature.projected.observed[0].offset, 5);
      assert.equal(signature.emission.code, 2);
    }
    if (address && name !== "cg_const_integer") assert.equal(signature.globals[0].name, "cg_wide");
    const words = new Set(lebVectors(true).map(([[v]]) => v));
    // Include both directions of the i32 sign change and wrap, with
    // high bits that disagree with the sign of the retained value.
    for (const edge of [1n << 31n, 1n << 32n, -(1n << 31n), -(1n << 32n)]) {
      for (const delta of [-65n, -64n, -1n, 0n, 1n, 63n, 64n]) words.add(edge + delta);
    }
    const exponents = new Map(Array.from({length: 8}, (_, i) => [2n << BigInt(i), i + 1]));
    if (scale) {
      for (const stride of [...exponents.keys(), 512n]) {
        for (const delta of [-1n, 0n, 1n, 1n << 32n]) words.add(stride + delta);
      }
    }
    for (const size of address ? [32, 64] : [bits]) {
      const lengths = new Set();
      for (const value of words) {
        const expected = BigInt.asIntN(size, value);
        const immediate = lebBytes(expected, true);
        lengths.add(immediate.length);
        const bytes = [size === 32 ? 0x41 : 0x42, ...immediate];
        if (name === "wa_add") {
          if (value === 0n) bytes.length = 0;
          else bytes.push(size === 32 ? 0x6a : 0x7c);
        } else if (scale) {
          if (value === 1n) bytes.length = 0;
          else if (exponents.has(value)) bytes.splice(1, immediate.length, exponents.get(value), size === 32 ? 0x74 : 0x86);
          else bytes.push(size === 32 ? 0x6c : 0x7e);
        }
        vectors.push([[value], bytes, address ? Number(size === 64) : undefined]);
      }
      assert.equal(lengths.size, size === 32 ? 5 : 10);
    }
  } else if (name === "wb_signed_op") {
    let i = 0;
    for (const [[value], encoded] of lebVectors(true)) {
      const op = (i++ * 151 + 37) & 255;
      const groups = encoded.length === 1 ? [encoded[0] | 128, value < 0n ? 127 : 0] : encoded;
      vectors.push([[op, value], [op, ...groups]]);
    }
  } else if (integer) {
    vectors.push(...lebVectors(name === "wb_s"));
  } else if (immediate) {
    // Vary the high bits independently of the two encoded fields.
    let i = 0;
    for (const [[value], encoded] of lebVectors(false)) {
      const tag = (i++ * 151 + 37) & 255;
      const alignment = (tag ^ 0x55) & 127;
      const op = BigInt(tag) - (1n << 48n);
      const align = BigInt(alignment) + 128n + (1n << 55n);
      if (name === "wb_op") vectors.push([[op, value], [tag, ...encoded]]);
      else vectors.push([[op, align, value], [tag, alignment, ...encoded]]);
    }
  } else if (literal) {
    vectors.push([[], literal]);
  } else {
    // Each position takes all 256 byte values with distinct neighbors.
    for (let i = 0; i < 256; i++) {
      const payload = [i, i ^ 0xff, (i * 13 + 19) & 255].slice(0, width);
      vectors.push([payload, payload]);
    }
  }
  assert.equal(wasm.spare_bytes, width);
  const sp = instance.exports.s?.value ?? 0;
  const limit = sp + (wasm.scratch_bytes ?? 0);
  const end = actual.length - 32;
  assert((!wasm.scratch_bytes || sp > 8208) && limit <= end - 512);
  if (name === "wb_copy") {
    const {address, bytes} = wasm.static_data;
    assert.deepEqual(bytes, literal);
    assert.deepEqual([...actual.subarray(address, address + width)], literal);
  }
  let checks = 0;
  for (const len of [0, 1, 19, 257]) {
    for (const [header, base, pool] of [[257, end - len - width, end], [end, 1025, 8192]]) {
      for (const mem of [actual, expected]) {
        mem.fill(0, header, header + 24);
        mem.writeUInt32LE(base, header);
        mem.writeUInt32LE(pool, header + 8);
        mem.writeUInt32LE(base, pool + 8);
        for (let i = 0; i < len; i++) mem[base + i] = 17 + 53 * i;
      }
      // The record is deliberately unaligned. Check all 361 bytes,
      // including canaries around the only pointer the call may read.
      const owner = header === 257 ? 4099 : 6003;
      if (field) {
        for (const mem of [actual, expected]) {
          mem.fill(0x5c, owner, owner + 361);
          mem.writeUInt32LE(header, owner + 5);
        }
      }
      for (const [args, payload, bit] of vectors) {
        if (bit !== undefined && name !== "cg_const_integer") {
          const {address} = signature.globals[0];
          actual[address] = expected[address] = bit;
        }
        const guard = base + len;
        actual.writeUInt32LE(len, header + 4);
        actual.writeUInt32LE(guard, pool);
        expected.writeUInt32LE(len + payload.length, header + 4);
        expected.writeUInt32LE(guard + payload.length, pool);
        expected.set(payload, guard);
        actual.set(payload.map(x => x ^ 0xff), guard);
        actual.fill(0xa5, sp, limit);
        if (name === "cg_const_integer") {
          const narrow = [0x7dn, 0x7fn, 0n, -1n, 0x10000007en, 0x17en];
          const type = bit ? 0x7en : narrow[checks % narrow.length];
          assert.equal(call(owner, type, ...args), undefined);
        } else assert.equal(call(field ? owner : header, ...args), undefined);
        if (wasm.scratch_bytes) assert.equal(instance.exports.s.value, sp);
        assert.equal(instance.exports.a.value, 0);
        assert.equal(instance.exports.memory.buffer, memory);
        if ((bits || address) && payload.length > (binary ? 3 : 2)) {
          // A nested signed writer cannot reuse the live pair frame.
          assert.deepEqual(actual.subarray(sp, sp + 8), Buffer.alloc(8, 0xa5));
        }
        // Only the reserved scratch region may contain arbitrary bytes.
        expected.set(actual.subarray(sp, limit), sp);
        assert(actual.equals(expected), `${name} payload ${payload} at length ${len}`);
        if (name === "ws_count" || name === "ws_len") {
          checkSliceCount(name, bit, actual.subarray(guard, actual.readUInt32LE(pool)));
        }
        if (bits || address) {
          const size = bits ?? (bit ? 64 : 32);
          const instruction = actual.subarray(guard, actual.readUInt32LE(pool));
          const start = binary ? (1n << BigInt(size - 1)) - 3n : 0n;
          const stack = binary ? [size === 32 ? 0x41 : 0x42, ...lebBytes(start, true)] : [];
          const result = scale ? start * args[0] : start + args[0];
          assert.equal(runConstant(size, [...stack, ...instruction]), BigInt.asIntN(size, result));
        }
        checks++;
      }
    }
  }
  console.log(name, checks, "memory comparisons");
} else if (name.startsWith("write_") || name === "wb_byte" || name === "cache_put_i32" || /^cache_put_u(8|32|64)$/.test(name)) {
  const byteMask = name === "wb_byte" || name === "cache_put_u8";
  const [, kind, bits, order] = byteMask ? [name, "i", "8", "le"] :
    name === "cache_put_i32" ? [name, "i", "32", "le"] :
    name.startsWith("cache_put_u") ? [name, "u", name.slice(-2), "le"] :
    /^write_([iuf])(8|16|32|64)(le|be)?$/.exec(name);
  const inputBits = byteMask ? 64 : Number(bits);
  const width = Number(bits) / 8;
  const write = kind === "f" ? bitInputs(call, width === 8) : call;
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(actual);
  const view = new DataView(expected.buffer, expected.byteOffset, expected.length);
  const set = "set" + (width === 8 ? "Big" : "") + "Uint" + bits;
  assert.equal(wasm.spare_bytes, width);
  assert.equal(instance.exports.a.value, 0);
  const patterns = new Set([0n, -1n, 1n, 0x0102030405060708n, 0xff800123n, 0x7f800123n,
    0x7fc01234n, 0x7ff0000000000123n, 0xfff0000000000123n, 0x7ff8000000000123n]);
  for (let i = 0n; i < BigInt(inputBits); i++) {
    patterns.add(1n << i);
    patterns.add(~(1n << i));
  }
  if (width === 1) for (let i = 0n; i < 256n; i++) {
    patterns.add(i);
    if (byteMask) patterns.add(0xfedcba9876543200n | i);
  }
  const payloads = new Set([...patterns].map(x => BigInt.asUintN(inputBits, x)));
  for (const len of [0, 1, 19, 257]) {
    const end = actual.length - 32;
    // Include unaligned records and an exactly full arena after the push.
    for (const [header, base, pool] of [[257, end - len - width, end], [end, 1025, 8192]]) {
      for (const mem of [actual, expected]) {
        mem.fill(0, header, header + 24);
        mem.writeUInt32LE(base, header);
        mem.writeUInt32LE(pool, header + 8);
        mem.writeUInt32LE(base, pool + 8);
        for (let i = 0; i < len; i++) mem[base + i] = 17 + 53 * i;
      }
      for (const raw of payloads) {
        actual.writeUInt32LE(len, header + 4);
        actual.writeUInt32LE(base + len, pool);
        expected.writeUInt32LE(len + width, header + 4);
        expected.writeUInt32LE(base + len + width, pool);
        view[set](base + len, width === 8 ? raw : Number(BigInt.asUintN(Number(bits), raw)), order === "le");
        for (let i = base + len; i < base + len + width; i++) actual[i] = expected[i] ^ 255;
        const value = kind === "i" ? BigInt.asIntN(inputBits, raw) : raw;
        assert.equal(write(header, inputBits === 64 || name === "cache_put_i32" ? value : Number(value)), undefined);
        assert.equal(instance.exports.memory.buffer, memory);
        assert.equal(instance.exports.a.value, 0);
        assert(actual.equals(expected), `${name} payload ${raw} at length ${len}`);
      }
    }
  }
  console.log(name, payloads.size * 8, "memory comparisons");
} else if (name === "read_i8") {
  const mem = new Uint8Array(instance.exports.memory.buffer);
  const base = mem.length - 256;
  for (let i = 0; i < 256; i++) mem[base + i] = i;
  const slice = (256n << 32n) | BigInt(base);
  for (let i = 0; i < 256; i++) {
    assert.deepEqual(call(slice, BigInt(i)), [i < 128 ? i : i - 256, 1]);
  }
  for (const i of [-1n, -(1n << 63n), 256n, (1n << 63n) - 1n]) {
    assert.deepEqual(call(slice, i), [0, 0]);
  }
} else if (name === "reader") {
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(actual);
  for (const len of [0, 1, 7, 16, 1024]) {
    for (const [data, dest] of [[actual.length - len, 257], [1025, actual.length - 16]]) {
      for (const mem of [actual, expected]) {
        mem.fill(0x5a, data, data + len);
        mem.fill(0xff, dest, dest + 16);
      }
      const slice = (BigInt(len) << 32n) | BigInt(data);
      if (wasm.result_abi === "indirect") {
        assert.equal(call(slice, dest), dest);
        expected.writeBigUInt64LE(slice, dest);
        expected.writeBigUInt64LE(0n, dest + 8);
      } else {
        assert.equal(wasm.result_abi, "direct");
        assert.deepEqual(call(slice), [slice, 0n]);
      }
      assert.equal(instance.exports.memory.buffer, memory);
      assert(actual.equals(expected));
    }
  }
} else if (["skip", "read_bytes", "read_name", "subreader"].includes(name)) {
  const { bytes, offsets } = JSON.parse(readFileSync(0, "utf8"));
  const cases = offsets.map(BigInt);
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(actual);
  for (let len = 0; len <= bytes.length; len++) {
    const placements = wasm.record
      ? [[257, actual.length - len], [actual.length - 16, 1025]]
      : [[null, 0], [null, 1025], [null, actual.length - len]];
    for (const [record, data] of placements) {
      const slice = (BigInt(len) << 32n) | BigInt(data);
      for (const mem of [actual, expected]) {
        mem.set(bytes.slice(0, len), data);
        if (wasm.record) mem.writeBigUInt64LE(slice, record);
      }
      for (const at of cases) for (const size of cases) {
        const ok = at >= 0n && size >= 0n && at + size <= len;
        let returned = ok ? size : 0n;
        if (ok && name === "read_name") {
          const zero = bytes.indexOf(0, Number(at));
          if (zero !== -1 && BigInt(zero) < at + size) returned = BigInt(zero) - at;
        }
        const want = ok ? (returned << 32n) | (BigInt(data) + at) : BigInt(data);
        if (wasm.record) {
          actual.writeBigInt64LE(at, record + 8);
          expected.writeBigInt64LE(ok ? at + size : at, record + 8);
        }
        if (name === "subreader") {
          const dest = 513;
          const sp = instance.exports.s.value;
          const limit = sp + wasm.scratch_bytes;
          assert(sp > 1025 + bytes.length && limit <= actual.length - Math.max(16, len));
          actual.fill(0xff, dest, dest + 16);
          actual.fill(0xa5, sp, limit);
          expected.writeBigUInt64LE(want, dest);
          expected.writeBigInt64LE(0n, dest + 8);
          assert.deepEqual(call(record, size, dest), [dest, Number(ok)]);
          assert.equal(instance.exports.s.value, sp);
          // The only unspecified bytes in this postcondition are scratch.
          expected.set(actual.subarray(sp, limit), sp);
        } else {
          const answer = wasm.record ? call(record, size) : call(slice, at, size);
          assert.deepEqual(answer, name === "skip" ? Number(ok) : [want, Number(ok)],
            `${name} at ${at} size ${size} in ${len}`);
        }
        assert.equal(instance.exports.memory.buffer, memory);
        assert(actual.equals(expected), `memory mismatch at ${at} size ${size} in ${len}`);
      }
    }
  }
  if (name === "read_name") {
    // Exercise a long-running loop with the field ending at the last
    // accessible byte. Its cursor consumes even the padding after NUL.
    const length = 4097, base = actual.length - length, record = 513;
    const slice = (BigInt(length) << 32n) | BigInt(base);
    for (const beforeZero of [length, length - 1, 257, 0]) {
      for (const mem of [actual, expected]) {
        mem.fill(255, base);
        if (beforeZero < length) mem[base + beforeZero] = 0;
        if (wasm.record) mem.writeBigUInt64LE(slice, record);
      }
      if (wasm.record) {
        actual.writeBigInt64LE(0n, record + 8);
        expected.writeBigInt64LE(BigInt(length), record + 8);
      }
      const answer = wasm.record ? call(record, BigInt(length)) : call(slice, 0n, BigInt(length));
      assert.deepEqual(answer, [(BigInt(beforeZero) << 32n) | BigInt(base), 1]);
      assert(actual.equals(expected));
    }
  }
} else if (name === "optional_advance") {
  const { advance, rewind, include_flag, pack_flags } = instance.exports;
  const max = (1n << 63n) - 1n, min = -1n - max;
  const words = [min, min + 1n, -5n, -1n, 0n, 1n, 2n, 7n, max - 1n, max];
  let overflow = 0;
  for (const x of words) for (const y of words) {
    const sum = BigInt.asIntN(64, x + y), diff = BigInt.asIntN(64, x - y);
    overflow += Number(x + y !== sum) + Number(x - y !== diff);
    assert.equal(advance(x, y), sum);
    assert.equal(rewind(x, y), diff);
    assert.equal(include_flag(x, y), x | y);
    assert.equal(call(x, y, 0), x);
    assert.equal(call(x, y, 1), sum);
  }
  for (let i = 0; i < 8; ++i) {
    assert.equal(pack_flags(i & 1, (i >> 1) & 1, i >> 2), BigInt(i));
  }
  assert(overflow > 0);
  console.log("508 local updates including", overflow, "wrapping sums or differences");
} else if (name === "advance") {
  const { bytes, offsets } = JSON.parse(readFileSync(0, "utf8"));
  const cases = offsets.map(BigInt);
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(actual);
  for (let len = 0; len <= bytes.length; len++) {
    for (const [record, data] of [[257, actual.length - len], [actual.length - 16, 1025]]) {
      for (const mem of [actual, expected]) {
        mem.set(bytes.slice(0, len), data);
        mem.writeBigUInt64LE((BigInt(len) << 32n) | BigInt(data), record);
      }
      for (const pos of cases) for (const size of cases) for (const ok of [0, 1]) {
        if (ok && (pos < 0n || size < 0n || pos + size > len)) continue;
        actual.writeBigInt64LE(pos, record + 8);
        expected.writeBigInt64LE(ok ? pos + size : pos, record + 8);
        assert.equal(call(record, ok, size), ok);
        assert.equal(instance.exports.memory.buffer, memory);
        assert(actual.equals(expected), `advance mismatch at ${pos} size ${size} flag ${ok}`);
      }
    }
  }
} else if (name === "read_u8" && wasm.record) {
  const { bytes, offsets } = JSON.parse(readFileSync(0, "utf8"));
  const memory = instance.exports.memory.buffer;
  const actual = Buffer.from(memory);
  const expected = Buffer.from(actual);
  for (let size = 0; size <= bytes.length; ++size) {
    for (const [record, data] of [[257, actual.length - size], [actual.length - 16, 1025]]) {
      for (const mem of [actual, expected]) {
        mem.set(bytes.slice(0, size), data);
        mem.writeBigUInt64LE((BigInt(size) << 32n) | BigInt(data), record);
      }
      for (const offset of offsets.map(BigInt)) {
        actual.writeBigInt64LE(offset, record + 8);
        const ok = offset >= 0n && offset < size;
        const want = ok ? [bytes[Number(offset)], 1] : [0, 0];
        expected.writeBigInt64LE(ok ? offset + 1n : offset, record + 8);
        assert.deepEqual(call(record), want);
        assert.equal(instance.exports.memory.buffer, memory);
        assert(actual.equals(expected), `memory mismatch at record ${record}, offset ${offset}`);
      }
    }
  }
} else if (name === "read_u8") {
  const { bytes, offsets } = JSON.parse(readFileSync(0, "utf8"));
  const mem = new Uint8Array(instance.exports.memory.buffer);
  const output = [];
  for (let size = 0; size <= bytes.length; ++size) {
    for (const address of [0, 1025, mem.length - size]) {
      // The final placement makes an access at size trap in the engine.
      mem.set(bytes.slice(0, size), address);
      const slice = (BigInt(size) << 32n) | BigInt(address);
      for (const offset of offsets.map(BigInt)) {
        const answer = call(slice, offset);
        const expected = offset >= 0n && offset < size ? [bytes[Number(offset)], 1] : [0, 0];
        assert.deepEqual(answer, expected, `read_u8 at ${address} size ${size} offset ${offset}`);
        if (address === 0) output.push(...answer);
      }
    }
  }
  process.stdout.write(Buffer.from(output));
} else {
  assert.equal(name, "range_ok");
  const values = JSON.parse(readFileSync(0, "utf8")).map(BigInt);
  let result = "";
  for (let n = 0n; n <= 16n; ++n) {
    for (const a of values) for (const b of values) {
      const first = call(n << 32n, a, b);
      assert.equal(first, call((n << 32n) | 1024n, a, b));
      result += first;
    }
  }
  process.stdout.write(result);
}
