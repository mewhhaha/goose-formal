// Run functions that are read one statement at a time against the same updates
// in JavaScript. The receipt says where fields, rows and free rows are, and
// every other byte of the page has to stay the same.
import assert from "node:assert/strict";

class Fault extends Error {}
function at(rows, i) {
  if (i < 0n || i >= BigInt(rows.length)) throw new Fault();
  return rows[Number(i)];
}
// Remove every row of the listed arrays, or of all arrays, and set the listed scalars.
function reset(record, values = {}) {
  for (const [name, old] of Object.entries(record)) if (Array.isArray(old)) record[name] = [];
  for (const name of Object.keys(values)) assert(name in record, name);
  Object.assign(record, values);
}
const word = x => BigInt.asIntN(32, x);
// A checked conversion to 32 bits, which stops when the number does not fit.
function narrow(x) { if (word(x) !== x) throw new Fault(); return x; }
// The number of an entry, which is added when it has none.
function intern(numbers, entries, id) {
  const known = at(numbers, id);
  if (known >= 0n) return known;
  const next = BigInt(entries.length);
  numbers[Number(id)] = next;
  entries.push(narrow(id));
  return next;
}
// The optimized code does not check 64-bit sums.
const word64 = x => BigInt.asIntN(64, x);
const next = x => word64(x + 1n);
// Reuse the row behind the used ones, or add one.
function put(rows, used, row) {
  if (used < BigInt(rows.length)) { at(rows, used); rows[Number(used)] = row; }
  else rows.push(row);
}
// Declared in selfhost/model.goose.
const TY_ARRAY = 5n, TY_STRUCT = 8n, TY_ENUM = 9n;
const first = (rows, id) => id >= 0n && id < BigInt(rows.length) ? rows[Number(id)] : 2147483647n;
const WCHK_TY_TUPLE = 6n, WCHK_TY_NOMINAL = 8n;
const TY_BOOL = 2n, TY_INT = 3n, TY_FLOAT = 4n, TF_UNSIGNED = 1n, F_BOUND_TYPE = 1n << 28n;
const N_INTEGER = 12n, N_FLOAT = 13n, N_BOOL = 15n, N_UNARY = 18n, T_MINUS = 22n;
const kind = (p, id) => id < 0n || id >= BigInt(p.types.length) ? 0n : p.types[Number(id)].kind;
// `(1 << n) - 1` with the shift count and the overflow of the machine.
const mask = n => BigInt.asIntN(64, (1n << (n & 63n)) - 1n);
const UPDATES = {
  // The functions of examples/step_rows.
  exchange([b, v], i) { b.count = at(b.rows, i).key; b.rows[Number(i)] = {...v}; },
  restart([b], i, key) {
    if (at(b.flags, i)) return;
    at(b.rows, i);
    b.rows[Number(i)] = {key, small: 0n, on: 1n};
    b.flags[Number(i)] = 1n;
  },
  hand_over([b], i) {
    const old = {...at(b.rows, i)};
    Object.assign(b.rows[Number(i)], {key: b.last, on: 0n});
    b.count = old.key;
    if (old.on) b.last = old.key;
  },
  opt_snap_discard([bs], id) {
    if (id < 0n) return;
    const {sg0, sn0, sa0, sm0, se0} = at(bs.snaps, id);
    bs.snap_depth = word64(bs.snap_depth - 1n);
    Object.assign(bs, {sglen: sg0, snlen: sn0, salen: sa0, smlen: sm0, selen: se0});
    if (bs.snap_depth === 0n) Object.assign(bs, {mut_slen: 0n, mut_flen: 0n});
  },
  coro_reset([c]) { reset(c); },
  cc_scratch_reset([s]) { reset(s); },
  life_isl_clear_dec_tables([module]) { reset(module); },
  cg_ws_clear_pending([module]) {
    reset(module, {cg_ws_pend_active: 0n, cg_ws_pend_is_aot: 0n, cg_ws_pend_same_layout: 0n, cg_ws_pend_sid: -1n, cg_ws_pend_payload_len: 0n});
  },
  watch_chk_clear_syn_cache([module]) { reset(module); },
  driver_stats_clear([module]) { reset(module, {ws_stats_valid: 0n, ws_stats_functions: 0n}); },
  cg_watch_wasm_clear([module]) {
    reset(module, {watch_wasm_valid: 0n, watch_wasm_mod_h0: 0n, watch_wasm_mod_h1: 0n, watch_wasm_live_bytes: 0n});
  },
  opt_ws_clear([module]) {
    reset(module, {opt_ws_recording: 0n, opt_ws_valid: 0n, opt_ws_can_flip: 0n, opt_ws_is_pre: 0n, opt_ws_decls: 0n});
  },
  life_watch_fp_clear([module]) {
    reset(module, {watch_lfp_gen: -1n, watch_lfp_env0: 0n, watch_lfp_env1: 0n,
                   watch_lisl_fp_gen: -1n, watch_lisl_fp_env0: 0n, watch_lisl_fp_env1: 0n});
  },
  watch_chk_note_call([module], sym, tok) {
    if (!module.watch_chk_rec_active || !module.watch_chk_rec_frames.length || sym < 0n) return;
    module.watch_chk_rec_calls.push({sym: word(sym), tok: word(tok)});
  },
  check_defer_pointee([p, c], type_id, token) {
    if (type_id < 0n || c.type_build_depth === 0n) return;
    const {kind} = at(p.types, type_id);
    if ([TY_STRUCT, TY_ENUM, TY_ARRAY].includes(kind)) c.pointees.push({type_id, token, chain: c.type_chain});
  },
  check_push_type_chain([c], declaration) {
    c.integer_work.push({value: declaration, next: c.type_chain});
    c.type_chain = BigInt(c.integer_work.length) - 1n;
  },
  check_note_literal_use([c], symbol, type_id) {
    if (!c.literal_uses.some(x => x.symbol === symbol && x.type_id === type_id)) c.literal_uses.push({symbol, type_id});
  },
  watch_set_last_probe_sid([module], source_id) {
    if (module.watch_probes.length) module.watch_probes.at(-1).source_id = word(source_id);
  },
  wchk_mapped_type([module], store_tid) {
    return store_tid < 0n ? -1n : at(module.watch_chk_type_map, store_tid);
  },
  watch_syntax_slot([module, p], id) {
    if (id < 0n) return -1n;
    const {token} = at(p.nodes, id);
    if (token < 0n) return -1n;
    const {source} = at(p.tokens, token), known = module.watch_source_modules;
    if (source >= BigInt(known.length)) return -1n;
    const index = at(known, source);
    if (index < 0n) return -1n;
    const {root, node_count, nodes} = at(module.watch_modules, index);
    const offset = word64(id - word64(at(p.sources, source).root - root));
    return offset < 0n || offset >= node_count ? -1n : word64(nodes + offset);
  },
  wchk_ty_rec_eq([{watch_chk_tuple_elems: elements}, a, b], extra) {
    if (["kind", "a", "b", "c", "d", "e"].some(x => a[x] !== b[x])) return 0;
    if (a.kind !== WCHK_TY_TUPLE && a.kind !== WCHK_TY_NOMINAL) return +(a.first === b.first && a.count === b.count);
    if (a.count !== b.count || BigInt(extra.length) !== a.count) return 0;
    return +extra.every((x, i) => at(elements, a.first + BigInt(i)) === x);
  },
  cc_split_mark_fn([st], nid) {
    if (!at(st.fn_seen, nid)) { st.fn_seen[Number(nid)] = 1n; st.fns.push(narrow(nid)); }
  },
  cc_split_mark_glob([p, st], sid) {
    const mark = id => { st.glob_seen[Number(id)] = 1n; st.globs.push(narrow(id)); };
    if (at(st.glob_seen, sid)) return;
    mark(sid);
    const owner = at(p.symbols, sid).component_owner;
    if (owner >= 0n && !at(st.glob_seen, owner)) mark(owner);
  },
  cc_split_intern_type([st], id) { return intern(st.type_map, st.types, id); },
  cc_split_intern_local([st], id) { return intern(st.loc_map, st.loc_syms, id); },
  cg_destination([f], type_id, header, lifetime, elements, normal, escape, entry, construction) {
    let state = construction;
    if (state < 0n) state = BigInt(f.constructions.push({open: 0n}) - 1);
    const open0 = at(f.constructions, state).open;
    return BigInt(f.construction_destinations.push(
      {type_id, header, lifetime, elements, normal, escape, construction: state, open0,
       publication: -1n, entry, start: -1n}) - 1);
  },
  opt_push_map([o], from, to) { put(o.maps, o.maps_len, {from, to}); o.maps_len = next(o.maps_len); },
  opt_push_node_map([o], from, to) { put(o.node_maps, o.node_maps_len, {from, to}); o.node_maps_len = next(o.node_maps_len); },
  cg_ws_res_first_fn([module], packed) {
    const names = ["cg_ws_seg_first_fn", "cg_ws_abort_first_fn"];
    return first(module[names[Number(packed & 3n)] ?? "cg_ws_sig_first_fn"], packed >> 2n);
  },
  opt_index_pool_path([p, bounds], expr, inclusive) {
    if (expr < 0n) return 0;
    const ty = at(p.nodes, expr).type_id;
    if (ty < 0n) return 0;
    const type = at(p.types, ty);
    if (type.kind !== TY_INT || type.index_type < 0n || type.pool < 0n) return 0;
    if (inclusive && (type.flags & F_BOUND_TYPE) !== 0n) return 0;
    const {component_owner: owner, component} = at(p.symbols, type.pool);
    bounds.path_sym = owner < 0n ? type.pool : owner;
    bounds.path_field = owner < 0n ? -1n : component;
    bounds.path_imm = 0n;
    return 1;
  },
  cg_const_divisor([p, out], id, rhs) {
    if (rhs < 0n || kind(p, id) !== TY_INT) return 0;
    const type = at(p.types, id);
    if (type.storage !== 0n || type.index_type >= 0n) return 0;
    const node = at(p.nodes, rhs), v = node.integer, bits = type.count;
    if (node.kind !== N_INTEGER || v === 0n) return 0;
    if ((type.flags & TF_UNSIGNED) !== 0n) {
      if (v < 0n && (bits < 64n || node.type_id !== id)) return 0;
      if (bits < 64n && v > mask(bits)) return 0;
    } else if (v < 0n || bits < 64n && v > mask(bits - 1n)) {
      return 0;
    }
    out.value = v;
    return 1;
  },
  cc_const_scalar_elem([p, out], node, mode) {
    let n = at(p.nodes, node);
    const neg = n.kind === N_UNARY && n.integer === T_MINUS && n.left >= 0n;
    if (neg) {
      if (mode === 1n && p.debug) return 0;
      n = at(p.nodes, n.left);
    }
    const ty = n.type_id < 0n ? 0n : kind(p, n.type_id);
    const word = BigInt.asUintN(64, n.integer);
    if (mode === 1n) {
      if (!(n.kind === N_INTEGER || !neg && n.kind === N_BOOL)) return 0;
      if (!(ty === TY_INT || !neg && ty === TY_BOOL)) return 0;
      out.value = BigInt.asIntN(64, neg ? -word : word);
      return 1;
    }
    if (n.kind !== N_FLOAT || ty !== TY_FLOAT || at(p.types, n.type_id).count !== 64n) return 0;
    // An infinity or a value that is not a number has no constant.
    if ((word >> 52n & 0x7ffn) === 0x7ffn) return 0;
    out.value = BigInt.asIntN(64, neg ? word ^ 1n << 63n : word);
    return 1;
  },
};
// Values that a table field often has, so that many calls get past the tests.
const COMMON = {
  watch_syntax_slot: {
    token: [0n, 1n, 2n], source: [0n, 1n, 2n], value: [0n, 1n, 2n], root: [0n, 1n, 2n], node_count: [1n, 2n, 3n],
  },
  cg_const_divisor: {
    kind: [TY_INT, N_INTEGER], storage: [0n], index_type: [-1n], count: [8n, 16n, 32n, 64n],
    integer: [-(1n << 63n), -1n, 0n, 1n, 127n, 128n, 255n, 256n, 65535n, 65536n,
      (1n << 31n) - 1n, 1n << 31n, (1n << 32n) - 1n, 1n << 32n],
  },
  wchk_ty_rec_eq: {kind: [WCHK_TY_TUPLE, WCHK_TY_NOMINAL, 0n], first: [0n, 0n, 1n, 2n], count: [0n, 1n, 2n, 3n, 4n]},
  cc_const_scalar_elem: {
    kind: [N_INTEGER, N_UNARY, N_UNARY, N_FLOAT, N_FLOAT, N_BOOL, TY_INT, TY_FLOAT, TY_BOOL], count: [64n, 64n, 32n],
    integer: [T_MINUS, T_MINUS, T_MINUS, 0n, 5n, -1n, -(1n << 63n), 0x3ff0n << 48n, 0x7ff0n << 48n,
      (0x7ff0n << 48n) - 1n, (0x7ff0n << 48n) + 1n, -(0x10n << 48n), -(0x10n << 48n) - 1n, (1n << 63n) - 1n],
  },
};
// Random inputs that seldom agree are made to agree here.
const ALIKE = {
  wchk_ty_rec_eq([module, a, b], extra, pick) {
    if (pick(8) === 0) return;
    const {first, count} = b;
    Object.assign(b, a);
    if (pick(6) === 0) b.first = first;
    if (pick(6) === 0) b.count = count;
    const start = Number(a.first), part = start < 0 ? [] : module.watch_chk_tuple_elems.slice(start, start + extra.length);
    if (pick(6)) extra.splice(0, part.length, ...part);
    if (pick(6)) a.count = b.count = BigInt(extra.length);
  },
};
export const stepWriters = Object.keys(UPDATES);

function random(state) {
  return n => {
    state = BigInt.asUintN(64, state * 6364136223846793005n + 1442695040888963407n);
    return Number((state >> 33n) % BigInt(n));
  };
}

function store(bytes, type, pos, value) {
  if (type === 1 || type === 6) bytes.writeUInt8(Number(value), pos);
  else if (type === 7) bytes.writeUInt16LE(Number(value), pos);
  else if (type === 4) bytes.writeInt32LE(Number(value), pos);
  else bytes.writeBigInt64LE(value, pos);
}

export function stepWriter(name, call, instance, {signature, wasm}) {
  const memory = Buffer.from(instance.exports.memory.buffer), pick = random(0x57e9n);
  const {rows: spares, stack} = wasm.procedure ?? {rows: [], stack: 0}, free = new Map(spares);
  const records = [signature.projected, ...signature.projected.others ?? []];
  assert.equal(wasm.spare_bytes ?? 0, 0, "no code buffer");
  const params = signature.parameters.slice(records.reduce((n, r) => n + r.observed.length, 0));
  const common = COMMON[name] ?? {}, integers = signature.integer_slices?.[0]?.[0];
  const value = (type, field) => {
    if (field in common && pick(8)) return common[field][pick(common[field].length)];
    if (type === 1) return BigInt(pick(2));
    if (type === 6) return BigInt(pick(256));
    if (type === 7) return BigInt(pick(4) ? pick(4) : pick(65536));
    if (pick(40)) return [-2n, -1n, -1n, 0n, 0n, 1n, 2n, 3n, 3n, 3n, 1n << 28n][pick(11)];
    const limit = 2n ** (type === 4 ? 31n : 63n);
    return [-limit, 1n - limit, limit - 2n, limit - 1n][pick(4)];
  };
  const behind = signature.written >= records.length;
  assert(!behind || signature.emission.written === records.length - 1, "only the last record stands apart");
  const counts = {returns: 0, faults: 0}, answers = new Set(), page = 16384;
  // The compiled code names a module variable by its address.
  const own = records.map(r => r.variables ? 1024 : null);
  const first = 8203 + (records.find(r => r.variables)?.bytes ?? 0);
  for (let run = 0; run < 20000; run++) {
    memory.fill(0xa7, first - 64, first + page);
    let next = first;
    const take = size => { const pos = next; next += size + 1 + pick(17); return pos; };
    const places = [], tables = [], bases = [], model = [], lists = new Map();
    for (const [i, {observed, bytes}] of records.entries()) {
      const base = own[i] ?? take(bytes), state = {};
      bases.push(base);
      model.push(state);
      for (const field of observed) {
        const pos = base + field.offset;
        if (!field.table) {
          // A borrowed number is a record with one field that has no name.
          const key = field.name || "value";
          state[key] = value(field.type, key);
          places.push(() => [[field.type, pos, state[key]]]);
          continue;
        }
        const {mode, stride, columns, fields, row: element} = field.table, length = pick(5), spare = stride * (free.get(field.offset) ?? 0);
        assert(["dynamic", "inline"].includes(mode));
        const header = mode === "inline" ? pos : take(24), data = take(length * stride + spare + 16), pool = data + length * stride + spare;
        if (mode === "dynamic") memory.writeUInt32LE(header, pos);
        memory.fill(0, header, header + 24);
        memory.writeUInt32LE(data, header);
        memory.writeUInt32LE(pool, header + 8);
        memory.fill(0, pool, pool + 16);
        memory.writeUInt32LE(data, pool + 8);
        state[field.name] =
          Array.from({length}, () => fields.length ? Object.fromEntries(columns.map(c => [c.name, value(c.type, c.name)])) : value(element));
        tables.push(bytes => {
          bytes.writeUInt32LE(state[field.name].length, header + 4);
          bytes.writeUInt32LE(data + state[field.name].length * stride, pool);
        });
        // The update may put another array of rows in the place of this one.
        const cells = (row, pos) => fields.length ? columns.map(c => [c.type, pos + c.offset, row[c.name]]) : [[element, pos, row]];
        places.push(() => state[field.name].flatMap((row, i) => cells(row, data + i * stride)));
      }
    }
    // A slice of i32 numbers is an address and a length in one word.
    const draw = () => params.map(type => {
      if (type !== integers) return value(type);
      const numbers = Array.from({length: pick(5)}, () => value(4)), pos = take(4 * numbers.length);
      places.push(() => numbers.map((x, i) => [4, pos + 4 * i, x]));
      lists.set(numbers, BigInt(numbers.length) << 32n | BigInt(pos));
      return numbers;
    });
    let args = integers && draw();
    ALIKE[name]?.(model, ...args, pick);
    const frame = take(stack);
    assert(next < first + page && next < memory.length);
    if (stack) {
      // The scratch area ends exactly where the receipt lets it end.
      instance.exports.s.value = frame;
      if (!["restart", "hand_over"].includes(name)) instance.exports.l.value = frame + stack;
    }
    const write = bytes => {
      for (const table of tables) table(bytes);
      for (const cells of places) for (const [type, pos, v] of cells()) store(bytes, type, pos, v);
    };
    write(memory);
    const expected = Buffer.from(memory);
    args ??= draw();
    let answer, fault = false;
    try {
      answer = UPDATES[name](model, ...args);
    } catch (error) {
      if (!(error instanceof Fault)) throw error;
      fault = true;
    }
    const passed = args.map((v, i) => lists.get(v) ?? (params[i] === 5 ? v : Number(v))), given = bases.filter((_, i) => own[i] === null);
    // The written record can stand behind other arguments.
    if (behind) {
      assert.equal(given.length, bases.length, "module variables have no argument");
      passed.splice(signature.written - bases.length + 1, 0, given.pop());
    }
    const invoke = () => call(...given, ...passed);
    if (fault) {
      assert.throws(invoke, /unreachable|unexpected import call/);
      counts.faults++;
      continue;
    }
    assert.equal(invoke(), answer, `${name}(${args})`);
    answers.add(answer);
    write(expected);
    expected.set(memory.subarray(frame, frame + stack), frame);
    assert.equal(Buffer.compare(memory, expected), 0, `${name}(${args}) left other memory`);
    if (stack) assert.equal(instance.exports.s.value, frame);
    counts.returns++;
  }
  assert(counts.returns >= 500 && answers.size > (signature.results.length ? 1 : 0), `${name} returned only ${counts.returns} times`);
  console.log(name, "matched", counts);
}
