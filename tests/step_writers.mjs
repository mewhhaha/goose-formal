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
// Declared in selfhost/model.goose.
const TY_INT = 3n, F_BOUND_TYPE = 1n << 28n;
const TY_ARRAY = 5n, TY_STRUCT = 8n, TY_ENUM = 9n;
const first = (rows, id) => id >= 0n && id < BigInt(rows.length) ? rows[Number(id)] : 2147483647n;
const UPDATES = {
  coro_reset([c]) { reset(c); },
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
  watch_set_last_probe_sid([module], source_id) {
    if (module.watch_probes.length) module.watch_probes.at(-1).source_id = word(source_id);
  },
  wchk_mapped_type([module], store_tid) {
    return store_tid < 0n ? -1n : at(module.watch_chk_type_map, store_tid);
  },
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
  else if (type === 4) bytes.writeInt32LE(Number(value), pos);
  else bytes.writeBigInt64LE(value, pos);
}

export function stepWriter(name, call, instance, {signature, wasm}) {
  const memory = Buffer.from(instance.exports.memory.buffer), pick = random(0x57e9n);
  const {rows: spares, stack} = wasm.procedure ?? {rows: [], stack: 0}, free = new Map(spares);
  const records = [signature.projected, ...signature.projected.others ?? []];
  assert.equal(wasm.spare_bytes ?? 0, 0, "no code buffer");
  const params = signature.parameters.slice(records.reduce((n, r) => n + r.observed.length, 0));
  const value = type => {
    if (type === 1) return BigInt(pick(2));
    if (type === 6) return BigInt(pick(256));
    if (pick(40)) return [-2n, -1n, -1n, 0n, 0n, 1n, 2n, 3n, 3n, 3n, 1n << 28n][pick(11)];
    const limit = 2n ** (type === 4 ? 31n : 63n);
    return [-limit, 1n - limit, limit - 2n, limit - 1n][pick(4)];
  };
  const counts = {returns: 0, faults: 0}, answers = new Set(), page = 16384;
  // The compiled code names a module variable by its address.
  const own = records.map(r => r.variables ? 1024 : null);
  const first = 8203 + (records.find(r => r.variables)?.bytes ?? 0);
  for (let run = 0; run < 20000; run++) {
    memory.fill(0xa7, first - 64, first + page);
    let next = first;
    const take = size => { const pos = next; next += size + 1 + pick(17); return pos; };
    const places = [], tables = [], bases = [], model = [];
    for (const [i, {observed, bytes}] of records.entries()) {
      const base = own[i] ?? take(bytes), state = {};
      bases.push(base);
      model.push(state);
      for (const field of observed) {
        const pos = base + field.offset;
        if (!field.table) {
          state[field.name] = value(field.type);
          places.push(() => [[field.type, pos, state[field.name]]]);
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
          Array.from({length}, () => fields.length ? Object.fromEntries(columns.map(c => [c.name, value(c.type)])) : value(element));
        tables.push(bytes => {
          bytes.writeUInt32LE(state[field.name].length, header + 4);
          bytes.writeUInt32LE(data + state[field.name].length * stride, pool);
        });
        // The update may put another array of rows in the place of this one.
        const cells = (row, pos) => fields.length ? columns.map(c => [c.type, pos + c.offset, row[c.name]]) : [[element, pos, row]];
        places.push(() => state[field.name].flatMap((row, i) => cells(row, data + i * stride)));
      }
    }
    const frame = take(stack);
    assert(next < first + page && next < memory.length);
    if (stack) {
      // The scratch area ends exactly where the receipt lets it end.
      instance.exports.s.value = frame;
      instance.exports.l.value = frame + stack;
    }
    const write = bytes => {
      for (const table of tables) table(bytes);
      for (const cells of places) for (const [type, pos, v] of cells()) store(bytes, type, pos, v);
    };
    write(memory);
    const expected = Buffer.from(memory), args = params.map(value);
    let answer, fault = false;
    try {
      answer = UPDATES[name](model, ...args);
    } catch (error) {
      if (!(error instanceof Fault)) throw error;
      fault = true;
    }
    const invoke = () => call(...bases.filter((_, i) => own[i] === null), ...args.map((v, i) => params[i] === 5 ? v : Number(v)));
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
