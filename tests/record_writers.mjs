// Run functions that update one record against the same updates in
// JavaScript. The receipt says where the fields and rows are, and every
// other byte of the page has to stay the same.
import assert from "node:assert/strict";
import { checkReceiver } from "../tools/receiver.mjs";

const LOW = -(2n ** 63n), HIGH = 2n ** 63n - 1n;
const BITS = {4: 32n, 5: 64n, 9: 64n};
const wrap32 = v => BigInt.asIntN(32, v);

// A sum that overflows is outside the entry condition.
class Outside extends Error {}
function add(a, b) {
  const sum = a + b;
  if (sum < LOW || sum > HIGH) throw new Outside();
  return sum;
}

// A read or write of a row that isn't there traps in the source.
class Fault extends Error {}
function at(rows, i) {
  if (i < 0n || i >= BigInt(rows.length)) throw new Fault();
  return rows[Number(i)];
}

function counted(l, root) {
  return at(l.roots, root).frame === 0n && at(l.roots, root).class_frame < 0n;
}

const less = (o, key) => { o[key] = add(o[key], -1n); };

const more = (o, ...keys) => { for (const key of keys) o[key] = add(o[key], 1n); };

// Remove every used row that passes a test by copying the last used row over it.
function remove(o, table, used, test) {
  for (let i = 0n; i < o[used];) {
    if (!test(at(o[table], i))) { i++; continue; }
    less(o, used);
    Object.assign(at(o[table], i), at(o[table], o[used]));
  }
}

// Give each listed symbol and node of the program its saved flags.
function marks(p, ws, when) {
  for (const [rows, kind] of [[p.symbols, "sym"], [p.nodes, "node"]]) {
    ws[`cg_${kind}_ids`].forEach(({value}, i) => {
      if (value < BigInt(rows.length)) at(rows, value).flags = at(ws[`cg_${kind}_${when}`], BigInt(i)).value;
    });
  }
}

const UPDATES = {
  life_pop_holds(l, target) {
    while (l.hold_count > target) {
      less(l, "hold_count");
      const k = at(l.holds, l.hold_count).kind;
      if (k === 1n || k === 2n) {
        less(l, "build_holds");
        if (k === 2n) less(l, "construct_holds");
      } else if (k === 7n) less(l, "format_holds");
    }
  },
  life_body_or_globals(l, b, off) {
    const {globals, global_count} = at(l.bodies, b), end = add(globals, global_count);
    const index = l["ro.holder_glob_idx"];
    for (let g = globals; g < end; g++) {
      const symbol = at(l.body_globals, g).value;
      if (symbol < 0n || symbol >= BigInt(index.length)) continue;
      const holder = at(index, symbol).value;
      if (holder < 0n) continue;
      const word = at(l.body_glob_bits, add(off, holder >> 6n));
      word.value = BigInt.asIntN(64, word.value | 1n << (holder & 63n));
    }
  },
  opt_mark_guard_pos(bs, sym) {
    if (sym < 0n) return;
    for (let i = 0n; i < bs.glen; i++) {
      const guard = at(bs.guards, i);
      if (guard.index_sym === sym && guard.index_field < 0n) guard.pos = 1n;
    }
  },
  opt_kill_ref_indices_only(bs) {
    remove(bs, "guards", "glen", g => g.index_is_ref);
  },
  opt_kill_eq_mutable_only(bs) {
    remove(bs, "eqs", "elen", e => !e.stable && (!e.a_imm || !e.b_imm));
  },
  opt_kill_field_only(bs, field) {
    if (field < 0n) return;
    remove(bs, "guards", "glen", g => g.index_field === field || !g.arr_imm_slice && g.arr_field === field);
    remove(bs, "aliases", "alen", a => !a.arr_imm_slice && a.arr_field === field);
    remove(bs, "mins", "mlen", m => !m.arr_imm_slice && m.arr_field === field);
    remove(bs, "eqs", "elen", e => !e.a_imm && e.a_field === field || !e.b_imm && e.b_field === field);
  },
  opt_kill_sym_only(bs, sym) {
    if (sym < 0n) return;
    remove(bs, "guards", "glen", g => g.index_sym === sym || g.arr_sym === sym);
    remove(bs, "nonneg", "nlen", n => n.value === sym);
    remove(bs, "aliases", "alen", a => a.sym === sym || a.arr_sym === sym);
    remove(bs, "mins", "mlen", m => m.arr_sym === sym);
    remove(bs, "eqs", "elen", e => e.a_sym === sym || e.b_sym === sym);
  },
  opt_kill_ref_indices(bs) {
    more(bs, "mut_any_gen", "mut_refs_gen");
    UPDATES.opt_kill_ref_indices_only(bs);
  },
  opt_kill_mutable_arrays_only(bs) {
    remove(bs, "guards", "glen", g => !g.arr_imm_slice || g.index_is_ref);
    remove(bs, "aliases", "alen", a => !a.arr_imm_slice);
    remove(bs, "mins", "mlen", m => !m.arr_imm_slice);
    UPDATES.opt_kill_eq_mutable_only(bs);
  },
  opt_kill_mutable_arrays(bs) {
    more(bs, "mut_any_gen", "mut_arrays_gen", "mut_refs_gen", "mut_grow_gen");
    UPDATES.opt_kill_mutable_arrays_only(bs);
  },
  check_mark_literal_binding(c, list, parameter, typed) {
    let at_ = 0n;
    for (let item = list.first; item >= 0n; item = at(c.binding_work, item).next, at_++) {
      const row = at(c.binding_work, item);
      // The table is unchanged until the first match. A repeated row
      // before a match therefore means the chain never terminates.
      if (at_ >= BigInt(c.binding_work.length)) throw new Outside();
      if (row.parameter !== parameter) continue;
      if (at_ >= typed) row.literal = 1n;
      return;
    }
  },
  life_nearest_recursive(l, frame) {
    return UPDATES.life_nearest_recursive_slow(l, frame);
  },
  life_nearest_recursive_slow(l, frame) {
    const chain = [];
    let answer = 0n, end = frame;
    for (; end > 0n; end = at(l.frames, end).parent) {
      const f = at(l.frames, end);
      // A repeated frame has already failed both stopping tests. No
      // cache write can change the result during this first walk.
      if (chain.includes(f)) throw new Outside();
      if (f.recursive_call) { answer = end; break; }
      if (f.chain_epoch === l.recursion_epoch) { answer = f.chain_recursive; break; }
      chain.push(f);
    }
    for (const f of chain) Object.assign(f, {chain_epoch: l.recursion_epoch, chain_recursive: answer});
    return answer;
  },
  ws_restore_pre_cg_flags(p, ws) { marks(p, ws, "pre"); },
  ws_apply_post_cg_flags(p, ws) { marks(p, ws, "post"); },
  // The functions of examples/loop_writers.
  drop(b, x) {
    remove(b, "nums", "nlen", n => n.value === x);
  },
  kill(b) {
    remove(b, "guards", "glen", g => g.flag);
  },
  purge(b, x) {
    if (x < 0n) return;
    remove(b, "guards", "glen", g => g.sym === x);
    remove(b, "nums", "nlen", n => n.value === x);
  },
  tidy(b, x) {
    remove(b, "nums", "nlen", n => n.value === x);
    UPDATES.kill(b);
  },
  drain(s, end) {
    while (s.used > end) {
      less(s, "used");
      const k = at(s.rows, s.used).kind;
      if (k === 3n) less(s, "open");
      else if (k === 4n) s.seen = 1n;
    }
  },
  latest(s, kind) {
    s.rows.forEach((row, i) => { if (row.kind === kind) Object.assign(s, {last: BigInt(i), seen: 1n}); });
  },
  first(s, kind) {
    s.open = 0n;
    const i = s.rows.findIndex(row => row.kind === kind);
    if (i >= 0) s.last = BigInt(i);
    else s.seen = 0n;
  },
  reset(s) { Object.assign(s, {last: 0n, seen: 0n}); },
  unwind(s, kind) {
    if (kind === 0n) return UPDATES.reset(s);
    s.last = 5n;
    while (s.used > 0n) {
      less(s, "used");
      if (at(s.rows, s.used).kind === kind) less(s, "last");
    }
  },
  mark_kind(g, kind) {
    g.rows.forEach((row, i) => { if (row.kind === kind) Object.assign(row, {next: BigInt(i), mark: 1n}); });
  },
  shift(g, kind) {
    for (const row of g.rows) {
      if (row.mark) { row.kind = kind; g.seen = 1n; } else Object.assign(row, {next: 0n, mark: 1n});
    }
  },
  take(g, kind) {
    const i = g.rows.findIndex(row => row.kind === kind);
    if (i >= 0) g.rows[i].mark = 1n;
    g.last = BigInt(i);
  },
  number_rows(g, m) {
    m.ids.forEach(({value: id}, i) => { if (id >= 0n && id < BigInt(g.rows.length)) at(g.rows, id).next = BigInt(i); });
  },
  mark_rows(m, g) {
    m.ids.forEach(({value: id}, i) => { if (id === m.base && i < g.rows.length) g.rows[i].mark = 1n; });
  },
  mark_last(g, kind) {
    let found = -1n;
    g.rows.forEach((row, i) => { if (row.kind === kind) { row.mark = 1n; found = BigInt(i); } });
    return found;
  },
  mark_first(g, kind) {
    const i = g.rows.findIndex(row => row.kind === kind && !row.mark);
    g.rows.slice(0, i < 0 ? undefined : i).forEach((row, k) => { row.next = BigInt(k); });
    if (i >= 0) g.last = BigInt(i);
    return Number(i >= 0);
  },
  cover(g, i) {
    g.rows.forEach((row, k) => { if (row.mark) at(g.bits, i).value = BigInt.asIntN(64, at(g.bits, i).value | 1n << BigInt(k)); });
  },
  cc_region_slot(f, width) {
    const slot = f.region_live;
    f.region_live = add(f.region_live, width);
    if (f.region_live > f.region_peak) f.region_peak = f.region_live;
    return slot;
  },
  cg_close_constructor(f, state, opened, node, destination, raw) {
    if (opened) at(f.constructions, state).open = add(at(f.constructions, state).open, -1n);
    Object.assign(f, {active_node: node, active_destination: destination, raw_node: raw});
  },
  cg_frame(f, bytes, align) {
    f.frame_used = 1n;
    if (align > 1n) f.frame_bytes = add(add(f.frame_bytes, align), -1n) & -align;
    const offset = f.frame_bytes;
    f.frame_bytes = add(f.frame_bytes, bytes);
    return offset;
  },
  life_leaf_stamp(l, leaf) {
    const high = at(l.frames, l.frame).activation * (1n << 32n);
    if (high < LOW || high > HIGH) throw new Outside();
    at(l.leaf_stamps, leaf).value = add(high, l.recursion_epoch);
  },
  life_note_class_storage_read(l, owner, root) {
    if (!(l.discovery && l.cls_act > 0n && owner === l.island)) return;
    if ((at(l.roots, root).flags & 8n) === 0n) l.cls_read_nonone = 1n;
    if (l.cls_read_cls_first === -1n) l.cls_read_cls_first = root;
    else if (l.cls_read_cls_first !== root) l.cls_read_cls_first = -2n;
  },
  life_clear_kills(l, root) {
    if (at(l.roots, root).first_kill === -1n) return;
    if (l.par_val_worker && counted(l, root)) l.par_groot_mutated = add(l.par_groot_mutated, 1n);
    at(l.roots, root).first_kill = -1n;
    l.live_epoch = add(l.live_epoch, 1n);
    l.holder_grow_epoch = add(l.holder_grow_epoch, 1n);
    if (l.island > 0n) {
      const frame = at(l.frames, l.island);
      frame.local_grow_epoch = add(frame.local_grow_epoch, 1n);
    }
    if (counted(l, root)) l.global_live_epoch = add(l.global_live_epoch, 1n);
  },
  life_assume_link_nc(l, frame, link) {
    const row = at(l.assumes, link), f = at(l.frames, frame);
    if (wrap32(f.assumptions) !== f.assumptions || f.noncautious_ver === 2n ** 31n - 1n) throw new Outside();
    row.next = f.assumptions;
    f.assumptions = link;
    f.noncautious_ver += 1n;
    row.ver = f.noncautious_ver;
    if (row.query < 3n) {
      if (row.index >= f.class_base) f.has_gs_assume = 1n;
    } else if (row.index >= f.class_base || (row.query === 4n || row.query === 5n) && row.subject >= f.class_base) {
      f.has_deep_assume = 1n;
    }
  },
};
export const recordWriters = Object.keys(UPDATES);

function random(seed) {
  let state = seed;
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

// Goose allows two reference fields to name one array. The model gives each
// field rows of its own, so the layout check has to refuse such a record.
function refuseShared(receipt, memory, record) {
  const view = new DataView(memory.buffer);
  const {projected} = receipt.signature;
  const headers = [projected, ...projected.others ?? []].flatMap(({observed}, i) =>
    observed.filter(f => f.table).map(({offset, table}) => {
      const pos = (Array.isArray(record) ? record[i] : record) + offset;
      return table.mode === "dynamic" ? view.getUint32(pos, true) : pos;
    }));
  const [first, second] = headers.filter(h => view.getUint32(h + 4, true) > 0);
  if (second === undefined) return 0;
  const own = view.getUint32(second, true);
  view.setUint32(second, view.getUint32(first, true), true);
  assert.throws(() => checkReceiver(receipt, memory, record), /overlaps/);
  view.setUint32(second, own, true);
  return 1;
}

export function recordWriter(name, call, instance, signature, wasm) {
  const memory = Buffer.from(instance.exports.memory.buffer);
  // A record stands for its observed fields in the list of parameters. One of them is written.
  const layouts = [signature.projected, ...signature.projected.others ?? []];
  // An input of type -1 stands for the answers of a function with its own proof. The code calls that function.
  const params = signature.parameters.slice(layouts.reduce((n, l) => n + l.observed.length, 0)).filter(type => type !== -1);
  const pick = random(0x5eedn);
  // Mostly numbers that can also be indices of the few rows.
  const small = [-2n, -1n, -1n, 0n, 0n, 0n, 1n, 1n, 2n, 3n, 4n, 5n, 7n];
  const value = type => {
    if (type === 1) return BigInt(pick(2));
    if (type === 6) return BigInt(pick(256));
    if (pick(40)) return small[pick(small.length)];
    const limit = 2n ** (BITS[type] - 1n);
    return [-limit, 1n - limit, limit - 2n, limit - 1n][pick(4)];
  };
  const records = [];
  let tables = 8203;
  for (const {bytes} of layouts) {
    records.push(tables);
    tables += bytes + 61;
  }
  const checked = records.length > 1 ? records : records[0];
  const nearest = name === "life_nearest_recursive" || name === "life_nearest_recursive_slow";
  const counts = {returns: 0, faults: 0, outside: 0};
  const changed = new Set();
  let shared = 0, validPrefixes = 0;
  for (let run = 0; run < 20000; run++) {
    // Neighbours of the record and of every row hold a pattern.
    const longChain = nearest && run < 5;
    let next = tables;
    memory.fill(0xa7, records[0] - 64, tables + 9000);
    const models = layouts.map(() => ({})), places = [];
    for (const [model, record, field] of layouts.flatMap(({observed}, i) => observed.map(f => [models[i], records[i], f]))) {
      const pos = record + field.offset;
      if (!field.table) {
        model[field.name] = value(field.type);
        places.push([field.type, pos, () => model[field.name], field.name]);
        continue;
      }
      const {mode, stride, columns} = field.table, rows = longChain ? 12 : pick(5);
      let header = pos;
      if (mode === "dynamic") {
        memory.writeUInt32LE(next, pos);
        header = next;
        next += 24 + 7;
      }
      memory.writeUInt32LE(next, header);
      memory.writeUInt32LE(rows, header + 4);
      memory.writeUInt32LE(rows, header + 8);
      memory.fill(0, header + 12, header + 24);
      model[field.name] = Array.from({length: rows}, (_, i) => {
        const row = {};
        for (const column of columns) {
          row[column.name] = value(column.type);
          places.push([column.type, next + i * stride + column.offset, () => row[column.name],
            `${field.name}.${column.name}`]);
        }
        return row;
      });
      next += rows * stride + 13;
    }
    if (longChain) {
      // Draw a chain longer than the small random tables. Check the
      // sentinel, recursive priority, a cache hit, an immediate stop and
      // an unstopped cycle. A stop may have an invalid parent.
      const [l] = models;
      l.recursion_epoch = 9n;
      l.frames.forEach((f, j) => Object.assign(f, {
        parent: BigInt(j - 1), recursive_call: 0n, chain_epoch: 7n, chain_recursive: 71n,
      }));
      if (run === 1 || run === 2) Object.assign(l.frames[1], {
        parent: 12n, recursive_call: BigInt(run === 1), chain_epoch: 9n, chain_recursive: -17n,
      });
      if (run === 3) Object.assign(l.frames[11], {parent: 12n, recursive_call: 1n});
      if (run === 4) l.frames[1].parent = 11n;
    }
    if (name === "opt_kill_mutable_arrays" && run % 2 === 0) {
      // Draw a valid prefix in each table together. Keep the independent
      // draws for invalid counts and signed overflow on any generation.
      const [bs] = models;
      for (const [length, table] of [["glen", "guards"], ["alen", "aliases"], ["mlen", "mins"], ["elen", "eqs"]]) {
        bs[length] = BigInt(pick(1 + bs[table].length));
      }
    }
    assert(next < tables + 9000 && next < memory.length);
    for (const [type, pos, read] of places) store(memory, type, pos, read());
    if (signature.keyed?.length) {
      checkReceiver({signature, wasm}, instance.exports.memory, checked);
      shared += refuseShared({signature, wasm}, instance.exports.memory, checked);
    }
    const before = Buffer.from(memory), old = places.map(([, , read]) => read());
    const args = longChain ? [11n] : params.map(value);
    let answer, fault = false;
    try {
      answer = UPDATES[name](...models, ...args);
    } catch (error) {
      if (error instanceof Outside) { counts.outside++; continue; }
      if (!(error instanceof Fault)) throw error;
      fault = true;
    }
    const invoke = () => call(...records, ...args.map((v, i) => params[i] === 5 ? v : Number(v)));
    if (fault) {
      assert.throws(invoke, /unreachable|unexpected import call/);
      counts.faults++;
      continue;
    }
    assert.equal(invoke(), answer, `${name}(${args})`);
    places.forEach(([type, pos, read, label], i) => {
      store(before, type, pos, read());
      if (read() !== old[i]) changed.add(label);
    });
    assert.equal(Buffer.compare(memory, before), 0, `${name}(${args}) left other memory`);
    counts.returns++;
    // Independent draws may also return with a negative count. Only the
    // coupled draws guarantee that all four prefixes satisfy the guard.
    if (name === "opt_kill_mutable_arrays" && run % 2 === 0) validPrefixes++;
  }
  if (signature.keyed?.length && layouts.flatMap(l => l.observed).filter(f => f.table).length > 1) assert(shared > 0, "no shared array was tried");
  if (name === "opt_kill_mutable_arrays") {
    assert(counts.outside && counts.faults && validPrefixes >= 9500);
    for (const key of ["mut_any_gen", "mut_arrays_gen", "mut_refs_gen", "mut_grow_gen", "glen", "alen", "mlen", "elen"]) {
      assert(changed.has(key), key);
    }
  }
  if (name === "ws_restore_pre_cg_flags" || name === "ws_apply_post_cg_flags") {
    assert(counts.returns >= 5000 && counts.faults && !counts.outside);
    assert.deepEqual(changed, new Set(["nodes.flags", "symbols.flags"]));
  }
  if (nearest) {
    assert(counts.outside && counts.faults && counts.returns >= 5000);
    assert.deepEqual(changed, new Set(["frames.chain_epoch", "frames.chain_recursive"]));
  }
  if (name === "check_mark_literal_binding") {
    assert(counts.outside && counts.faults && counts.returns >= 5000);
    assert.deepEqual(changed, new Set(["binding_work.literal"]));
  }
  assert(counts.returns >= 500, `${name} returned only ${counts.returns} times`);
  console.log(name, "matched", counts, "and changed", [...changed].sort().join(", "));
}
