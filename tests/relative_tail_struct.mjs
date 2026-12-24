// Compare cc_relative_tail_struct with a separate model of its answer and of
// every cache write that its callees make, in full memory.
import assert from "node:assert/strict";
import {altered, exercise, load} from "./memo_harness.mjs";

const {index, edits, original} = load(process.argv[2]);
const variable = 1, limited = 2, grow = 3, shrink = 4;
const pad = 1n << 19n, root = 1n << 43n, variant = 1n << 31n;
const array = (mode, element, count = 0) => ({kind: 5, mode, element, count});
const link = (element, pool = -1) => ({kind: 7, length: 2, element, pool});

// Type 6 is u8, which the source names by number.
const types = [
  {kind: 3}, {kind: 3, storage: 1}, {kind: 2}, array(grow, 0), array(shrink, 0), array(0, 0, 4),
  {kind: 3}, array(variable, 6), link(0), link(0, 1), array(grow, 8), array(limited, 0, -1),
];
const names = {int: 0, coded: 1, bool: 2, grow: 3, shrink: 4, fixed: 5, text: 7, link: 8, pooled: 9, links: 10, open: 11};
const nodes = [];

// Fields are names or [name, flags]. The last one is the tail by default.
function struct(name, fields, {tail = fields.length - 1, flags = 0n, kind = 8, mode = 0n} = {}) {
  const declaration = nodes.length;
  nodes.push({kind: 5, first: fields.length ? declaration + 1 : -1, flags});
  fields.forEach((field, i) => {
    const [type, bits = 0n] = [field].flat();
    assert(type in names, type);
    nodes.push({kind: 4, type: names[type], flags: bits, next: i + 1 < fields.length ? declaration + i + 2 : -1});
  });
  names[name] = types.length;
  types.push({kind, declaration, flags: mode, tail: tail < 0 ? -1 : declaration + 1 + tail});
}
struct("plain", ["int", "grow"]);
struct("holder", ["int", "link", "grow"]);
struct("bounded", ["pooled", "grow"]);
struct("elements", ["int", "links"]);
struct("shrinking", ["link", "bool", "shrink"]);
struct("nested", ["int", "holder"]);
struct("deep", ["bool", "nested"]);
struct("over", ["link", "plain"]);
struct("coded prefix", ["coded", "link", "grow"]);
struct("late prefix", ["link", "coded", "grow"]);
struct("wide prefix", ["shrink", "link", "grow"]);
struct("padded", [["coded", pad], "link", "grow"]);
struct("root", ["link", "grow"], {flags: root});
struct("no tail", ["link", "grow"], {tail: -1});
struct("early tail", ["link", "grow", "coded"], {tail: 1});
struct("closed", ["link", "fixed"]);
struct("open tail", ["link", "open"]);
struct("enum", ["link", "grow"], {kind: 9, mode: variant});
struct("closed tail", ["grow", "link"]);
names.self = types.length;
types.push(link(types.length + 1));
struct("message", ["self", "int", "text"]);
names.run = types.length;
types.push(array(grow, names.message));
struct("run tail", ["link", "run"]);
names.undeclared = types.length;
types.push({kind: 8});

// The source, with one memo entry per type and no Wasm involved.
function model(memo) {
  const type = i => ({element: -1, count: 0, declaration: -1, first: -1, flags: 0n, mode: 0, storage: 0, length: -1, pool: -1,
                      tail: -1, ...types[i]});
  const node = i => ({flags: 0n, next: -1, ...nodes[i]});
  const inside = i => i >= 0 && i < types.length;
  const entry = i => memo.get(i) ?? {tag: -1, flags: 0};
  const get = (i, shift) => entry(i).tag === i ? entry(i).flags >>> shift & 3 : 0;
  const set = (i, shift, code) => {
    const now = entry(i).tag === i ? entry(i) : {...entry(i), tag: i, flags: 0};
    memo.set(i, {...now, flags: (now.flags & ~(3 << shift) | code << shift) >>> 0});
  };
  const save = (i, shift, answer) => { set(i, shift, answer ? 2 : 1); return answer; };
  function* fields(t, padding = false) {
    let at = t.kind === 13 ? t.first : t.declaration >= 0 ? node(t.declaration).first : -1;
    for (; at >= 0; at = node(at).next) if (padding || !(node(at).flags & pad)) yield node(at).type;
  }
  const closed = t => t.mode === 0 || t.mode === limited && t.count >= 0;
  const isRoot = i => i >= 0 && type(i).kind === 8 && type(i).declaration >= 0 &&
    node(type(i).declaration).kind === 5 && (node(type(i).declaration).flags & root) !== 0n;

  function size(i) {
    if (i < 0) return 0;
    const t = type(i), hit = get(i, 0);
    if (hit) return hit - 1;
    let result = 0;
    if (t.kind === 3) result = t.storage ? 1 : 0;
    else if (t.kind === 7) result = t.length === 0 ? 1 : 0;
    else if (t.kind === 5) result = closed(t) ? 0 : t.mode === variable || t.mode === limited ? 1 : 2;
    else if (t.kind !== 9 || t.flags & variant) {
      if (t.kind === 9) result = 1;
      if (t.kind === 8 || t.kind === 9) for (const child of fields(t)) result = Math.max(result, size(child));
      if (result > 0 && isRoot(i)) result = 2;
    }
    set(i, 0, result + 1);
    return result;
  }
  function imageFields(i) {
    const t = type(i);
    if (t.kind === 9 && t.flags & variant) return true;
    if (t.kind === 3) return t.storage !== 0;
    if (t.kind === 7) return t.length === 0;
    if (t.kind === 5) return t.mode === variable || t.mode === limited && t.count < 0 || imageFields(t.element);
    if (t.kind === 8 || t.kind === 9) for (const child of fields(t)) if (imageFields(child)) return true;
    return false;
  }
  function image(i) {
    if (!inside(i)) return false;
    const t = type(i), hit = get(i, 2);
    if (hit) return hit === 2;
    if (t.kind === 5) return save(i, 2, t.mode === variable || t.mode === limited && t.count < 0);
    return save(i, 2, (t.kind === 8 || t.kind === 9) && size(i) === 1 && (t.kind === 9 || imageFields(i)));
  }
  function selfImage(i) {
    if (!inside(i)) return false;
    const t = type(i), hit = get(i, 4);
    if (hit) return hit === 2;
    let ok = false;
    if (t.kind === 8 && size(i) === 1) {
      let own = false, text = false;
      ok = true;
      for (let at = node(t.declaration).first; at >= 0; at = node(at).next) {
        if (node(at).flags & pad) continue;
        const f = type(node(at).type);
        if (f.kind === 7 && f.element === i && f.length > 0 && f.pool < 0) own = true;
        else if (f.kind === 5 && f.mode === variable && f.element === 6 && node(at).next < 0) text = true;
        else if (f.kind !== 3 && f.kind !== 2 || f.storage) { ok = false; break; }
      }
      ok &&= own && text;
    }
    return save(i, 4, ok);
  }
  const run = i => i >= 0 && type(i).kind === 5 && type(i).mode === grow && selfImage(type(i).element);
  function relative(i, own) {
    if (!inside(i)) return false;
    const t = type(i), shift = own ? 10 : 8, hit = get(i, shift);
    if (hit) return hit === 2;
    let result = false;
    if (t.kind === 7) result = t.length >= 0 && (!own || t.pool < 0);
    else if (t.kind === 5) result = closed(t) && relative(t.element, own);
    else if ([8, 9, 13].includes(t.kind)) for (const child of fields(t)) if (relative(child, own)) { result = true; break; }
    return save(i, shift, result);
  }
  function fixed(i) {
    if (!inside(i)) return true;
    const t = type(i), hit = get(i, 12);
    if (hit) return hit === 2;
    let result = true;
    if (t.kind === 3) result = t.storage === 0;
    else if (t.kind === 7) result = t.length !== 0;
    else if (t.kind === 5) result = closed(t) && fixed(t.element);
    else if (t.kind === 9 && t.flags & variant) result = false;
    else if ([8, 9, 13].includes(t.kind)) for (const child of fields(t)) if (!fixed(child)) { result = false; break; }
    return save(i, 12, result);
  }
  function width(i) {
    if (!inside(i)) return 0;
    const t = type(i), old = entry(i);
    if (old.tag === i && old.flags & 1 << 20) return old.width;
    let result = 0;
    if (image(i)) result = 1;
    else if (t.kind === 5) result = [0, variable, limited].includes(t.mode) ? 0 : 1;
    else if (t.kind === 8) for (const child of fields(t)) result += width(child);
    else if (t.kind === 13) for (const child of fields(t, true)) result += width(child);
    else if (t.kind === 9) for (const child of fields(t, true)) result = Math.max(result, width(child));
    set(i, 14, get(i, 14));
    memo.set(i, {...entry(i), flags: (entry(i).flags | 1 << 20) >>> 0, width: result});
    return result;
  }
  function tail(i) {
    if (!inside(i)) return false;
    const t = type(i), hit = get(i, 24);
    if (hit) return hit === 2;
    let result = false;
    if (t.kind === 8 && !isRoot(i) && t.declaration >= 0 && t.tail >= 0 && size(i) === 2) {
      const last = node(t.tail).type;
      const owns = last >= 0 && type(last).kind === 5 && [grow, shrink].includes(type(last).mode) && !run(last);
      const inner = !owns && tail(last);
      let prefix = owns || inner;
      if (prefix) for (let at = node(t.declaration).first; at >= 0 && at !== t.tail; at = node(at).next) {
        if (!(node(at).flags & pad) && (!fixed(node(at).type) || width(node(at).type) !== 0)) { prefix = false; break; }
      }
      if (prefix) {
        const links = inner || owns && relative(type(last).element, true);
        result = relative(i, true) || links;
      }
    }
    return save(i, 24, result);
  }
  return tail;
}

const no = 1 << 24, yes = 2 << 24;
const plans = [
  ["negative", -1, 0], ["signed minimum", -(1n << 63n), 0], ["one past", types.length, 0], ["wide low word", (1n << 32n) + 13n, 0],
  ["integer", "int", 0], ["array", "grow", 0], ["plain", "plain", 0], ["holder", "holder", 1], ["bounded", "bounded", 0],
  ["elements", "elements", 1], ["shrinking", "shrinking", 1], ["nested", "nested", 1], ["deep", "deep", 1], ["over", "over", 0],
  ["coded prefix", "coded prefix", 0], ["late prefix", "late prefix", 0], ["wide prefix", "wide prefix", 0], ["padded", "padded", 1],
  ["root", "root", 0], ["no tail", "no tail", 0], ["early tail", "early tail", 1], ["closed", "closed", 0],
  ["open tail", "open tail", 0], ["enum", "enum", 0], ["closed tail", "closed tail", 0], ["run tail", "run tail", 0],
  ["message", "message", 0], ["undeclared", "undeclared", 0],
  // A stored code wins even when a fresh answer would differ.
  ["stale false", "holder", 0, [["holder", no]]], ["stale true", "plain", 1, [["plain", yes]]], ["code three", "holder", 0, [["holder", 3 << 24]]],
  ["inner hit", "nested", 0, [["holder", no]]], ["keeps other bits", "holder", 1, [["holder", 0xe0000000]]],
  ["foreign tag", "holder", 1, [["holder", no, 3]]], ["stale size", "holder", 0, [["holder", 1]]],
  ["stale width", "holder", 0, [["int", 1 << 20, 0, 1]]],
];
const cases = plans.map(([label, name, result, initial = []]) => {
  const key = typeof name === "string" ? names[name] : name;
  const start = initial.map(([type, flags, tag = names[type], width]) => [names[type], flags, tag, width]);
  const memo = new Map(start.map(([i, flags, tag, width]) => [i, {tag, flags: flags >>> 0, width}]));
  const old = new Map(memo);
  assert.equal(Number(model(memo)(typeof key === "bigint" ? (key < 0n ? -1 : types.length) : key)), result, label);
  const writes = [...memo].filter(([i, e]) => e !== old.get(i)).map(([i, e]) => [i, e.flags, e.tag, e.width]);
  return [label, key, result, writes, start];
});

exercise(original, index, types, nodes, cases);
// Every edit gives a different answer or different writes, never a trap.
altered(original, index, types, nodes, cases, edits.map(([name, at, before, after, result, change]) => {
  const [, , , writes] = cases.find(c => c[0] === name);
  return [name, at, before, after, result, change === null ? writes : change];
}));
console.log("cc_relative_tail_struct", index, cases.length, "cases twice with exact memory, aliases and stack,", edits.length, "changed outcomes");
