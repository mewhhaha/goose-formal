// Compare cc_frame_size with a separate model of its answer and of every
// cache write that it and its callees make, in full memory.
import assert from "node:assert/strict";
import {model} from "./layout_model.mjs";
import {altered, exercise, load} from "./memo_harness.mjs";

const {index, helper, edits, parts: changed = [], original} = load(process.argv[2]);
const variable = 1, limited = 2, grow = 3, shrink = 4;
const pad = 1n << 19n, root = 1n << 43n, variant = 1n << 31n;
const array = (mode, element, size = 24, count = 0) => ({kind: 5, mode, element, count, size});
const link = (element, pool = -1) => ({kind: 7, length: 2, element, pool, size: 2});

// Type 6 is u8, which the source names by number.
const types = [
  {kind: 3, size: 8}, {kind: 3, storage: 1, size: 0}, {kind: 2, size: 1}, array(grow, 0), array(shrink, 0), array(0, 0, 32, 4),
  {kind: 3, size: 1}, array(variable, 6, 16), link(0), link(0, 1), array(grow, 8), array(limited, 0, 40, 5), {kind: 3, storage: 2, size: 2},
  {kind: 7, element: 0, size: 8},
];
const names = {int: 0, coded: 1, bool: 2, grow: 3, shrink: 4, fixed: 5, text: 7, link: 8, pooled: 9, links: 10, limited: 11, narrow: 12, ref: 13};
const nodes = [];

// Fields are names or [name, flags]. The last one is the tail if `tail` is
// left out.
function chain(fields) {
  const first = nodes.length;
  fields.forEach((field, i) => {
    const [type, bits = 0n] = [field].flat();
    assert(type in names, type);
    nodes.push({kind: 4, type: names[type], flags: bits, next: i + 1 < fields.length ? first + i + 1 : -1});
  });
  return fields.length ? first : -1;
}
function add(name, type) {
  names[name] = types.length;
  types.push(type);
}
function struct(name, size, fields, {tail = -1, flags = 0n, kind = 8, mode = 0n, length = -1} = {}) {
  const declaration = nodes.length;
  nodes.push({kind: 5, flags});
  nodes[declaration].first = chain(fields);
  add(name, {kind, declaration, size, flags: mode, length, tail: tail < 0 ? -1 : declaration + 1 + tail});
}
const tuple = (name, size, fields) => add(name, {kind: 13, size, first: chain(fields)});
const choice = (name, size, length, fields, mode = 0n) => struct(name, size, fields, {kind: 9, length, mode});

struct("plain", 16, ["int", "bool"]);
struct("image", 12, ["int", "text"]);
struct("holder", 48, ["int", "image", "grow"]);
struct("padded", 56, [["image", pad], "image", "grow"]);
struct("deep", 64, ["bool", "holder", "plain"]);
struct("tail", 40, ["int", "link", "grow"], {tail: 2});
struct("nested tail", 48, ["bool", "tail"], {tail: 1});
struct("shrinking", 24, ["link", "shrink"], {tail: 1});
struct("owner", 12, ["coded", "int", ["grow", pad], "tail", "narrow"], {flags: root});
struct("empty owner", 12, [], {flags: root});
struct("owned", 20, ["owner", "int"]);
struct("empty", 4, []);
tuple("pair", 24, ["int", "bool"]);
tuple("mixed", 40, ["ref", "coded", "image", "grow", "fixed"]);
tuple("unit", 0, []);
choice("small", 16, 1, ["int", "bool"]);
choice("large", 48, 8, ["bool", "deep", "int"]);
choice("regions", 32, 8, ["int", "grow"]);
choice("flagged", 32, 8, ["int"], variant);
choice("no variants", 5, 7, []);
add("self", link(types.length + 1));
struct("message", 32, ["self", "int", "text"]);
add("run", array(grow, names.message));
struct("runs", 48, ["run", "int"]);
add("undeclared", {kind: 8, size: 77});
add("odd", {kind: 11, size: -5});
struct("shorter", 10, ["odd", "holder"]);

// The low word alone cannot distinguish the old frame from this one.
const wide = (1n << 54n) + 7n;
add("wide", {kind: 3, size: wide});
tuple("twins", 32, ["wide", "wide"]);
add("open", array(limited, 0, 40, -1));

const at = 21, stored = 1 << at;
const plans = [
  ["negative", -1, 0], ["signed minimum", -(1n << 63n), 0], ["one past", types.length, 0], ["wide low word", (1n << 32n) + 13n, 0],
  ...Object.entries({
    int: 8, coded: 0, grow: 24, text: 24, limited: 40, fixed: 32, ref: 8, plain: 16, image: 24, holder: 60, padded: 68, deep: 76,
    tail: 32, "nested tail": 40, shrinking: 32, owner: 52, "empty owner": 0, owned: 60, empty: 4,
    pair: 9, mixed: 96, unit: 0, small: 9, large: 92, regions: 40, flagged: 24, "no variants": 7,
    message: 24, run: 32, runs: 56, undeclared: 77, odd: -5, shorter: 22,
  }).map(([name, result]) => [name, name, result]),
  ["wide after reset", "wide", wide, [["wide", stored, 3, undefined, 7], ["int", stored, 0, undefined, -7]]],
  ["shared wide child", "twins", 2n * wide],
  // An open array ignores its element. A valid frame hit agrees with
  // clearing the complete memo word, even if the image bits say false.
  ...["text", "open"].flatMap(name => [
    [name + " warm", name, 24, [[name, stored | (1 << 2), undefined, undefined, 24]]],
    [name + " cold", name, 24, [[name, 0, undefined, undefined, 24]]],
    [name + " stale image", name, name === "text" ? 16 : 40, [[name, 1 << 2]]],
  ]),
  // A stored size wins even when a fresh one would differ.
  ["wrong frame for open array", "open", 5, [["open", stored, undefined, undefined, 5]]],
  ["stored", "holder", 5, [["holder", stored, undefined, undefined, 5]]],
  ["stored negative", "deep", -7, [["deep", stored, undefined, undefined, -7]]],
  ["foreign tag", "holder", 60, [["holder", stored, 3, undefined, 5]]],
  ["inner hit", "holder", 136, [["image", stored, undefined, undefined, 100]]],
  ["inner component", "owner", 1020, [["tail", stored, undefined, undefined, 1000]]],
  ["keeps other bits", "plain", 16, [["plain", 0xe0000000]]],
  ["stale image", "plain", 24, [["plain", 2 << 2]]],
  ["stale run", "grow", 24, [["grow", 2 << 4]]],
  ["stale tail", "tail", 40, [["tail", 1 << 24]]],
  ["stale width", "regions", 32, [["regions", 1 << 20, undefined, 0]]],
];
const cases = plans.map(([label, name, result, initial = []]) => {
  const key = typeof name === "string" ? names[name] : name;
  const start = initial.map(([type, flags, tag = names[type], width, frame]) => [names[type], flags, tag, width, frame]);
  const memo = new Map(start.map(([i, flags, tag, width, frame]) => [i, {tag, flags: flags >>> 0, width, frame: frame === undefined ? frame : BigInt(frame)}]));
  const old = new Map(memo);
  const answer = model(types, nodes, memo).frame(typeof key === "bigint" ? (key < 0n ? -1 : types.length) : key);
  assert.equal(answer, BigInt(result), label);
  const writes = [...memo].filter(([i, e]) => e !== old.get(i)).map(([i, e]) => [i, e.flags, e.tag, e.width, e.frame]);
  return [label, key, result, writes, start];
});

exercise(original, index, types, nodes, cases);

// Cold.table copies the 24 ordinary fields and zeroes the tag, flags,
// frame and width in every row. Compare a cold run, a hit on its output
// and a fresh run on that output, including every descendant's writes.
const cleared = types.map((_, i) => [i, 0, 0, 0, 0n]);
const published = Object.entries(names).map(([name, key]) => {
  const memo = new Map(cleared.map(([i, flags, tag, width, frame]) => [i, {flags, tag, width, frame}]));
  const answer = model(types, nodes, memo).frame(key);
  const {tag, flags, frame} = memo.get(key);
  assert.equal(tag, key, name);
  assert.ok(flags & stored, name);
  assert.equal(frame, answer, name);
  const writes = [...memo].map(([i, e]) => [i, e.flags, e.tag, e.width, e.frame]);
  return ["fresh " + name, key, answer, writes, cleared, true];
});
exercise(original, index, types, nodes, published);
console.log("cc_frame_size", published.length, "cold, warm and recomputed frames with exact memory");

// The helper reads the kind of its type first, and reserves the widest form
// of an encoded integer without any write.
function fresh(query, name) {
  const memo = new Map();
  const answer = model(types, nodes, memo)[query](names[name] ?? -1);
  return [answer, [...memo].map(([i, e]) => [i, e.flags, e.tag, e.width, e.frame])];
}
const parts = ["negative", ...Object.keys(names)].map(name => [name, names[name] ?? -1, ...fresh("component", name), []]);
assert.deepEqual(fresh("component", "coded"), [10n, []]);
exercise(original, helper, types, nodes, parts);
// An edit of the helper makes it return a number, or the frame of a type.
altered(original, helper, types, nodes, parts, changed.map(([name, start, before, after, result]) =>
  [name, start, before, after, ...typeof result === "string" ? fresh("frame", result) : [result, []]]));
// Every edit gives a different answer or different writes, never a trap.
altered(original, index, types, nodes, cases, edits.map(([name, start, before, after, result, change]) => {
  const [, , , writes] = cases.find(c => c[0] === name);
  return [name, start, before, after, result, change === null ? writes : change];
}));
console.log("cc_frame_size", index, cases.length + parts.length, "cases twice with exact memory, aliases and stack,", edits.length + changed.length, "changed outcomes");
