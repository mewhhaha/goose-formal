// Compare cc_relative_tail_struct with a separate model of its answer and of
// every cache write that its callees make, in full memory.
import assert from "node:assert/strict";
import {model} from "./layout_model.mjs";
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
  assert.equal(Number(model(types, nodes, memo).tail(typeof key === "bigint" ? (key < 0n ? -1 : types.length) : key)), result, label);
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
