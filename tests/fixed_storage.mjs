// Exercise cc_fixed_storage and same-length changes to copies of its body.
import {altered, exercise, load} from "./memo_harness.mjs";

const {index, edits, original} = load(process.argv[2]);
const variable = 1, limited = 2, grow = 3, shrink = 4;
const array = (mode, element, count = 0) => ({kind: 5, mode, element, count});
const field = (type, next = -1, flags = 0n) => ({kind: 4, type, next, flags});
const nodes = [
  {kind: 5, first: 1}, field(0, 2), field(1, 3, 1n << 19n), field(2),
  {kind: 5, first: 5}, field(0, 6), field(1, 7), field(2),
  field(4, 9), field(0),
  {kind: 5, first: -1},
  {kind: 5, first: 12}, field(5, 13), field(6, 14), field(0),
];
const types = [
  {kind: 3}, {kind: 3, storage: 1}, {kind: 2}, {kind: 7, length: 0}, {kind: 7},
  array(0, 0), array(limited, 0, 3), array(limited, 0, -1), array(grow, 0), array(variable, 0),
  array(limited, 0, 0),
  {kind: 8, declaration: 0}, {kind: 8, declaration: 4}, {kind: 13, first: 8},
  {kind: 9, declaration: 0}, {kind: 9, declaration: 0, flags: 1n << 31n},
  {kind: 8, declaration: 10}, {kind: 8}, array(0, 12), {kind: 8, declaration: 11},
  array(limited, 1, 2), array(shrink, 0), {kind: 13, first: 1}, {kind: 13, declaration: 4},
];

// The answer occupies bits 12 and 13 as code 1 for false and 2 for true.
const no = 1 << 12, yes = 2 << 12, both = 3 << 12;
const keep = 0xa0000fff;
const cases = [
  ["negative", -1, 1], ["signed minimum", -(1n << 63n), 1], ["one past", types.length, 1],
  ["wide low word", (1n << 32n) + 1n, 1], ["signed maximum", (1n << 63n) - 1n, 1],
  ["integer", 0, 1, [[0, yes]]], ["encoded integer", 1, 0, [[1, no]]], ["scalar", 2, 1, [[2, yes]]],
  ["relative reference", 3, 0, [[3, no]]], ["pointer", 4, 1, [[4, yes]]],
  ["fixed array", 5, 1, [[0, yes], [5, yes]]],
  ["limited array", 6, 1, [[0, yes], [6, yes]]], ["empty limited array", 10, 1, [[0, yes], [10, yes]]],
  ["open limited array", 7, 0, [[7, no]]],
  ["grow array", 8, 0, [[8, no]]], ["shrink array", 21, 0, [[21, no]]], ["variable array", 9, 0, [[9, no]]],
  ["array of encoded", 20, 0, [[1, no], [20, no]]],
  ["struct skips padding", 11, 1, [[0, yes], [2, yes], [11, yes]]],
  ["struct stops at false", 12, 0, [[0, yes], [1, no], [12, no]]],
  ["tuple", 13, 1, [[0, yes], [4, yes], [13, yes]]],
  ["tuple skips padding", 22, 1, [[0, yes], [2, yes], [22, yes]]],
  ["tuple ignores its declaration", 23, 1, [[23, yes]]],
  ["enum", 14, 1, [[0, yes], [2, yes], [14, yes]]], ["variable enum", 15, 0, [[15, no]]],
  ["empty struct", 16, 1, [[16, yes]]], ["undeclared struct", 17, 1, [[17, yes]]],
  ["nested false", 18, 0, [[0, yes], [1, no], [12, no], [18, no]]],
  ["shared element", 19, 1, [[0, yes], [5, yes], [6, yes], [19, yes]]],
  // A stored code wins even when a fresh answer would differ.
  ["stale false", 0, 0, [], [[0, no]]], ["stale true", 12, 1, [], [[12, keep + yes]]],
  ["code three", 0, 0, [], [[0, both]]], ["child hit", 5, 0, [[5, no]], [[0, keep + no]]],
  ["keeps unrelated bits", 0, 1, [[0, keep + yes]], [[0, keep]]],
  ["foreign tag", 0, 1, [[0, yes]], [[0, keep + no, 5]]],
];

exercise(original, index, types, nodes, cases);
altered(original, index, types, nodes, cases, edits);
console.log("cc_fixed_storage", index, cases.length, "cases twice with exact memory, aliases and stack,",
            edits.length, "changed outcomes");
