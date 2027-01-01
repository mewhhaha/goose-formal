import assert from "node:assert/strict";

// A returned record arrives as the last argument, the address to fill.
// These layouts are written out here, independently of the captured ones.
const examples = ["make", "either", "merge", "settle"];
const names = [...examples, "life_isl_make_alt", "life_merged", "life_isl_shift_val", "parse_rebase_node"];
const i32 = [0, 1, -1, 2, 77, -78, 2147483647, -2147483648];
const layouts = {
  Node: {integer: [0, 8], flags: [8, 8], kind: [16, 4], token: [20, 4], first: [24, 4], last: [28, 4],
         next: [32, 4], left: [36, 4], right: [40, 4], third: [44, 4], type_id: [48, 4], symbol: [52, 4],
         scope: [56, 4], aux: [60, 4]},
  Span: {from: [0, 4], size: [4, 4], tag: [8, 8], open: [16, 1], last: [17, 1]},
  LifeAlt: {root: [0, 4], from: [4, 4], target_type: [8, 4], bound: [12, 4], next: [16, 4], component: [20, 4],
            exact: [24, 1], slotread: [25, 1], byteview: [26, 1]},
  LifeIslAlt: {root: [0, 4], from: [4, 4], target_type: [8, 4], bound: [12, 4], component: [16, 4], flags: [20, 1]},
  LifeIslVal: {type_id: [0, 4], place: [4, 4], refs: [8, 4], contents: [12, 4], self_pools: [16, 4],
               relative_roots: [20, 4], tuple_first: [24, 4], tuple_count: [28, 4], element_array: [32, 4],
               reached: [36, 4], readonly: [40, 1]},
};
const size = layout => Math.max(...Object.values(layout).map(([at, width]) => at + width));

export function buildsRecord(name, signature) {
  return names.includes(name) && Boolean(signature.built);
}

export function builtRecords(name, call, memory, stack, scratch = 0) {
  const bytes = Buffer.from(memory.buffer);
  const base = bytes.length - 4096;
  const a = base + 11, b = base + 111, dest = base + 211;
  const [result, input] = examples.includes(name) ? ["Span", "Span"] : {
    life_isl_make_alt: ["LifeAlt", "LifeIslAlt"], life_merged: ["LifeAlt", "LifeAlt"],
    life_isl_shift_val: ["LifeIslVal", "LifeIslVal"], parse_rebase_node: ["Node", "Node"]}[name];
  const local = ["merge", "settle", "life_merged", "life_isl_shift_val", "parse_rebase_node"].includes(name);
  // The receipt names the frame, and the test exports where it starts.
  assert(!local || stack && scratch >= size(layouts[result]));
  const top = stack?.value;
  let calls = 0, framed = false;
  const put = (at, v) => {
    for (const [field, [offset, width]] of Object.entries(layouts[input])) {
      if (width === 8) bytes.writeBigInt64LE(v[field], at + offset);
      else if (width === 4) bytes.writeInt32LE(v[field], at + offset);
      else bytes[at + offset] = v[field];
    }
  };
  const got = at => Object.fromEntries(Object.entries(layouts[result]).map(([field, [offset, width]]) => [field,
    width === 8 ? bytes.readBigInt64LE(at + offset) : width === 4 ? bytes.readInt32LE(at + offset) : bytes[at + offset]]));
  // Only the bytes of the result and the function's own frame may change.
  const check = (args, expected) => {
    bytes.fill(0x67, base);
    args.records?.forEach(([where, v]) => put(where, v));
    const before = Buffer.from(bytes);
    assert.equal(call(...args.values, dest), dest);
    assert.deepEqual(got(dest), expected);
    assert.equal(stack?.value, top);
    before.copy(bytes, dest, dest, dest + size(layouts[result]));
    if (scratch) {
      framed ||= !bytes.subarray(top, top + scratch).equals(before.subarray(top, top + scratch));
      before.copy(bytes, top, top, top + scratch);
    }
    assert(bytes.equals(before));
    calls++;
  };
  const values = [];
  for (const [i, from] of i32.entries()) for (const open of [0, 1]) for (const last of [0, 1])
    values.push({from, size: i32[(i * 3 + open) % 8], tag: BigInt(from) * 5n + BigInt(last), open, last});
  if (name === "make") for (const x of i32) for (const open of [0, 1]) for (const tag of [0n, -1n, 1n << 62n])
    check({values: [x, open, tag]}, {from: x, size: 0, tag, open, last: 0});
  if (name === "either") for (const x of i32) for (const y of i32) for (const tag of [0n, 3n, -8n])
    check({values: [x, y, tag]}, {from: 7, size: Math.max(x, y), tag, open: 0, last: Number(x === y)});
  if (name === "merge") for (const x of values) for (const y of values) {
    const out = {from: x.from === y.from ? x.from : -1, size: Math.max(x.size, y.size), tag: x.tag === y.tag ? x.tag : 0n,
                 open: x.open & y.open, last: x.last | y.last};
    check({records: [[a, x], [b, y]], values: [a, b]}, out);
  }
  if (name === "settle") for (const x of values) for (const limit of i32) {
    const out = {...x};
    if (out.size > limit) { out.size = limit; out.last = 0; }
    if (out.last) out.from = limit; else out.open = 1;
    check({records: [[a, x]], values: [a, limit]}, out);
  }
  if (name === "life_isl_make_alt") for (const flags of [...Array(16).keys(), 128, 255]) for (const x of i32) {
    const y = i32[(flags * 3 + 1) % 8], tt = i32[(flags + 5) % 8];
    check({records: [[a, {root: 5, from: 6, target_type: 7, bound: x, component: 8, flags}]],
           values: [a, BigInt(x), BigInt(y), tt, y]},
          {root: x, from: y, target_type: tt, bound: x, next: -1, component: y,
           exact: flags & 1, slotread: flags >> 1 & 1, byteview: flags >> 2 & 1});
  }
  if (name === "life_merged") {
    const alts = [];
    for (let k = 0; k < 40; k++) {
      const v = n => i32[(k * n + (k >> 3)) % 8];
      alts.push({root: v(1), from: v(3), target_type: v(5), bound: v(7), next: v(1), component: v(3),
                 exact: k & 1, slotread: k >> 1 & 1, byteview: k >> 2 & 1});
    }
    const same = (x, y) => x === y ? x : -1;
    for (const x of alts) for (const y of alts) {
      check({records: [[a, x], [b, y]], values: [a, b]},
            {root: x.root, from: same(x.from, y.from), target_type: same(x.target_type, y.target_type),
             bound: Math.max(x.bound, y.bound), next: x.next, component: same(x.component, y.component),
             exact: x.exact & y.exact, slotread: x.slotread & y.slotread, byteview: x.byteview | y.byteview});
    }
  }
  if (name === "life_isl_shift_val") {
    // Every offset keeps each sum in range, as the entry condition asks.
    const fields = Object.keys(layouts.LifeIslVal);
    const starts = [0, 1, -1, 2, 77, -78, 2147480000, -2147483648];
    for (let k = 0; k < 64; k++) for (const [ty, set, tup] of [[0, 0, 0], [5, 9, 3], [3647, 3600, -4], [-7, -1, 3647]]) {
      const x = Object.fromEntries(fields.map((f, i) => [f, f === "readonly" ? k * 4 + 3 : starts[(k * (2 * i + 1) + i + (k >> 3)) % 8]]));
      // The first tuple only moves when there is one. Any other value stays.
      if (x.tuple_count > 0 && x.tuple_first === -2147483648) x.tuple_first = -78;
      const out = {...x};
      for (const f of ["type_id", "element_array", "reached"]) if (x[f] >= 0) out[f] = x[f] + ty;
      for (const f of ["place", "refs", "contents", "self_pools", "relative_roots"]) if (x[f] > 0) out[f] = x[f] + set;
      if (x.tuple_count > 0) out.tuple_first = x.tuple_first + tup;
      check({records: [[a, x]], values: [a, ty, set, tup]}, out);
    }
  }
  if (name === "parse_rebase_node") {
    // Name nodes use the integer as a qualifier only when aux is present.
    // A block with a deferred body stores a token index in its left field.
    const rebase = (i, by) => i < 0 ? i : i + by;
    const offsets = [[0, 0], [17, 91], [-39, 13], [2147483600, -2147483648]];
    for (const kind of [1, 3, 11, 13, 17, 38, 0, -1]) for (const aux of [-1, 30])
      for (const flags of [1n << 41n, (1n << 42n) + 1n]) for (const integer of [-1n, (1n << 60n) + 3n])
        for (const [tb, nb] of offsets) {
          const index = i => [-2147483648, -9, -1, 0, 37, 1][(i + calls) % 6];
          const x = {integer, flags, kind, token: index(0), first: index(1), last: index(2), next: index(3),
                     left: index(4), right: index(5), third: index(0), type_id: 2147483647, symbol: -14, scope: index(2), aux};
          const token = kind === 1 || (kind === 11 && Boolean(flags & (1n << 42n)));
          const qualified = (kind === 17 || kind === 38) && aux >= 0;
          const out = {...x};
          for (const f of ["token", "scope"]) out[f] = rebase(x[f], tb);
          for (const f of ["first", "last", "next", "right", "third"]) out[f] = rebase(x[f], nb);
          out.left = rebase(x.left, token ? tb : nb);
          if (token || qualified || (kind === 3 && integer >= 0n)) out.integer += BigInt(tb);
          if (kind === 1 || ((kind === 3 || kind === 13) && aux >= 0)) out.aux += tb;
          check({records: [[a, x]], values: [a, BigInt(tb), BigInt(nb)]}, out);
        }
  }
  assert(calls);
  assert.equal(framed, local);
  console.log(name, "passed", calls, "calls that return a record");
}
