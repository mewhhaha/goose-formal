// Exercise private codegen helpers at their real Wasm32 entry points.
// Field offsets are from the pinned Goose layouts, independent of receipts.
import assert from "node:assert/strict";

const min = -(1n << 63n);
const dispatch = 1n << 33n;
const badIndex = /unreachable|unexpected import call/;

export function codegenQuery(name, call, programTables) {
  let count = 0, faults = 0;
  function expect(invoke, expected) {
    if (expected === undefined) {
      assert.throws(invoke, badIndex);
      faults++;
    } else {
      assert.equal(invoke(), expected);
      count++;
    }
  }

  if (name === "cg_borrowed_sequence") {
    const types = [7, 6, 8, 0, -1, 7n + (1n << 32n)].map(kind => ({kind}));
    const nodes = [{kind: 6, type: -1}, {kind: 5, type: -1}];
    for (const type of [-2147483648, -1, ...types.keys(), types.length]) {
      for (const kind of [17, 22, 23, 21, 18, 19, -1]) {
        for (const symbol of [-1, 0, 1, 2147483647]) {
          for (const integer of [23, 51, 24]) nodes.push({kind, type, symbol, integer});
        }
      }
    }
    const {p, readOnly} = programTables(nodes, types, []);
    readOnly(() => {
      for (const [i, n] of nodes.entries()) {
        const borrowed = [7, 6].includes(types[n.type]?.kind) || [17, 22, 23].includes(n.kind) ||
          n.kind === 21 && nodes[n.symbol]?.kind === 6 || n.kind === 18 && [23, 51].includes(n.integer);
        expect(() => call(p, BigInt(i)), +borrowed);
      }
      for (const i of [min, -1n, BigInt(nodes.length), 1n << 32n]) expect(() => call(p, i));
    });
  } else if (name === "cg_terminal") {
    const marker = 1n << 36n;
    const inert = new Set([3, 43, 12, 13, 15, 16, 14, 17]);
    const nodes = [];
    for (const kind of [...inert, 7, 37, 10, 36]) {
      for (const flags of [marker, 0n]) nodes.push({kind, flags, left: -1, right: -1});
    }
    const ids = [-2147483648, -1, ...nodes.keys(), 2147483647];
    for (const kind of [37, 10, 36, 33, 34, 35, 3, 7]) {
      for (const flags of [marker, 0n]) {
        for (const [i, left] of ids.entries()) nodes.push({kind, flags, left, right: ids.at(-i - 1)});
      }
    }
    const {p, readOnly} = programTables(nodes, [], []);
    function diverges(id) {
      if (id < 0) return 0;
      const n = nodes[id];
      if (!n) return;
      return +(!!(n.flags & marker) && !inert.has(n.kind));
    }
    function terminal(id) {
      if (id < 0) return 0;
      const n = nodes[id];
      if (!n) return;
      if (diverges(id) || [33, 34, 35].includes(n.kind)) return 1;
      if (n.kind === 37) return diverges(n.left);
      if (n.kind === 10 || n.kind === 36) return diverges(n.right);
      return 0;
    }
    readOnly(() => {
      for (const i of [min, -1n, ...nodes.keys(), nodes.length, 1n << 32n]) {
        expect(() => call(p, BigInt(i)), terminal(i));
      }
    });
  } else if (name === "cg_fresh_aggregate_expr") {
    const types = [{kind: 10, element: 17}, {kind: 9, element: 17}, {kind: 10, element: -1}];
    const nodes = [-1, 0, 1, 2, types.length].map((type, i) => ({type, kind: 7, flags: i === 1 ? 8n : 0n}));
    const symbols = [];
    for (const flags of [0n, 1n, 65n]) {
      for (const node of [-1, 0, 1, 1n << 32n]) {
        for (const type of [-1, 0, 1, 2, types.length]) symbols.push({flags, node, type});
      }
    }
    for (const type of [-1, 17]) {
      for (const flags of [0n, dispatch]) {
        for (const kind of [20, 26, 19]) {
          for (const left of [0, 1, 2, 3, 4, -1]) nodes.push({kind, type, flags, symbol: -1, left});
          for (const symbol of [...symbols.keys(), symbols.length]) nodes.push({kind, type, flags, symbol});
        }
      }
    }
    function answer(i, id) {
      if (i < 0) return 0;
      const n = nodes[i];
      if (!n) return;
      if (BigInt(n.type) !== id) return 0;
      if (n.kind === 26) return 1;
      if (n.kind !== 20 || (n.flags & dispatch)) return 0;
      let ty;
      if (n.symbol < 0) {
        if (!nodes[n.left]) return;
        ty = types[nodes[n.left].type];
      } else {
        const s = symbols[n.symbol];
        if (!s) return;
        if ((s.flags & 65n) !== 1n || s.node < 0) return 0;
        if (!nodes[s.node]) return;
        if (nodes[s.node].flags & 8n) return 0;
        ty = types[s.type];
      }
      return +(ty?.kind === 10 && BigInt(ty.element) === id);
    }
    const {p, readOnly} = programTables(nodes, types, symbols);
    readOnly(() => {
      for (const i of [min, -1n, ...nodes.keys(), nodes.length, 1n << 32n]) {
        for (const id of [-1n, 17n, 18n, (1n << 32n) + 17n]) {
          expect(() => call(p, BigInt(i), id), answer(i, id));
        }
      }
    });
  } else {
    assert(["cg_temp_node_pins", "cg_call_sroa_return"].includes(name));
    const pin = name === "cg_temp_node_pins";
    const pins = [0, 1, 2, 128, 255];
    const returns = [-1, 0, 1, 7, 2147483647];
    const types = [{kind: 10, element: 17}, {kind: 9, element: 17}, {kind: 10, element: -1}];
    const nodes = [], symbols = [], lookup = [];
    for (const flags of [0n, 1n, 65n, 64n, -1n]) {
      for (const type of [-1, 0, 1, 2, types.length]) {
        for (const first of [-2147483648, -1, ...pins.keys(), pins.length, 2147483647]) {
          symbols.push({flags, type});
          lookup.push({first});
        }
      }
    }
    // A real symbol can be missing from the backend's lookup table.
    symbols.push({flags: 1n, type: 0});
    for (const symbol of [-2147483648, -1, ...symbols.keys(), symbols.length]) {
      for (const kind of [19, 20]) {
        for (const flags of [dispatch, 0n]) {
          for (const type of [-1, 17]) nodes.push({symbol, kind, flags, type});
        }
      }
    }
    const {p, c: m, rows, readOnly} = programTables(nodes, types, symbols);
    rows(130, 1201, 8, lookup, [["first", 0, 32]], m);
    if (pin) rows(242, 1237, 1, pins.map(value => ({value})), [["value", 0, 8]], m);
    else rows(126, 1237, 103, returns.map(slot => ({slot})), [["slot", 67, 32]], m);
    function answer(i) {
      const no = pin ? 0 : 0n;
      const n = nodes[i];
      if (i < 0 || !n && pin) return no;
      if (!n) return;
      if (n.kind !== 20) return no;
      if (n.flags & dispatch) return pin ? 1 : no;
      if (n.symbol < 0) return no;
      const s = symbols[n.symbol];
      if (!s) return;
      if ((s.flags & (pin ? 1n : 65n)) !== 1n) return no;
      const index = lookup[n.symbol]?.first ?? -1;
      if (pin) return +(pins[index] !== 0);
      if (index >= returns.length) return;
      if (index < 0 || returns[index] <= 0) return no;
      const ty = types[s.type];
      return ty?.kind === 10 && ty.element === n.type ? BigInt(returns[index]) : no;
    }
    readOnly(() => {
      for (const i of [min, -1n, ...nodes.keys(), nodes.length, 1n << 32n]) {
        expect(() => call(p, m, BigInt(i)), answer(i));
      }
    });
  }
  console.log(name, "passed", count, "codegen decisions and", faults, "faults");
}

// Expected widths are specified with each fixture independently of
// the size helper. Two array pairs change answer when cg_wide changes.
export function arrayDisjoint(call, programTables, address) {
  const max = (1n << 63n) - 1n, high = 1n << 32n;
  const types = [];
  function add(kind, overrides = {}, narrow = overrides.size ?? 0n, wide = narrow) {
    return BigInt(types.push({kind, element: -1n, size: 0n, count: 0n, flags: 0n, array: 0n, storage: 0n,
                              ...overrides, widths: [narrow, wide]}) - 1);
  }
  add(6n); // slice
  add(3n, {count: 32n, size: 4n});
  add(3n, {count: 32n, size: 4n, flags: 1n});
  add(3n, {count: 32n, size: 4n, flags: high});
  add(3n, {count: 31n, size: 4n});
  add(3n, {count: 32n, size: 4n, storage: 1n}, 8n);
  add(3n, {count: 32n, size: 8n});
  add(3n, {count: min, size: 4n, flags: min});
  add(3n, {count: max, size: 4n, flags: max});
  add(3n + high, {size: 4n, flags: 1n});
  add(3n + high, {size: 4n});
  add(10n, {size: 1n}, 8n);
  add(5n, {size: 7n, array: 1n});
  const owner = add(5n, {size: 7n, array: 1n}, 24n, 48n);
  const small = add(5n, {size: 24n, array: 2n});
  const large = add(5n, {size: 48n});
  add(5n, {count: -1n, array: 2n}, 24n, 48n);
  add(10n, {size: 8n});
  add(8n, {}, 1n);
  add(8n, {size: 1n});
  add(9n, {}, 1n);
  add(9n, {}, 1n);
  add(6n, {size: 2n});
  add(7n);
  add(7n, {flags: 1n});
  const wrappers = types.map((_, element) => add(5n, {element: BigInt(element)}));
  for (const element of [min, -1n, high, max, BigInt(types.length + 5)]) add(5n, {element});
  add(5n + high, {element: 1n});
  let cases = 0, hits = 0;
  for (const n of [0, 13, types.length - 1, types.length]) {
    const {p, bytes, readOnly} = programTables([], types.slice(0, n), []);
    const ids = [min, -1n, ...Array.from({length: n + 1}, (_, i) => BigInt(i)), high, max];
    const valid = i => i >= 0n && i < n;
    for (const w of [0, 1]) {
      bytes[address] = w;
      function expected(i, j) {
        if (!valid(i) || !valid(j)) return false;
        const x = types[i], y = types[j];
        if (x.kind !== 5n || y.kind !== 5n) {
          return (x.kind === 5n && y.kind === 6n) || (x.kind === 6n && y.kind === 5n);
        }
        if (!valid(x.element) || !valid(y.element) || x.element === y.element) return false;
        const a = types[x.element], b = types[y.element];
        if (a.kind !== b.kind || a.widths[w] !== b.widths[w]) return true;
        if (a.kind === 8n || a.kind === 9n) return true;
        return a.kind === 3n && (a.count !== b.count || ((a.flags ^ b.flags) & 1n) !== 0n);
      }
      readOnly(() => {
        for (const i of ids) for (const j of ids) {
          const result = call(p, i, j);
          assert.equal(result, Number(expected(i, j)), `type pair ${i}, ${j} at length ${n}, wide ${w}`);
          hits += result;
          cases++;
        }
        if (n === types.length) {
          assert.equal(call(p, wrappers[owner], wrappers[small]), w);
          assert.equal(call(p, wrappers[owner], wrappers[large]), 1 - w);
        }
      });
    }
  }
  console.log(`cg_hoist_array_types_disjoint passed ${cases} returns, including ${hits} positive decisions`);
}
