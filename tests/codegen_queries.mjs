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
