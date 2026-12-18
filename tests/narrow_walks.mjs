import assert from "node:assert/strict";

const min = -(2 ** 31), max = 2 ** 31 - 1;

export function lifetimeWalk(name, call, programTables) {
  let hits = 0, misses = 0, faults = 0;
  const byByte = name === "life_has_bytes";
  function check(alts, starts, roots) {
    const {c, rows, readOnly} = programTables([], [], []);
    if (roots) rows(64, null, 63, roots, [["classFrame", 52, 32]], c);
    rows(160, null, 37, starts.map(first => ({first})), [["first", 0, 32]], c);
    rows(184, null, 27, alts, [["next", 16, 32], ["root", 0, 32], ["byteview", 26, 8]], c);
    function expect(k) {
      let i = starts[k];
      if (i === undefined) return;
      for (let n = 0; i >= 0; n++) {
        assert(n <= alts.length, "cyclic test input");
        const row = alts[i];
        if (!row) return;
        if (roots) {
          if (!roots[row.root]) return;
          if (roots[row.root].classFrame >= 0) return 1;
        } else if (byByte ? row.byteview : row.root) return 1;
        i = row.next;
      }
      return 0;
    }
    readOnly(() => {
      for (const k of [-1, starts.length, 2 ** 32, ...starts.keys()]) {
        const wanted = expect(k);
        if (wanted === undefined) {
          assert.throws(() => call(c, BigInt(k)), /unexpected import call abort/);
          faults++;
        } else {
          assert.equal(call(c, BigInt(k)), wanted);
          if (wanted) hits++;
          else misses++;
        }
      }
    });
  }
  if (name === "life_has_class_root") {
    const visit = (roots, alts, starts) => check(alts, starts, roots);
    visit([], [], [min, -1, 0, 1, max]);
    for (const classFrame of [min, -1, 0, 1, max]) {
      const roots = [{classFrame: -1}, {classFrame}, {classFrame: 0}];
      for (const root of [min, -1, 0, 1, 2, 3, max]) {
        // Bad roots and links behind a hit must remain unread.
        visit(roots, [{root: 1, next: 1}, {root, next: min}, {root: 2, next: max}, {root: 0, next: 0}],
              [min, -1, 0, 1, 2, 3, 4, max]);
      }
      const alts = Array.from({length: 512}, (_, j) => ({root: j ? 0 : 1, next: j - 1}));
      visit(roots, alts, [min, -1, 0, 7, 127, 511, 512]);
    }
  } else {
    check([], []);
    const starts = [min, -128, -1, 0, 1, 2, 3, 4, max];
    check([], starts);
    for (const root of [min, -1, 0, 1, max]) for (const byteview of [0, 1]) {
      const hit = next => ({next, root, byteview});
      check([hit(max), hit(min), {root: 0, byteview: 0, next: 1}, hit(2)], starts);
      for (const size of [1, 7, 64, 512]) {
        const alts = Array.from({length: size}, (_, i) => ({next: i - 1, root: 0, byteview: 0}));
        alts[0] = hit(-1000);
        check(alts, [min, -1, 0, size - 1, size, max]);
      }
    }
  }
  console.log(name, "passed", hits, "hits,", misses, "misses and", faults, "out-of-bounds cases");
}

export function initializer(name, call, programTables) {
  const child = name === "cg_record_initializer";
  let found = 0, missing = 0, faults = 0;
  function check(nodes, starts, keys) {
    const {p, readOnly} = programTables(nodes, [], []);
    function lookup(record, key) {
      if (child && record < 0n) return -1n;
      const head = nodes[record];
      if (!head) return;
      let j = head.first;
      for (let n = 0; j >= 0; n++) {
        assert(n <= nodes.length, "cyclic initializer input");
        const row = nodes[j];
        if (!row) return;
        if (BigInt(row.symbol) === key) return BigInt(child ? row.right : j);
        j = row.next;
      }
      return -1n;
    }
    readOnly(() => {
      for (const record of starts) for (const key of keys) {
        const wanted = lookup(record, key);
        if (wanted === undefined) {
          assert.throws(() => call(p, record, key), /unexpected import call abort/);
          faults++;
        } else {
          assert.equal(call(p, record, key), wanted);
          if (wanted === -1n) missing++;
          else found++;
        }
      }
    });
  }
  const starts = [-(1n << 63n), -1n, 0n, 1n, 2n, 1n << 32n];
  const keys = [-(1n << 63n), BigInt(min), -1n, 0n, 1n, BigInt(max), 0xffffffffn, (1n << 32n) + 1n];
  check([], starts, keys);
  for (const first of [min, -1, 0, 1, 2, max]) {
    for (const symbol of [min, -1, 0, 1, max]) {
      check([{first, symbol, right: min, next: -1}, {first: 2, symbol, right: max, next: 0},
             {first: 1, symbol: 1, right: -17, next: max}], starts, keys);
    }
  }
  for (const length of [3, 32, 512]) {
    const nodes = Array.from({length}, (_, j) => ({
      first: length - 1, symbol: j === 0 ? min : j % 3, right: -j - 4, next: j - 1,
    }));
    check(nodes, [0n, BigInt(length - 1)], keys);
  }
  console.log(name, "passed", found, "selected values,", missing, "sentinels and", faults, "faults");
}

export function declDiverges(call, programTables) {
  const bit = 1n << 36n;
  const excluded = new Set([3, 43, 12, 13, 14, 15, 16, 17]);
  const diverges = row => (row.flags & bit) !== 0n && !excluded.has(row.kind);
  let hits = 0, misses = 0, faults = 0;
  function check(nodes, starts) {
    const {p, readOnly} = programTables(nodes, [], []);
    function lookup(index) {
      if (index < 0n) return 0;
      const decl = nodes[index];
      if (!decl) return;
      if (diverges(decl)) return 1;
      let j = decl.right;
      for (let n = 0; j >= 0; n++) {
        assert(n <= nodes.length, "cyclic value list");
        if (!nodes[j]) return;
        if (diverges(nodes[j])) return 1;
        j = nodes[j].next;
      }
      return 0;
    }
    readOnly(() => {
      for (const index of starts) {
        const wanted = lookup(index);
        if (wanted === undefined) {
          assert.throws(() => call(p, index), /unexpected import call abort/);
          faults++;
        } else {
          assert.equal(call(p, index), wanted);
          if (wanted) hits++;
          else misses++;
        }
      }
    });
  }
  const ordinary = {kind: 18, flags: 0n, right: -1, next: -1};
  check([], [-1n, 0n, 1n << 32n]);
  for (const flags of [0n, bit, bit >> 1n, bit << 1n, ~bit, -1n]) {
    const nodes = [];
    for (const kind of [min, -1, ...Array.from({length: 50}, (_, i) => i), max]) {
      const probe = {...ordinary, kind, flags};
      nodes.push({...probe, right: max});
      nodes.push({...ordinary, right: nodes.length + 1}, {...probe, next: max});
      nodes.push({...ordinary, right: nodes.length + 1}, probe);
    }
    check(nodes, [-(1n << 63n), -1n, ...nodes.map((_, i) => BigInt(i)), BigInt(nodes.length), 1n << 32n]);
  }
  for (const kind of [18, ...excluded]) {
    const nodes = Array.from({length: 512}, (_, i) => ({...ordinary, next: i - 1}));
    nodes[0] = {...ordinary, flags: bit, kind, next: min};
    nodes.push({...ordinary, right: 511}, {...ordinary, right: min}, {...ordinary, right: max});
    check(nodes, [512n, 513n, 514n]);
  }
  console.log("cg_decl_diverges passed", hits, "hits,", misses, "misses and", faults, "faults");
}

// Negative links terminate a walk. Negative children skip a read, and a
// successful test skips the next link even when that link would trap.
export function guardedWalk(name, call, programTables) {
  const namespace = name === "check_namespace_in";
  const record = name === "cg_record_has_self";
  let hits = 0, misses = 0, faults = 0;
  const wide = [-(1n << 63n), -1n, 0n, 1n, 2n, 3n, 1n << 32n, (1n << 63n) - 1n];
  function check(nodes, types, symbols, inputs) {
    const {p, readOnly} = programTables(nodes, types, symbols);
    const entries = namespace ? symbols : nodes;
    function search(input) {
      let i = input;
      if (!namespace) {
        if (record && i < 0n) return 0;
        const row = nodes[i];
        if (!row) return;
        if (record ? row.kind !== 26 : (row.flags & 16n) !== 0n) return 0;
        i = row.first;
      }
      for (let n = 0; i >= 0; n++) {
        assert(n < entries.length || !entries[i], "cycle in test data");
        const row = entries[i];
        if (!row) return;
        const id = namespace ? row.node : record ? row.right : row.type;
        if (id >= 0) {
          const child = record || namespace ? nodes[id] : types[id];
          if (!child) return;
          if (namespace && child.kind === 2) return BigInt(i);
          if (record && child.kind === 57) return 1;
          if (!namespace && !record && child.kind === 7n && child.element >= 0n) {
            if (!types[child.element]) return;
            if (types[child.element].kind === 6n) return 1;
          }
        }
        i = row.next;
      }
      return namespace ? -1n : 0;
    }
    readOnly(() => {
      for (const i of inputs) {
        const expected = search(i);
        if (expected === undefined) {
          assert.throws(() => call(p, i), /unexpected import call abort/);
          faults++;
        } else {
          assert.equal(call(p, i), expected);
          if (namespace ? expected >= 0n : expected) hits++;
          else misses++;
        }
      }
    });
  }
  if (namespace) {
    for (const node of wide) for (const next of wide.filter(x => x < 0n || x > 2n)) {
      check([{kind: 2}, {kind: 57}, {kind: 3}], [],
            [{node: -1n, next: 1n}, {node: 1n, next: 2n}, {node, next}], wide);
    }
  } else {
    for (const id of [min, -1, 0, 1, 2, 3, 4, 5, max]) {
      for (const element of record ? [0n] : wide) {
        for (const next of [min, -1, max]) {
          const nodes = [
            {kind: 26, flags: 1n, first: 1},
            {kind: 57, flags: 16n, first: max, right: min, type: -1, next: 2},
            {kind: 2, flags: 16n, first: max, right: 2, type: 0, next: 3},
            {kind: 26, flags: 0n, first: 3, right: id, type: id, next},
            {kind: 26, flags: 32n, first: -1},
          ];
          check(nodes, [{kind: 1n, element: 10n}, {kind: 7n, element}, {kind: 6n, element: -1n}],
                [], [...wide, 4n]);
        }
      }
    }
  }
  assert(hits && misses && faults);
  console.log(`${name} passed ${hits} hits, ${misses} misses and ${faults} failed reads`);
}
