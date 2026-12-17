// Independent decisions for the two lifetime paths that select a
// declared type, a class type, or a class pointee.
import assert from "node:assert/strict";

const min = -(1n << 63n);

function sameType(types, a, b) {
  if (BigInt(a) === BigInt(b)) return true;
  const x = types[a], y = types[b];
  if (!x || !y) return;
  if (x.kind !== y.kind) return false;
  switch (x.kind) {
    case 8: case 9: return x.declaration === y.declaration;
    case 3: return x.count === y.count && (x.flags & 1n) === (y.flags & 1n);
    case 4: return x.count === y.count;
    case 5: return x.array === y.array && x.element === y.element;
    case 6: case 7: return x.element === y.element;
    default: return true;
  }
}

function lifetimeTypes() {
  const types = [];
  for (const kind of [0, 3, 4, 5, 6, 7, 8, 9, 10]) {
    const first = {kind, declaration: -1, count: 32, flags: 2n, element: 1, array: 3};
    for (const delta of [{}, {declaration: 1}, {count: 64}, {flags: 3n}, {element: -1}, {array: 4}]) {
      types.push({...first, ...delta});
    }
  }
  return types;
}

export function lifetimeRoot(name, call, programTables) {
  const kill = name === "life_kill_matches_root";
  const types = lifetimeTypes();
  const symbols = [0n, 1n, 2n, 3n, -1n, 1n << 33n].map(flags => ({flags}));
  const frames = [{base: 1}, {base: -1}, {base: 1n << 32n}];
  const roots = [], classes = [];
  const choices = [-2147483648, -1, ...types.keys(), types.length];
  for (const type of choices) {
    // All non-selected pointers are invalid. Reading one is a test failure.
    roots.push({type, frame: 1, symbol: symbols.length, classFrame: -1, classRoot: -1});
    if (!kill) for (const symbol of [-1, ...symbols.keys(), symbols.length]) {
      roots.push({type, frame: 0, symbol, classFrame: -1, classRoot: -1});
    }
    const parent = classes.length;
    classes.push({parent: 0, type, pointee: types.length, index: 0});
    roots.push({classFrame: frames.length, classRoot: parent});
    for (const index of [-2147483648, 0, 1, 2147483647]) {
      const classRoot = classes.length;
      classes.push({parent: -1, type: types.length, pointee: type, index});
      for (const classFrame of frames.keys()) roots.push({classFrame, classRoot});
    }
  }
  roots.push({classFrame: frames.length, classRoot: 1}, {classFrame: 0, classRoot: -1},
             {classFrame: 0, classRoot: classes.length});
  const {p, c: l, rows, readOnly} = programTables([], types, symbols);
  // Lifetimes owns each array header inline.
  rows(64, null, 63, roots, [["symbol", 0, 32], ["frame", 4, 32], ["type", 12, 32],
                            ["classFrame", 52, 32], ["classRoot", 56, 32]], l);
  rows(88, null, 80, classes, [["index", 0, 32], ["parent", 4, 32], ["type", 8, 32],
                              ["pointee", 52, 32]], l);
  rows(256, null, 704, frames, [["base", 358]], l);

  function answer(id, ty) {
    if (kill && ty < 0) return true;
    const r = roots[id];
    if (!r) return;
    let candidate = r.type;
    if (r.classFrame >= 0) {
      const c = classes[r.classRoot];
      if (!c) return;
      if (c.parent >= 0) candidate = c.type;
      else {
        const f = frames[r.classFrame];
        if (!f) return;
        if (c.index >= f.base) return true;
        candidate = c.pointee;
      }
    }
    if (candidate < 0) return kill;
    if (kill) return sameType(types, candidate, ty);
    if (!types[candidate]) return;
    if (![6, 7].includes(types[candidate].kind)) return true;
    if (r.classFrame >= 0 || r.frame !== 0 || r.symbol < 0) return false;
    if (!symbols[r.symbol]) return;
    return !!(symbols[r.symbol].flags & 2n);
  }

  let ok = 0, traps = 0;
  readOnly(() => {
    for (const id of [-1, ...roots.keys(), roots.length, 1n << 32n]) {
      for (const ty of kill ? [min, ...choices, 1n << 32n] : [0]) {
        const expected = answer(id, ty);
        const invoke = () => kill ? call(p, l, BigInt(id), BigInt(ty)) : call(p, l, BigInt(id));
        if (expected === undefined) {
          assert.throws(invoke, /unreachable|unexpected import call/);
          traps++;
        } else {
          let result;
          try { result = invoke(); }
          catch (cause) { throw new Error(`unexpected trap at root ${id}, type ${ty}`, {cause}); }
          assert.equal(result, +expected, `root ${id}, type ${ty}`);
          ok++;
        }
      }
    }
  });
  console.log(name, "passed", ok, "root and type decisions and", traps, "faults");
}

// The root-class test reuses the type equality decision. A negative
// ID only compares equal to itself. An invalid read must still fault.
export function rootClass(call, programTables) {
  const types = lifetimeTypes();
  const symbols = [0n, 128n, 127n, 129n, -1n, 1n << 45n].map(flags => ({flags}));
  const roots = [];
  function add(type, symbol = -1, flags = 0, frame = 1) {
    roots.push({type, symbol, flags, frame});
  }
  add(0);
  for (const type of [-2147483648, -1, ...types.keys(), types.length]) add(type);
  for (const frame of [0, -1, 1]) for (const flags of [0, 1, 128, 255]) {
    for (const id of [-2147483648, -1, ...symbols.keys(), symbols.length]) add(3, id, flags, frame);
  }
  const {p, c: l, rows, readOnly, bytes} = programTables([], types, symbols);
  rows(64, null, 63, roots, [["symbol", 0, 32], ["frame", 4, 32], ["type", 12, 32], ["flags", 62, 8]], l);
  const a = 4099, b = 4143;
  function alt(at, id, bits) {
    bytes.writeInt32LE(id, at);
    for (let i = 0; i < 3; i++) bytes[at + 24 + i] = (bits >> i) & 1;
  }
  function decision(i, j) {
    const x = roots[i], y = roots[j];
    if (!x || !y) return;
    if (!i || !j || !x.frame || !y.frame) return i === j;
    if ((x.flags ^ y.flags) & 1) return false;
    if (x.type !== y.type) {
      if (x.type < 0 || y.type < 0) return false;
      const same = sameType(types, x.type, y.type);
      if (!same) return same;
    }
    for (const id of [x.symbol, y.symbol]) if (id >= 0) {
      if (!symbols[id]) return;
      if (symbols[id].flags & 128n) return x.symbol === y.symbol;
    }
    return true;
  }
  let ok = 0, traps = 0, skipped = 0;
  function exercise(i, j, x, y) {
    alt(a, i, x);
    alt(b, j, y);
    const expected = x === y ? decision(i, j) : false;
    if (expected === undefined) {
      assert.throws(() => call(p, l, a, b), /unreachable|unexpected import call/);
      ++traps;
    } else {
      assert.equal(call(p, l, a, b), Number(expected), `roots ${i} ${j}, flags ${x} ${y}`);
      if (x !== y) ++skipped;
      ++ok;
    }
  }
  const ids = [-1, ...roots.keys(), roots.length];
  const saved = [a, b].map(at => Buffer.from(bytes.subarray(at, at + 27)));
  readOnly(() => {
    for (const i of ids) for (const j of ids) exercise(i, j, 7, 7);
    for (let x = 0; x < 8; ++x) for (let y = 0; y < 8; ++y) {
      exercise(-1, roots.length, x, y);
      exercise(1, 1, x, y);
    }
    saved[0].copy(bytes, a);
    saved[1].copy(bytes, b);
  });
  console.log("life_root_class passed", ok, "including", skipped, "flag skips and", traps, "faults");
}
