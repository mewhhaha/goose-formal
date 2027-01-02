// Compare src/ByteMachine.bend, compiled to JavaScript, with this engine
// on random programs. The instruction bytes come from src/Encode.bend.
// Run the full corpus with BigInt and keep the original comparisons
// wherever Bend's compiled Nat representation can run the program.
import assert from "node:assert";
import { pathToFileURL } from "node:url";

const model = (await import(pathToFileURL(process.argv[2]))).default;
const { default: wide, reset } = await import(pathToFileURL(process.argv[3]));
const list = xs => { let out = { $: "Nil" }; for (let i = xs.length; i--;) out = { $: "Con", head: xs[i], tail: out }; return out; };
const array = xs => { const out = []; for (; xs.$ === "Con"; xs = xs.tail) out.push(xs.head); return out; };
let seed = 7;
const random = n => { seed = (Math.imul(seed, 48271) >>> 0) % 0x7fffffff; return seed % n; };
const pick = xs => xs[random(xs.length)];
const I32 = 0x7f, I64 = 0x7e, NONE = 0x40;

const instr = ($, fields = {}) => ({ $, ...fields });
const code = (steps, last = { $: "End" }) => steps.reduceRight((next, s) => s.$ === "Node" ? s.make(next) : { $: "Step", instr: s, next }, last);
const node = make => ({ $: "Node", make });
const groups = n => ({ $: "Groups", low: n % 128, high: Math.floor(n / 128) });

// Two locals hold addresses or other words, two hold i64 numbers and the
// last two count the turns of loops.
const TYPES = [I32, I32, I64, I64, I64, I64];
const COMPARE = ["Eq64", "Ne64", "LtS64", "GtS64", "LeS64", "GeS64", "Lt64", "Le64", "Ge64"];
const COMPARE32 = ["Eq32", "Ne32", "LtS32", "GtS32", "LeS32", "GeS32", "Lt32", "Gt32", "Le32", "Ge32"];
const counts = { returned: 0, traps: 0, large: 0, below: 0 };
let returned = 0, traps = 0, inexact = 0;
const used = new Map();
const note = name => used.set(name, (used.get(name) ?? 0) + 1);

const local = type => instr("Get", { index: pick([0, 1, 2, 3].filter(i => TYPES[i] === type)) });
function expression(type, depth, context) {
  const e = (t, d = depth - 1) => expression(t, d, context);
  const arms = (name, t) => {
    const inner = { ...context, labels: [t, ...context.labels], clear: false };
    const yes = code(expression(t, depth - 1, inner)), no = code(expression(t, depth - 1, inner));
    return node(next => ({ $: name, yes, no, next }));
  };
  if (type === I32) {
    const kind = depth ? random(18) : random(4);
    if (kind === 0) return [local(I32)];
    if (kind === 1) return [instr(pick(["False32", "True32", "ReadSP", "ReadAliases"]))];
    if (kind === 2) return [instr("Small32", { value: random(256) })];
    if (kind === 3) return [instr("Large32", { value: groups(128 + random(16256)) })];
    if (kind === 4) return [...e(I32), instr("Eqz32")];
    if (kind === 5) return [...e(I64), instr("Eqz64")];
    if (kind < 8) return [...e(I64), ...e(I64), instr(pick(COMPARE))];
    if (kind === 8) return [...e(I32), ...e(I32), instr(pick(["Add32", "And32", "Mul32"]))];
    if (kind === 9) return [...e(I32), instr("Load8")];
    if (kind === 10) return [...e(I32), instr("Load32", { offset: random(64) })];
    if (kind === 11) return [...e(I32), instr("LoadField", { wide: false, offset: groups(random(300)) })];
    if (kind === 12) return [...e(I32), instr("Tee", { index: random(2) })];
    if (kind === 13) return [...e(I32), ...e(I32), instr(pick(COMPARE32))];
    if (kind === 14) return [...e(I64), instr("Wrap64")];
    // Any count is allowed, although compilers use small ones.
    if (kind === 15 && !random(3)) return [instr("Small32", { value: random(200) }), instr("Small32", { value: 32 + random(8) }), instr("Shl32")];
    if (kind === 15) return [...e(I32), ...(random(4) ? [instr("Small32", { value: random(40) })] : e(I32)), instr("Shl32")];
    return [...e(I32), arms("If32", I32)];
  }
  const kind = depth ? random(11) : random(2);
  if (kind === 0) return [local(I64)];
  if (kind === 1) return [random(3) ? instr("Const64", { value: random(128) }) : instr("Count64")];
  if (kind < 4) return [...e(I64), ...e(I64), instr(pick(["And64", "Or64", "Xor64", "Sub64", "Mul64"]))];
  if (kind === 4) return [...e(I32), instr("Load64")];
  if (kind === 5) return [...e(I32), instr("LoadField", { wide: true, offset: groups(random(300)) })];
  if (kind === 6) return [...e(I64), instr("Tee", { index: 2 + random(2) })];
  if (kind === 7) return [...e(I32), instr("ExtendS32")];
  if (kind === 8) return [...e(I64), ...(random(4) ? [instr("Const64", { value: random(70) })] : e(I64)), instr("Shr64")];
  return [...e(I32), arms("If64", I64)];
}

// Statements leave the operand stack empty, so branches carry no values.
function statements(count, depth, context) {
  const out = [];
  const label = () => pick(context.labels.flatMap((t, i) => t === NONE && !context.loops.has(context.labels.length - i) ? [i] : []));
  const inside = (add = 0) => ({ ...context, labels: [NONE, ...context.labels], loops: new Set([...context.loops, ...(add ? [context.labels.length + 1] : [])]), turns: context.turns + add });
  const open = context.labels.some((t, i) => t === NONE && !context.loops.has(context.labels.length - i));
  for (let i = 0; i < count; i++) {
    const kind = random(depth ? 14 : 5);
    // An operand below a block, a loop or a call must still be there after it.
    const below = kind > 6 && random(2) ? random(4) : null;
    if (below !== null) out.push(...expression(TYPES[below], 1, context));
    if (kind < 3) { const at = random(4); out.push(...expression(TYPES[at], 2, context), instr("Set", { index: at })); }
    else if (kind === 3) out.push(...expression(pick([I32, I64]), 2, context), instr("Drop"));
    else if (kind === 4) out.push(...(random(4) ? [...expression(I32, 1, context), instr("WriteSP")] : [instr("ReadAliases"), instr("RestoreAliases")]));
    else if (kind === 5 && open) out.push(...expression(I32, 2, context), instr("BrIf", { depth: label() }));
    else if (kind === 6 && open && !random(3)) return code(out, code([instr("Br", { depth: label() })]));
    else if (kind === 7 || kind === 8) { const body = statements(2, depth - 1, inside()); out.push(node(next => ({ $: "Block", body, next }))); }
    else if (kind === 9) { const yes = statements(2, depth - 1, inside()); out.push(...expression(I32, 2, context), node(next => ({ $: "IfVoid", yes, next }))); }
    else if (kind === 10) {
      const yes = statements(2, depth - 1, inside()), no = statements(2, depth - 1, inside());
      out.push(...expression(I32, 2, context), node(next => ({ $: "IfElse", yes, no, next })));
    } else if (kind === 11 && context.turns < 2) {
      const index = 4 + context.turns;
      const down = [instr("Get", { index }), instr("Const64", { value: 1 }), instr("Sub64"), instr("Tee", { index }), instr("Eqz64"), instr("Eqz32"), instr("BrIf", { depth: 0 })];
      const first = statements(2, depth - 1, inside(1));
      const body = follow(first, code(down));
      out.push(instr("Const64", { value: 1 + random(3) }), instr("Set", { index }), node(next => ({ $: "Loop", body, next })));
    } else if (kind > 11 && context.callee) {
      const { body, result } = context.callee;
      for (const type of TYPES) out.push(...expression(type, 1, context));
      out.push(node(next => ({ $: "Call", index: groups(1), arity: TYPES.length, body, next })));
      if (result !== NONE) out.push(instr("Drop"));
    }
    if (below !== null) { out.push(instr("Set", { index: below })); counts.below++; }
  }
  return code(out);
}
const follow = (c, rest) => c.$ === "End" ? rest : { ...c, next: follow(c.next, rest) };
const visit = c => {
  if (c.$ === "Step") note(c.instr.$); else note(c.$);
  for (const part of ["body", "yes", "no", "next"]) if (c[part]) visit(c[part]);
};
const routine = (result, callee) => {
  const context = { labels: [result], loops: new Set(), turns: 0, callee };
  const body = statements(4, 2, context);
  return { result, body: result === NONE ? body : follow(body, code(expression(result, 2, context))) };
};

const size = n => { const out = []; do { out.push(n % 128 + (n > 127 ? 128 : 0)); n = Math.floor(n / 128); } while (n); return out; };
const section = (id, bytes) => [id, ...size(bytes.length), ...bytes];
const signature = result => [0x60, TYPES.length, ...TYPES, ...(result === NONE ? [0] : [1, result])];
function compile(routines) {
  const bodies = routines.map(r => [0, ...array(model.encoded(r.body))]);
  return new WebAssembly.Module(Uint8Array.from([
    0, 0x61, 0x73, 0x6d, 1, 0, 0, 0,
    ...section(1, [routines.length, ...routines.flatMap(r => signature(r.result))]),
    ...section(3, [routines.length, ...routines.map((_, i) => i)]),
    ...section(5, [1, 0, 1]),
    ...section(6, [12, ...Array(12).fill([0x7f, 1, 0x41, 0, 0x0b]).flat()]),
    ...section(7, [3, 1, 0x6d, 2, 0, 1, 0x73, 3, 1, 1, 0x66, 0, 0]),
    ...section(10, [routines.length, ...bodies.flatMap(b => [...size(b.length), ...b])]),
  ]));
}

// Code and environments contain numbers, tags and booleans. Build the
// page separately, since it is too long for a recursive walk.
function exact(x) {
  if (typeof x === "number") return BigInt(x);
  if (x === null || typeof x !== "object") return x;
  return Object.fromEntries(Object.entries(x).map(([k, v]) => [k, exact(v)]));
}

function compare(want, main, got, memory, pointer, nat) {
  assert.strictEqual(want.$, got ? "Returned" : "Failed", JSON.stringify(main.body));
  if (!got) return;
  const [value] = got;
  if (main.result === NONE) assert.strictEqual(want.stack.$, "Empty");
  else assert.deepStrictEqual(want.stack, { $: "Push", rest: { $: "Empty" }, top: main.result === I32
    ? { $: "I32", bits: nat(value >>> 0) } : { $: "I64", bits: nat(BigInt.asUintN(64, value)) } });
  assert.strictEqual(want.pointer, nat(pointer >>> 0));
  assert(want.memory === memory, "read-only code changed the memory list");
}

const PAGE = 65536;
for (let round = 0; round < 60; round++) {
  const bytes = new Uint8Array(PAGE);
  // Every eighth byte or so, so that most i64 loads are below 2^48.
  for (let i = 0; i < PAGE; i++) if (!random(6)) bytes[i] = random(3) ? random(4) : random(256);
  const memory = list([...bytes]), page = list([...bytes].map(BigInt));
  for (let turn = 0; turn < 50; turn++) {
    const callee = routine(pick([NONE, I32, I64])), main = routine(pick([NONE, I32, I64]), callee);
    const address = () => pick([random(200), PAGE - 1 - random(400), random(PAGE), 0xffffffff - random(300)]);
    const values = [address(), address(), random(2 ** 31 - 1), random(5), 0, 0], pointer = random(300);
    const { exports } = new WebAssembly.Instance(compile([main, callee]));
    new Uint8Array(exports.m.buffer).set(bytes);
    exports.s.value = pointer;
    const env = values.reduce((prev, bits, index) => ({ $: "Bind", index, value: { $: TYPES[index] === I32 ? "I32" : "I64", bits }, prev }), { $: "Base" });
    let got = null;
    try { got = [exports.f(...values.map((v, i) => TYPES[i] === I32 ? v | 0 : BigInt(v)))]; }
    catch (error) { assert(error instanceof WebAssembly.RuntimeError); }

    reset(2e7);
    const full = wide.main(exact(main.body), 40, { $: "Run", env: exact(env), stack: { $: "Empty" }, memory: page, pointer: BigInt(pointer) });
    compare(full, main, got, page, exports.s.value, BigInt);
    if (got) {
      returned++;
      if (main.result === I64) {
        const bits = BigInt.asUintN(64, got[0]);
        if (BigInt(Number(bits)) !== bits) inexact++;
      }
    } else traps++;

    // Only the bounded evaluator may hit its Nat limit. Keep its own
    // instruction and outcome coverage checks on the same cases as before.
    let want;
    try { want = model.main(main.body, 40, { $: "Run", env, stack: { $: "Empty" }, memory, pointer }); }
    catch (error) { assert.match(String(error), /^bend: a Nat past/); counts.large++; continue; }
    compare(want, main, got, memory, exports.s.value, Number);
    [main.body, callee.body].forEach(visit);
    if (got) counts.returned++; else counts.traps++;
  }
}
// Also check the bounded sign extension helper at smaller widths.
for (const [top, extra] of [[0, 1], [3, 4], [7, 24], [15, 32]]) {
  const width = top + 1, limit = 2 ** width;
  for (let i = 0; i < Math.min(limit, 500); i++) {
    const x = limit <= 500 ? i : random(limit);
    assert.equal(model.extended(top, extra, x), Number(BigInt.asUintN(width + extra, BigInt.asIntN(width, BigInt(x)))));
  }
}
const empty = { $: "Run", env: { $: "Base" }, stack: { $: "Empty" }, memory: list([]), pointer: 0 };
assert.equal(model.main({ $: "Loop", body: code([instr("Br", { depth: 0 })]), next: { $: "End" } }, 5, empty).$, "Unknown");
// Three rounds need fuel for three starts.
const count = instr("Get", { index: 0 }), one = instr("Const64", { value: 1 });
const three = code([instr("Const64", { value: 3 }), instr("Set", { index: 0 }), node(next => ({ $: "Loop", next, body:
  code([count, one, instr("Sub64"), instr("Tee", { index: 0 }), instr("Eqz64"), instr("Eqz32"), instr("BrIf", { depth: 0 })]) }))]);
assert.equal(model.main(three, 2, empty).$, "Unknown");
assert.equal(model.main(three, 3, empty).$, "Returned");
const expected = ["Get", "Set", "Tee", "Drop", "ReadSP", "WriteSP", "ReadAliases", "False32", "True32", "Small32", "Large32", "Const64",
  "Eqz32", "Eqz64", "Load64", "Load8", "Load32", "LoadField", "Br", "BrIf", ...COMPARE, "And64", "Or64", "Xor64", "Sub64", "Mul64",
  ...COMPARE32, "Add32", "And32", "Mul32", "Shl32", "Wrap64", "ExtendS32", "Shr64", "Count64", "RestoreAliases", "Block", "Loop", "IfVoid", "IfElse", "If32", "If64", "Call"];
assert.deepEqual(expected.filter(name => !(used.get(name) > 20)), []);
assert(counts.below > 100 && counts.returned > 300 && counts.traps > 100, JSON.stringify(counts));
assert.strictEqual(returned + traps, 3000);
assert.strictEqual(counts.returned + counts.traps + counts.large, returned + traps);
assert(inexact > 0, "no i64 results that lose precision as Number");
console.log(`Compared ${returned + traps} programs with the engine using BigInt, including ${traps} traps and ${inexact} i64 results inexact as Number.`);
console.log(`Also compared ${counts.returned + counts.traps} programs using bounded Nats, including ${counts.traps} traps. ${counts.large} exceeded the Nat limit.`);
