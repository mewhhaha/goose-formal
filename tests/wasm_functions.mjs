// Run functions in the Bend interpreter and in this engine, and compare.
//
// The interpreter names memory by its role, such as a row of a table or a
// field of a record. Here each role gets an address and all other bytes are
// random. The interpreter runs first. Its answer says how memory must look
// afterwards, and every other byte must keep its value.
import assert from 'node:assert'
import fs from 'node:fs'
import path from 'node:path'
import { pathToFileURL } from 'node:url'
import { Changes, constantsOf } from './wasm_changes.mjs'

const [folder, log, share, shares, seed, ...rounds] = process.argv.slice(2)
const load = name => import(pathToFileURL(path.join(folder, name)))
const model = await load('Wasm.mjs'), encoder = await load('Encode.mjs')
const constructors = JSON.parse(fs.readFileSync(path.join(folder, 'constructors.json')))
const module = fs.readFileSync(path.join(folder, 'module.wasm'))

// Random numbers

let state = (Number(seed) * 7919 + Number(share)) * 2654435761 | 1
export function below(n) {
  state ^= state << 13; state ^= state >>> 17; state ^= state << 5
  return (state >>> 0) % n
}
const pick = xs => xs[below(xs.length)]
for (let i = 0; i < 20; i++) below(2)

// Terms

export const list = xs => xs.reduceRight((tail, head) => ({ $: 'Con', head, tail }), { $: 'Nil' })
export function items(xs) {
  const out = []
  for (; xs.$ === 'Con'; xs = xs.tail) out.push(xs.head)
  return out
}

/** Parse the subset of Bend that the generated targets use. */
export function parse(text) {
  const tokens = text.matchAll(/(\d+)n|(<>)|~?([A-Za-z_][\w.]*)|[[\](){},+]/g)
  let token = tokens.next().value
  const next = () => { const t = token; token = tokens.next().value; return t }
  const until = end => {
    const out = []
    while (token[0] !== end) { out.push(term()); if (token[0] === ',') next() }
    next()
    return out
  }
  function atom() {
    const t = next()
    if (t[1]) return { number: BigInt(t[1]) }
    if (t[0] === '[') return { list: until(']') }
    if (t[0] === '(') return until(')')[0]
    assert(t[3], `unexpected ${t[0]}`)
    if (token?.[0] === '{') { next(); return { tag: t[3], parts: until('}') } }
    if (token?.[0] === '(') { next(); return { call: t[3], parts: until(')') } }
    return { name: t[3] }
  }
  function term() {
    const left = atom()
    if (token?.[0] === '+') { next(); return { call: 'Nat.add', parts: [left, term()] } }
    if (token?.[0] === '<>') { next(); return { cell: [left, term()] } }
    return left
  }
  return term()
}

/** An input or a value that this test cannot lay out yet. */
class Unknown extends Error {}
const known = (found, what) => { if (!found) throw new Unknown(what) }

export function build(tag, ...parts) {
  if (tag === 'True' || tag === 'False') return tag === 'True'
  if (tag === 'Nil') return { $: 'Nil' }
  const fields = constructors[tag]
  known(fields?.length === parts.length, `unknown constructor ${tag}`)
  return Object.fromEntries([['$', tag.slice(2)], ...fields.map((name, i) => [name, parts[i]])])
}

// The compiled interpreter lacks functions that it does not use itself.
const NOT_COMPILED = {
  'Nat.add': (a, b) => a + b,
  'S.after_known': (input, calls) => calls,
  'S.bits32': x => BigInt.asUintN(32, x),
  'S.word64': x => model.default.Semantics_word(BigInt.asUintN(64, x)),
}

export function evaluate(term, env = {}) {
  if ('number' in term) return term.number
  if (term.list) return list(term.list.map(x => evaluate(x, env)))
  if (term.cell) { const [head, tail] = term.cell.map(x => evaluate(x, env)); return { $: 'Con', head, tail } }
  if (term.tag) return build(term.tag, ...term.parts.map(x => evaluate(x, env)))
  const name = term.name ?? term.call
  if (name in env) return env[name]
  assert(term.call, `unbound ${name}`)
  const parts = term.parts.map(x => evaluate(x, env))
  const run = NOT_COMPILED[name] ?? model.default[name.replace(/^W\./, '').replace(/^S\./, 'Semantics_').replace('.', '_')]
  known(run, `unknown function ${name}`)
  return run(...parts)
}

export const visit = (term, action) => {
  const pending = [term]
  while (pending.length) {
    const t = pending.pop()
    action(t)
    pending.push(...t.parts ?? t.list ?? t.cell ?? [])
  }
}
const show = value => JSON.stringify(value, (_, x) =>
  typeof x === 'bigint' ? Number(x) : x?.$ === 'Con' || x?.$ === 'Nil' ? items(x) : x).slice(0, 400)

// The module. Keep its types, indices and constant data. Functions that the
// current one does not call trap, and the globals start at zero.

class Reader {
  constructor(bytes, at = 0) { this.bytes = bytes; this.at = at }
  byte() { return this.bytes[this.at++] }
  unsigned() { let out = 0, scale = 1, b; do { b = this.byte(); out += (b & 127) * scale; scale *= 128 } while (b & 128); return out }
  signed() { let out = 0n, bits = 0n, b; do { b = this.byte(); out |= BigInt(b & 127) << bits; bits += 7n } while (b & 128); return BigInt.asIntN(Number(bits), out) }
  part() { const n = this.unsigned(); this.at += n; return this.bytes.subarray(this.at - n, this.at) }
  vector(read) { return Array.from({ length: this.unsigned() }, () => read(this)) }
}
const unsigned = n => { const out = []; do { out.push(n % 128 + (n > 127 ? 128 : 0)); n = Math.floor(n / 128) } while (n); return out }
const text = s => [...unsigned(s.length), ...Buffer.from(s)]
const section = (id, body) => Buffer.concat([Buffer.from([id, ...unsigned(body.length)]), Buffer.from(body)])

const parts = {}
for (const r = new Reader(module, 8); r.at < module.length;) { const id = r.byte(); parts[id] = r.part() }
const read = (id, action) => new Reader(parts[id]).vector(action)
export const I32 = 127, I64 = 126, F32 = 125, F64 = 124
const NAMES = { [I32]: 'i32', [I64]: 'i64', [F32]: 'f32', [F64]: 'f64' }
const types = read(1, r => { r.byte(); return [r.vector(r => r.byte()), r.vector(r => r.byte())] })
const imports = read(2, r => {
  const names = [r.part(), r.part()].map(String)
  assert.equal(r.byte(), 0, 'imported value')
  return [...names, r.unsigned()]
})
const declared = read(3, r => r.unsigned())
const globalTypes = read(6, r => {
  const type = [r.byte(), r.byte()]
  assert([0x41, 0x42].includes(r.byte()), 'initial value of a global')
  r.signed(); r.byte()
  return type
})
const bodies = read(10, r => r.part())
const data = read(11, r => {
  assert.equal(r.unsigned(), 0, 'passive data')
  r.byte()
  const at = Number(r.signed())
  r.byte()
  return [at, r.part()]
})
/** The parameters and results of a function. */
export const signature = i => types[i < imports.length ? imports[i][2] : declared[i - imports.length]]
const FRAME = 65536, AREA = 4 * FRAME, SP = 4096
// Constant data, the frames, and then the inputs. These may also lie across
// the address where the sign of an i32 changes. Frames stay below 8 MiB.
const END = Math.ceil(Math.max(1, ...data.map(([at, bytes]) => at + bytes.length)) / FRAME) * FRAME, LOW = END + 2 * FRAME
// Room for the first channel of the data stack, behind a table with its start and its end
const CHANNELS = END + FRAME + 4096, CHANNEL = [CHANNELS + 8, LOW - 4096]
const SIGN = 2 ** 31, PAGES = SIGN / FRAME + 8
let start = LOW, live
const memory = new WebAssembly.Memory({ initial: PAGES, maximum: 65536 })
const low = Buffer.from(memory.buffer, 0, LOW)

// Copies of all this, where the inputs directly follow the frames
const pristine = Buffer.alloc(LOW + AREA)
for (const [at, bytes] of data) pristine.set(bytes, at)
for (let i = END; i < pristine.length; i++) pristine[i] = below(256)
CHANNEL.forEach((at, i) => pristine.writeUInt32LE(at, CHANNELS + 4 * i))
const [before, expected, actual] = [0, 1, 2].map(() => Buffer.alloc(pristine.length))
/** Choose where the inputs lie. A few start up to 4 KiB below the sign change, and small ones close to it. */
function place() {
  start = below(2) ? LOW : SIGN - 8 * below(2 ** below(10))
  live = Buffer.from(memory.buffer, start, AREA)
}
const offset = at => at < LOW ? at : at - start + LOW
const slice = (copy, at, size) => copy.subarray(offset(at), offset(at) + size)
const put = (copy, at, size, value) => { for (let i = offset(at); size--; i++, value >>= 8n) copy[i] = Number(value & 255n) }
const get = (copy, at, size) => { let out = 0n; for (let i = offset(at) + size; size--;) out = out << 8n | BigInt(copy[--i]); return out }

const globals = globalTypes.map(([type, mutable]) =>
  new WebAssembly.Global({ value: NAMES[type], mutable: mutable === 1 }, type === I64 ? 0n : 0))
let written = []
const environment = { x: { memory, ...Object.fromEntries(globals.map((g, i) => [`g${i}`, g])) } }
imports.forEach(([space, name], i) => {
  const writes = String(signature(i)) === String([[I64], []])
  environment[space] ??= {}
  environment[space][name] = view => {
    if (!writes) throw new Error(`call of ${name}`)
    written.push([i, bytesAt(view)])
  }
})
const bytesAt = view => {
  const at = Number(BigInt.asUintN(32, view)), n = Number(BigInt.asUintN(64, view) >> 32n)
  return [...Buffer.from(memory.buffer, at, n)]
}
const HEAD = Buffer.concat([module.subarray(0, 8), section(1, parts[1]), section(2, [
  ...unsigned(imports.length + 1 + globals.length),
  ...imports.flatMap(([space, name, type]) => [...text(space), ...text(name), 0, ...unsigned(type)]),
  ...text('x'), ...text('memory'), 2, 1, ...unsigned(PAGES), ...unsigned(65536),
  ...globalTypes.flatMap(([type, mutable], i) => [...text('x'), ...text(`g${i}`), 3, type, mutable]),
]), section(3, parts[3])])
const STUB = Buffer.from([3, 0, 0, 11])

/** The types of all locals, with four more temporaries for changed code. */
const SPARE = [I32, I32, I64, I64]
const moduleLocals = {}
export function localsOf(f, i) {
  if (f.locals) return [...f.locals[i], ...SPARE]
  return moduleLocals[i] ??= [...signature(i)[0],
    ...new Reader(bodies[i - imports.length]).vector(r => Array(r.unsigned()).fill(r.byte())).flat(), ...SPARE]
}

function link(f, code) {
  const out = [Buffer.from(unsigned(declared.length))]
  let last = 0
  for (const i of Object.keys(code).map(Number).sort((a, b) => a - b)) {
    const locals = localsOf(f, i).slice(signature(i)[0].length)
    const body = Buffer.from([...unsigned(locals.length), ...locals.flatMap(t => [1, t]), ...code[i]])
    out.push(Buffer.alloc((i - imports.length - last) * STUB.length, STUB), Buffer.from(unsigned(body.length)), body)
    last = i - imports.length + 1
  }
  out.push(Buffer.alloc((declared.length - last) * STUB.length, STUB))
  const exports = section(7, [1, ...text('main'), 0, ...unsigned(f.main)])
  const linked = Buffer.concat([HEAD, exports, section(10, Buffer.concat(out))])
  if (!WebAssembly.validate(linked)) return null
  return new WebAssembly.Instance(new WebAssembly.Module(linked), environment).exports.main
}

// Code as nested arrays, which are easier to change than terms

export const NESTED = {
  Block: ['body'], Loop: ['body'], If32: ['yes', 'no'], If64: ['yes', 'no'], IfVoid: ['yes'], IfElse: ['yes', 'no'],
}
export const indexOf = groups => Number(groups.low + 128n * groups.high)

function codeOf(term) {
  const out = []
  for (;;) {
    const tag = term.tag.slice(2), p = term.parts
    if (tag === 'End') return out
    if (tag === 'Step') out.push({ op: evaluate(p[0]) })
    else if (tag === 'Call') out.push({ call: evaluate(p[0]), arity: p[1].number })
    else out.push({ nest: tag, parts: p.slice(0, -1).map(codeOf) })
    term = p.at(-1)
  }
}

function termOf(code, callee) {
  return code.reduceRight((next, n) => {
    if (n.op) return { $: 'Step', instr: n.op, next }
    if (n.call) return { $: 'Call', index: n.call, arity: n.arity, body: callee(indexOf(n.call)), next }
    return { $: n.nest, ...Object.fromEntries(NESTED[n.nest].map((k, i) => [k, termOf(n.parts[i], callee)])), next }
  }, { $: 'End' })
}

/** The term and the bytes of each function. */
function assemble(f, code) {
  const terms = {}
  const callee = i => {
    // A recursive call has an empty body, which the interpreter fills in.
    if (!terms[i]) { terms[i] = { $: 'End' }; terms[i] = termOf(code[i], callee) }
    return terms[i]
  }
  const env = { ...f.constants }, bytes = {}
  for (const i of Object.keys(code)) {
    env[Number(i) === f.main ? 'code' : `callee${i}`] = callee(Number(i))
    encoder.reset(1e7)
    bytes[i] = i in f.own ? f.own[i] : f.bytes && code[i] === f.code[i] ? f.bytes[i] : items(encoder.default.bytes(terms[i])).map(Number)
  }
  return { env, bytes: { ...f.own, ...bytes } }
}
export const encode = op => { encoder.reset(1e5); return Number(encoder.default.instr(op, { $: 'Nil' }).head) }

// Inputs

const WIDTH = { Boolean: 1, Byte: 1, Halfword: 2, Unsigned16: 2, Dword: 4, Word: 8 }
const BITS = { Long: 64, Wide: 64, Full32: 32, Small: 8, Half: 16, Signed8: 8, Signed16: 16, Float32: 32, Float64: 64 }
const TEXT = [...'0123456789abcefinorstux_-+.,:; "\'/\\\n{}()<>=&|@#*'].map(c => BigInt(c.charCodeAt(0)))

const textSlices = slot => slot?.$ === 'Listed' && slot.list.$ === 'TextColumn'

function columnsOf(slot) {
  const out = []
  for (; slot.$ !== 'Unknown' && slot.$ !== 'Append'; slot = slot.rest ?? slot.columns)
    if (slot.$ === 'Column') out.push({ at: Number(slot.offset), key: Number(slot.ordinal), size: WIDTH[slot.width.$], bits: slot.width.$ === 'Boolean' ? 1 : 8 * WIDTH[slot.width.$] })
  return out
}

/** How an array gets its next row, if the end of its columns says so. */
function pushOf(columns) {
  while (columns.rest ?? columns.columns) columns = columns.rest ?? columns.columns
  return columns.$ === 'Append' ? columns.part : undefined
}

/** The free rows that the inputs promise, or undefined if they promise none. */
function freeRows(columns, rounds) {
  if (!columns) return
  if (pushOf(columns)) return 1
  while (columns && columns.$ !== 'Reserved') columns = columns.rest ?? columns.columns
  return columns && rounds * (columns.columns.$ === 'Batch' ? Number(columns.columns.count) : 1)
}

/** What each parameter of the inputs stands for, from its place in them. */
function rolesOf(f) {
  const roles = {}, name = t => t?.name ?? (/^S\.bits(32|64)$/.test(t?.call) ? t.parts[0].name : undefined)
  const element = Number(/^W\.grow(\d+)\(/.exec(f.call)?.[1] ?? 8)
  visit(f.inputs, ({ tag, parts: p }) => {
    if (tag === 'W.Rows') {
      const columns = evaluate(p[2])
      const stride = Number(p[1].number)
      roles[name(p[3])] = textSlices(columns) ? { texts: true, stride } : { rows: columnsOf(columns), stride, columns }
    } else if (tag === 'W.Packed' || tag === 'W.DirectSlice') { if (name(p[2])) roles[name(p[2])] = { bytes: 8 }; else roles[name(p[1])] = { length: true } }
    else if (tag === 'W.Output') roles[name(p[1])] = { bytes: element }
    else if (tag === 'W.RowArgument') { roles[name(p[1])] = { row: true }; f.rowSize = Number(p[0].number) }
    else if (tag === 'W.Ref') { roles[name(p[2])] = { bytes: 8 }; roles[name(p[3])] = { bits: 64 } }
    else if (tag === 'W.RefWord') roles[name(p[2])] = { bits: 64 }
    else if (tag === 'W.ImageAt') roles[name(p[3])] = { image: p[0].number + p[1].number * 128n + p[2].number * 16384n }
    else if (BITS[tag?.slice(2)]) roles[name(p[0])] = { bits: BITS[tag.slice(2)] }
  })
  return roles
}

/** Small numbers, constants of the code and their neighbours reach most branches. */
function integer(bits, f, rows) {
  const constant = () => pick(f.numbers), shift = () => 1n << BigInt(below(bits + 1)), near = () => BigInt(below(3) - 1)
  const ways = [[7, () => BigInt(below(rows + 2))], [2, () => -1n], [5, constant], [1, () => constant() + near()],
    [2, () => BigInt(below(40))], [1, () => shift() + near()], [1, () => -BigInt(below(70000))],
    [1, () => BigInt(below(2 ** 31)) * BigInt(below(2 ** 31)) * 5n]]
  let k = below(20)
  return BigInt.asUintN(bits, ways.find(([weight]) => (k -= weight) < 0)[1]())
}

function randomInputs(f) {
  // Guards often compare cells with zero or with each other, so draw from very few numbers in some runs.
  const few = below(3) ? undefined : [0n, 0n, 1n, BigInt(below(5))]
  const word = bits => few ? BigInt.asUintN(bits, pick(few)) : integer(bits, f, size)
  const env = {}, size = below(5), many = (n, make) => list(Array.from({ length: n }, make))
  const row = columns => {
    const out = Array(Math.max(0, ...columns.map(c => c.key + 1))).fill(0n)
    for (const c of columns) out[c.key] = word(c.bits)
    return list(out)
  }
  for (const [name, type] of f.params) {
    const role = f.roles[name]
    if (type === 'S.Atom') env[name] = f.known[name]
    else if (type === 'Bool') env[name] = below(few ? 4 : 2) === 1
    else if (role?.texts) env[name] = many(size, () => many(pick([0, 1, 13, 14, 15, below(40)]), () => pick(TEXT)))
    else if (role?.rows) env[name] = many(Math.max(0, size + below(3) - 1), () => row(role.rows))
    else if (role?.row) env[name] = row(f.rowColumns)
    else if (role?.bytes) env[name] = many(below(3) ? below(6) : below(40), () => role.bytes > 8 ? integer(role.bytes, f, size) : below(3) ? pick(TEXT) : BigInt(below(256)))
    else if (role?.length) env[name] = BigInt(below(3) ? below(6) : below(70000))
    else if (role?.bits) env[name] = word(role.bits)
    else if (role?.image) env[name] = role.image
    else known(!/^p\d+$/.test(name), `no rule for parameter ${name}`)
  }
  return env
}

/**
 * The first of several written records lists the fields of all of them, and the
 * others start at a later offset of that list. Give each record its own fields.
 */
function apart(locals) {
  const slots = []
  for (let l = locals; l.prev; l = l.prev) if (l.$ === 'SetAt' && l.value.$ === 'Record') slots.push(l.value)
  const later = slots.filter(s => s.offset > 0n).sort((a, b) => Number(a.offset - b.offset))
  if (!later.length) return new Map()
  const end = later[0].offset, first = slots.filter(s => s.offset === 0n && last(s.fields) >= end)
  assert.equal(first.length, 1, 'one record lists the fields of all written ones')
  const joined = [first[0], ...later]
  return new Map(joined.map((slot, i) => {
    const cells = []
    for (let c = first[0].fields; c.$ === 'Cell'; c = c.rest) {
      if (c.offset >= slot.offset && !(c.offset >= joined[i + 1]?.offset)) cells.push({ ...c, offset: c.offset - slot.offset })
    }
    return [slot, { slot: { ...slot, offset: 0n, fields: cells.reduceRight((rest, c) => ({ ...c, rest }), { $: 'Unknown' }) }, place: i }]
  }))
}
function last(fields) {
  let at = -1n
  for (; fields.$ === 'Cell'; fields = fields.rest) if (fields.offset > at) at = fields.offset
  return at
}

// The rebuilds allocate a full initial table even for these empty inputs.
const EMPTY_REHASH = new Map([
  ['life_reads_rehash', { p0: list([]), p1: list([]) }],
  ['life_list_rehash', { p0: list([]), p1: 0n }],
  ['life_summary_reserve', { p0: list([]), p1: 0n }],
  ['life_span_rehash', { p0: list([]), p1: 0n }],
  ['life_typed_rehash', { p0: list([]), p1: 0n }],
])

/** Lay the inputs out in memory. Every object lies in random bytes of its own. */
class Layout {
  constructor(f, env) {
    Object.assign(this, { f, tables: [], headers: new Map(), records: [], cells: [], loose: [], ends: new Map(), at: start + 64 })
    // Assign each argument its own byte address before packing the
    // table headers and evaluating the same rows in the interpreter.
    for (const [name, role] of Object.entries(f.roles)) if (role.texts) {
      env[name] = list(items(env[name]).map(data => {
        const bytes = items(data)
        return list([this.take(bytes.length, 1), ...bytes])
      }))
    }
    this.rounds = this.promise(f.rowRounds, env) ?? 1
    this.spare = this.promise(f.spare, env)
    this.room = this.promise(f.room, env)
    for (const [name] of f.params) {
      if (name in env) continue
      const role = f.roles[name.replace(/^(data|ptr)/, 'p')], [kind] = /^[a-z]+/.exec(name)
      if (kind === 'header' || name === f.ownedAt) env[name] = this.take(24, 1)
      else if (kind === 'data' || kind === 'ptr') {
        const spare = role?.bytes ? this.room : freeRows(role?.columns, this.rounds)
        env[name] = this.pool(role?.stride ?? 1, env[name.replace(kind, 'p')], spare)
      } else if (['record', 'inner', 'dest'].includes(kind)) env[name] = this.take(f.recordSize, 1)
      else throw new Unknown(`no address for ${name}`)
    }
    if (f.owned) this.owned = this.pool(f.owned, env[f.ownedAt.replace('ptr', 'p')], this.spare)
    if (f.rowSize) this.row = Number(this.take(f.rowSize, 1))
    assert(this.at < start + AREA, 'inputs too large')
    this.frame = END + 64 + 8 * below(16)
    this.loose.push([this.frame, this.frame + FRAME + 512])
    if (f.list) this.loose.push(CHANNEL)
    this.args = []
    let locals = evaluate(f.inputs, env)
    // Two independently placed array headers can form one logical
    // resize record. Each address is a parameter in its own right.
    if (/^W\.run_resizes\(/.test(f.call)) {
      const headers = new Map()
      for (let l = locals; l.prev; l = l.prev) if (l.$ === 'SetAt' && l.value.$ === 'Mutable')
        headers.set(l.value.offset, l.value.address)
      if (headers.size > 1) this.arrayHeaders = headers
    }
    this.apart = apart(locals)
    if (this.apart.size) {
      // The interpreter alone lets an address run into the next record, and
      // trusted/reach.py refuses such code. Here memory has the order of the list.
      const slots = [...this.apart.keys()], start = this.take(Number(slots.at(-1).offset) + f.recordSize, 1)
      for (const slot of slots) env[Object.keys(env).find(name => env[name] === slot.address)] = start + slot.offset
      locals = evaluate(f.inputs, env)
      this.apart = apart(locals)
    }
    env.inputs = locals
    for (; locals.prev; locals = locals.prev) {
      const { $, index, value, low, mid, high } = locals, at = low === undefined ? 0 : Number(low + mid * 128n + high * 16384n)
      if ($ === 'SetAt') this.args[Number(index)] = this.argument(value)
      else if ($ === 'FlagAt') put(before, at, 1, locals.bit ? 1n : 0n)
      else if ($ === 'GlobalView') {
        // Startup has stored a slice in this global variable.
        put(before, at, 8, this.view({ $: 'Packed', address: this.take(items(locals.bytes).length), data: locals.bytes }))
      } else if ($ === 'AnswersAt') continue
      else if ($ === 'VariablesAt') this.records.push(this.variables(locals))
      else assert.deepEqual([...slice(before, at, items(locals.bytes).length)], items(locals.bytes).map(Number), 'constant data')
    }
  }

  /** A promised number of elements. It may depend on the inputs. */
  promise(amount, env) {
    if (amount === undefined) return undefined
    const value = Number(evaluate(amount, env))
    assert(Number.isSafeInteger(value), `${this.f.name} promises an unknown amount of room`)
    return value
  }

  take(size, alignment = 8) {
    const at = this.at + 8 * below(3) + (alignment === 1 ? below(8) : 0)
    this.at = 8 * Math.floor((at + size + 23) / 8)
    return BigInt(at)
  }

  /** Room for an array, more elements and the control block behind them. */
  pool(stride, elements, spare) {
    const rows = this.f.name === 'life_summary_reserve' ? 2048 : EMPTY_REHASH.has(this.f.name) ? 1024 : 60
    const more = spare !== undefined && below(2) ? spare : stride === 1 ? 700 : rows
    const size = stride * ((elements.$ ? items(elements).length : 0) + more), at = this.take(size + 16)
    this.ends.set(Number(at), Number(at) + size)
    return at
  }

  /** Store the elements of a slice. */
  slice(slot) {
    const bytes = slot.$ !== 'Rows', base = Number(slot.address ?? slot.base)
    const texts = textSlices(slot.columns)
    const columns = bytes ? [{ at: 0, key: 0, size: 1 }] : texts ? [] : columnsOf(slot.columns)
    const rows = items(slot.data ?? slot.rows).map(row => bytes ? [row] : items(row)), stride = bytes ? 1 : Number(slot.stride)
    if (texts) {
      assert.equal(stride, 8)
      rows.forEach(([address, ...data], i) => {
        const header = this.view({ $: 'Packed', address, data: list(data) })
        put(before, base + i * stride, 8, header)
      })
    }
    rows.forEach((row, i) => columns.forEach(c => put(before, base + i * stride + c.at, c.size, row[c.key] ?? 0n)))
    // Without its data, a slice has only a length.
    const table = { base, stride, columns, bytes, length: rows.length || Number(bytes && slot.length || 0n), opaque: bytes && !rows.length }
    this.tables.push(table)
    return table
  }
  view(slot) { const t = this.slice(slot); return BigInt(t.base) | BigInt(t.length) << 32n }

  /** Store an array header: data, length, control block and a zero length tag. */
  header(at, slot) {
    // An argument can name a table of the record too.
    if (this.headers.has(at)) return this.headers.get(at)
    const table = this.newHeader(at, slot)
    this.headers.set(at, table)
    return table
  }
  newHeader(at, slot) {
    const t = this.slice(slot), end = this.ends.get(t.base), free = t.base + t.length * t.stride
    for (const [field, value] of [[0, t.base], [4, t.length], [20, 0]]) put(before, at + field, 4, BigInt(value))
    const push = slot.$ === 'Rows' && pushOf(slot.columns)
    t.promised = t.bytes ? this.room : freeRows(slot.columns, this.rounds)
    if (push && !push.arena) {
      // This array has no control block, but its capacity in the header.
      const capacity = t.length + 1 + below(3), room = t.base + capacity * t.stride
      put(before, at + 12, 4, BigInt(capacity))
      this.loose.push([free, room])
      return Object.assign(t, { header: at, room })
    }
    // The control block holds the cursor and the lowest address of the arena.
    put(before, at + 8, 4, BigInt(end))
    put(before, end, 4, BigInt(free)); put(before, end + 8, 4, BigInt(t.base - 8 * below(2)))
    this.loose.push([free, end])
    return Object.assign(t, { header: at, end, room: end })
  }

  /** Module variables. The interpreter holds them in one record, but each has an address of its own. */
  variables({ places, record }) {
    const address = new Map()
    for (; places.rest; places = places.rest) address.set(places.at, places.low + places.mid * 128n + places.high * 16384n)
    const home = offset => address.get(offset) ?? assert.fail(`${this.f.name}: no variable at ${offset}`)
    return { base: record.address, writable: record.$ === 'Mutable', ordinals: new Map(), fields: this.fields(record, home) }
  }

  fields(record, home = offset => record.address + offset) {
    const fields = new Map()
    let c = record.fields ?? record.initial
    if (c.$ === 'ReadOnly') c = c.columns
    for (; c.value; c = c.rest) fields.set(Number(c.offset), this.field(Number(home(c.offset)), c.value))
    // A position is a record with a single number.
    known(['Unknown', 'Position'].includes(c.$), `unknown field ${c.$}`)
    return fields
  }
  field(at, slot) {
    const scalar = { Long: [8, slot.word], Full32: [4, slot.bits], Small: [1, slot.byte], Flag: [1, slot.bit ? 1n : 0n] }[slot.$]
    if (scalar) { put(before, at, ...scalar); return { at, size: scalar[0] } }
    if (slot.$ === 'Header') { put(before, at, 4, slot.address); return { table: this.header(Number(slot.address), slot.slice) } }
    if (this.f.owned && slot.$ === 'Rows') { put(before, at, 4, this.argument(slot)); return { table: this.output } }
    if (slot.$ === 'Record') { put(before, at, 4, slot.address); this.fields(slot); return {} }
    // A new record. The function sets this field.
    if (slot.$ === 'Column') return { at, size: WIDTH[slot.width.$] }
    if (slot.$ === 'Inline') return { table: this.header(at, slot.slice) }
    put(before, at, 8, this.view(slot))
    return { table: this.tables.at(-1) }
  }

  argument(slot) {
    switch (slot.$) {
      case 'Long': return slot.word
      case 'Wide': case 'Full32': case 'Half': case 'Float32': case 'Float64': return slot.bits
      case 'Small': return slot.byte
      case 'Flag': return slot.bit ? 1n : 0n
      case 'Signed8': case 'Signed16': return BigInt.asIntN(BITS[slot.$], slot.bits)
      case 'Owned': return this.argument(slot.address)
      case 'Header': this.header(Number(slot.address), slot.slice); return slot.address
      case 'Record': case 'Mutable': {
        const own = this.apart.get(slot), ordinals = new Map()
        for (let c = slot.initial; c?.value; c = c.rest) ordinals.set(c.ordinal, Number(c.offset))
        if (this.arrayHeaders && slot.$ === 'Mutable') {
          // The first argument holds the entries of all headers. Keep
          // their logical ordinals when interpreting the single result.
          if (slot.offset === 0n) {
            const home = offset => this.arrayHeaders.get(offset) ?? assert.fail(`${this.f.name}: missing header at ${offset}`)
            assert.equal(ordinals.size, this.arrayHeaders.size)
            this.records.push({ base: slot.address, writable: true, arrayHeaders: true, ordinals, fields: this.fields(slot, home) })
          }
          return slot.address
        }
        this.records.push({ base: slot.address, writable: slot.$ === 'Mutable', closed: slot.fields?.$ === 'ReadOnly', ordinals, fields: this.fields(own?.slot ?? slot), place: own?.place })
        return slot.address
      }
      case 'RefWord': put(before, Number(slot.address), 8, slot.value); this.cells.unshift(Number(slot.address)); return slot.address
      case 'Ref':
        this.cells.unshift(Number(slot.location) + 8)
        put(before, Number(slot.location), 8, this.view(slot)); put(before, this.cells[0], 8, slot.position)
        return slot.location
      case 'Output': {
        const width = { $: this.f.owned === 4 ? 'Dword' : 'Word' }, columns = { $: 'Column', offset: 0n, ordinal: 0n, width, rest: { $: 'Unknown' } }
        const cells = { $: 'Rows', base: this.owned, stride: BigInt(this.f.owned), columns, rows: list(items(slot.prefix).map(x => list([x]))) }
        this.output = this.header(Number(slot.header), this.f.owned === 1 ? { $: 'Packed', address: this.owned, data: slot.prefix } : cells)
        return slot.header
      }
      case 'RowArgument': {
        const cells = items(slot.values)
        for (const c of this.f.rowColumns) put(before, this.row + c.at, c.size, cells[c.key] ?? 0n)
        return BigInt(this.row)
      }
      default:
        // The writer of whole rows knows only their bytes.
        if (this.f.owned && slot.$ === 'Rows') { this.output = this.header(Number(slot.base), { ...slot, base: this.owned, columns: { $: 'Unknown' } }); return slot.base }
        return this.view(slot)
    }
  }
}

// Answers

const pairs = value => value.$ === 'Pair' ? [...pairs(value.first), ...pairs(value.second)] : [value]
const STATES = ['Table', 'Buffer', 'Field', 'EmptyRecord']
const constant = ({ negative, bits }) => BigInt.asUintN(64, negative ? -(1n << bits) : (1n << bits) - 1n)
class NoRoom extends Error {}
class Exceeded extends Error {}

/** Apply an answer to the expected memory and return the expected results. */
class Answer {
  constructor(f, layout, value) {
    Object.assign(this, { f, layout, events: [], added: [] })
    if (/^W\.output\(/.test(f.call)) {
      if (f.results.length) [value, this.status] = [value.first, value.second]
      this.trace(value)
      this.results = this.status ? [this.status] : []
      return
    }
    const all = pairs(value), states = all.filter(x => STATES.includes(x.$))
    this.results = all.filter(x => !STATES.includes(x.$))
    // These return the address of the record that they fill.
    if (/^W\.(?:run_(?:built|drafted)|looped_built)\(/.test(f.call) && f.results.length) this.results.push({ $: 'Word', value: layout.addresses.dest })
    if (/^W\.slice_groups\(/.test(f.call)) this.rows(layout.tables[0], items(this.results.shift().buffer).map(b => [b]))
    if (/^W\.grow_(record|through)\(/.test(f.call)) this.grown(...states.map(s => items(s.rows).map(items)))
    else this.apply(states)
    // Words behind the results are the cells that the caller passed.
    const cells = layout.cells.length ? layout.cells : layout.records.filter(r => r.writable).flatMap(r => [...r.fields.values()]).filter(x => x.size === 8).map(x => x.at)
    this.results.splice(f.results.length).forEach((x, i) => {
      assert(cells[i] !== undefined, `surplus result of ${f.name}`)
      put(expected, cells[i], 8, x.value)
    })
    assert.equal(this.results.length, f.results.length, `results of ${show(value)}`)
  }

  trace(value) {
    for (; value.$ === 'Pair'; value = value.second) {
      const { first: error, second: view } = value.first
      this.events.push([this.f.streams[error.value ? 1 : 0], items(view.buffer).slice(Number(view.offset), Number(view.offset + view.size)).map(Number)])
    }
    assert.equal(value.value, true, 'end of the trace')
  }

  apply(states) {
    const { records, tables, output } = this.layout, writable = records.filter(r => r.writable)
    const fields = states.filter(s => s.$ === 'Field' || s.$ === 'EmptyRecord')
    // Some writers take their record as a borrowed one. Its fields tell which it is.
    const holder = s => records.find(r => !r.closed && s.$ === 'Field' && this.offsets(r).has(s.ordinal)) ?? records[0]
    const joined = records.filter(r => r.place !== undefined).sort((a, b) => a.place - b.place)
    fields.forEach((s, i) => this.fields(joined.length ? joined[i] : fields.length > 1 ? writable.find(r => r.base === this.f.base(i)) ?? holder(s) : writable[0] ?? holder(s), s))
    const buffer = states.find(s => s.$ === 'Buffer')
    if (buffer) this.rows(output ?? tables.find(t => t.bytes && t.header), items(buffer.prefix).concat(items(buffer.appended)).map(b => [b]))
    const plain = states.filter(s => s.$ === 'Table'), own = [...records[0]?.fields.values() ?? []].map(x => x.table).filter(t => t && !t.bytes)
    // The answer names the table of the last field first.
    const places = own.length ? own : tables
    plain.reverse().forEach((s, i) => this.rows(places[i], items(s.rows).map(items)))
  }

  /** Where the record holds the field with each ordinal. */
  offsets(record) {
    if (record.arrayHeaders) return record.ordinals
    const known = this.f.records.find(r => this.layout.addresses[r.pointer] === record.base)
    return known ? new Map(known.fields.map(x => [BigInt(x.ordinal), x.offset])) : record.ordinals
  }

  fields(record, value) {
    const offsets = this.offsets(record)
    for (; value.$ === 'Field'; value = value.rest) {
      const v = value.value
      if (v.$ === 'Field' || v.$ === 'EmptyRecord') { this.fields(this.layout.records.find(r => r.writable), v); continue }
      if (value.ordinal === this.f.traceKey) { this.trace(v); continue }
      const field = record.fields.get(offsets.get(value.ordinal))
      if (v.$ === 'Table') this.rows(field.table, items(v.rows).map(items))
      else if (v.$ === 'Buffer') this.rows(field.table, items(v.prefix).concat(items(v.appended)).map(b => [b]))
      else if (v.$ === 'View') assert.equal(`${v.offset} ${v.size} ` + show(list(items(v.buffer))), `0 ${field.table.length} ` + show(list([...slice(before, field.table.base, field.table.length)])), 'borrowed bytes')
      else {
        assert(bitsOf(v) !== undefined && field.at !== undefined, `${this.f.name}: unknown value of a field ${show(v)}`)
        put(expected, field.at, field.size, bitsOf(v))
      }
    }
  }

  /** The first rows replace the old ones. Others extend the array in its room. */
  rows(table, rows) {
    const { base, stride, columns } = table
    this.resize(table, rows.length)
    rows.forEach((row, i) => {
      const at = base + i * stride
      if (i < table.length) for (const c of columns) put(expected, at + c.at, c.size, row[c.key] ?? 0n)
      else this.added.push(...columns.map(c => [at + c.at, c.size, row[c.key] ?? 0n]))
    })
  }
  resize(table, rows) {
    const { base, stride, length, header, end, room } = table
    const promised = table === this.layout.output ? this.layout.spare : table.promised
    if (rows === length) return
    assert(header !== undefined, 'a slice cannot change its length')
    // Without a promise the code checks the room itself.
    if (promised !== undefined && rows - length > promised) throw new Exceeded(`adds ${rows - length} elements where the inputs promise room for ${promised}`)
    if (base + rows * stride > room) throw new NoRoom()
    put(expected, header + 4, 4, BigInt(rows))
    if (end) put(expected, end, 4, BigInt(base + rows * stride))
  }
  grown(old, rows) {
    const table = this.layout.output
    assert.equal(old.length, table.length, 'old rows')
    this.resize(table, table.length + rows.length)
    rows.flat().forEach((byte, i) => this.added.push([table.base + table.length * table.stride + i, 1, byte]))
  }
}

/** The bits of a number, or undefined for another value. */
function bitsOf(value) {
  switch (value.$) {
    case 'Word': case 'Float': return value.value ?? value.bits
    case 'Bit': return value.value ? 1n : 0n
    case 'Limit': return constant(value)
    case 'Power': return 1n << value.bits
    case 'Flags': return items(value.bits).reduceRight((n, bit) => n << 1n | (bit ? 1n : 0n), 0n)
    case 'Int': return BigInt.asUintN(32, BigInt.asIntN(Number(value.width), value.bits))
  }
}

function sameResult(want, got, layout) {
  const bits = bitsOf(want)
  if (bits !== undefined) return bits === got
  switch (want.$) {
    case 'View': {
      const at = Number(got & 0xffffffffn), size = Number(got >> 32n), from = Number(want.offset)
      if (BigInt(size) !== want.size) return false
      if (!size) return true
      const bytes = items(want.buffer).map(Number)
      const inside = at < END || layout.tables.some(t => t.base + from === at && from + size <= t.length)
      return inside && (bytes.length ? slice(actual, at, size).equals(Buffer.from(bytes.slice(from, from + size))) : layout.tables.some(t => t.opaque && t.base + from === at))
    }
  }
  throw new Error(`${layout.f.name}: unknown result ${want.$}`)
}

const view = new DataView(new ArrayBuffer(8))
const toEngine = (x, type) => {
  if (type === I32) return Number(BigInt.asIntN(32, x))
  if (type === I64) return BigInt.asIntN(64, x)
  view.setBigUint64(0, x)
  return type === F32 ? view.getFloat32(4) : view.getFloat64(0)
}
const fromEngine = (x, type) => {
  if (type === I32) return BigInt.asUintN(32, BigInt(x))
  if (type === I64) return BigInt.asUintN(64, x)
  view.setBigUint64(0, 0n)
  if (type === F32) view.setFloat32(4, x); else view.setFloat64(0, x)
  return view.getBigUint64(0)
}

// Comparison

const counts = { answers: 0, high: 0, refused: 0, long: 0, full: 0, changed: 0, accepted: 0 }
const answered = new Set()

// FieldJoin.trips reduces the loop bound to the visits of a token's
// text slice. Like S.column, a missing column reads as zero. A missing
// row or an invalid subview faults, so S.visits gives it no iterations.
function fieldTrips({ p0: nodes, p1: tokens, p2: text, p9: index }) {
  const widen = x => BigInt.asUintN(64, BigInt.asIntN(32, x ?? 0n))
  const node = items(nodes)[BigInt.asUintN(64, index)]
  if (!node) return 0n
  const token = items(tokens)[widen(items(node)[3])]
  if (!token) return 0n
  const fields = items(token), lo = widen(fields[1]), hi = widen(fields[2])
  return lo <= hi && hi <= BigInt(items(text).length) ? 1n + hi - lo : 0n
}

function checkFieldTrips() {
  const sample = (lo, hi, token = 1n, index = 0n) => fieldTrips({
    p0: list([list([0n, 0n, 0n, token])]),
    p1: list([list([]), list([0n, lo, hi])]), p2: list([1n, 2n, 3n]), p9: index,
  })
  assert.equal(sample(1n, 3n), 3n)
  assert.equal(sample(3n, 3n), 1n)
  assert.equal(sample(2n, 1n), 0n)
  assert.equal(sample(0n, 4n), 0n)
  assert.equal(sample(0xffffffffn, 1n), 0n)
  assert.equal(sample(0n, 2n, 0xffffffffn), 0n)
  assert.equal(sample(0n, 2n, 1n, 1n), 0n)
}

/** Compare one run. Return a difference, or whether the interpreter gave an answer. */
function compare(f, env, main, what, original) {
  place()
  pristine.copy(before)
  // A few functions always run for long. Wait for one answer of each, and for all of the fixed writers.
  const steps = !what && !answered.has(f.name) ? 2e7 : /^W\.fixed_writer\(/.test(f.call) ? 2e6 : 1e5
  model.reset(steps)
  const inputs = { ...randomInputs(f), ...env, m: 1n << 64n }, layout = new Layout(f, inputs)
  layout.addresses = inputs
  if (f.name === 'life_fpw_field_ord') inputs['G.trips'] = fieldTrips(inputs)
  f.base = i => inputs[f.records[i].pointer]
  let value, testingChange = false
  try {
    // The engine has no limit of steps, so the function that it runs must end.
    if (original) { model.reset(steps); if (evaluate(f.run, { ...inputs, ...original }).$ === 'Fault') return false }
    testingChange = Boolean(what)
    model.reset(steps); value = evaluate(f.run, inputs)
  } catch (error) {
    // A bad argument on the original code is a failure of this test.
    if (error instanceof Unanswered || (testingChange && error instanceof WrongArgument)) {
      counts.refused++
      return false
    }
    if (!/too many steps|call stack size/.test(error.message)) throw error
    counts.long++
    return false
  }
  if (value.$ === 'Fault') { counts.refused++; return false }
  before.copy(expected)
  let answer
  try { answer = new Answer(f, layout, value.value) } catch (error) {
    if (error instanceof Exceeded) return `${f.name}, ${what || 'unchanged'}: ${error.message}`
    if (!(error instanceof NoRoom)) throw error
    counts.full++
    return false
  }
  const wrong = difference(f, layout, answer, main, () => `${f.name} ${what}: ${show(value.value)}`)
  if (!original) {
    counts.answers++
    if (layout.at > SIGN) counts.high++
    answered.add(f.name)
  }
  return wrong && `${f.name}, ${what || 'unchanged'}: ${wrong}\n  interpreter ${show(value.value)}\n  inputs ${show(Object.fromEntries(f.params.map(([n]) => [n, inputs[n]])))}`
}

function difference(f, layout, answer, main, describe) {
  before.copy(low)
  before.copy(live, 0, LOW)
  written = []
  globals.forEach((g, i) => { if (globalTypes[i][1]) g.value = globalTypes[i][0] === I64 ? 0n : 0 })
  globals[0].value = layout.frame | 0; globals[1].value = SP
  // A program without the frame check has no limit.
  if (globals[9]) { globals[8].value = 1; globals[9].value = CHANNELS }
  if (globals[10]) globals[10].value = layout.frame + FRAME | 0
  fs.writeFileSync(log, describe())
  let got
  try { got = main(...f.arguments.map((type, i) => toEngine(layout.args[i], type))) } catch (error) { return `engine stops with ${error.message}` }
  low.copy(actual)
  live.copy(actual, LOW)
  const results = (f.results.length > 1 ? got : f.results.length ? [got] : []).map((x, i) => fromEngine(x, f.results[i]))
  for (const [i, want] of answer.results.entries()) if (!sameResult(want, results[i], layout)) return `result ${i} is ${results[i]}`
  if (globals[0].value !== (layout.frame | 0) || globals[1].value !== SP) return `stack pointers ${globals[0].value} and ${globals[1].value} for ${layout.frame} and ${SP}`
  if (globals[3]?.value) return 'an open channel'
  if (JSON.stringify(written) !== JSON.stringify(answer.events)) return `writes to the host ${JSON.stringify(written)}`
  for (const [at, size, value] of answer.added) if (get(actual, at, size) !== value) return `new element at ${at} is ${get(actual, at, size)} for ${value}`
  // Free room, the frame and the padding of new rows may hold anything.
  for (const [from, to] of layout.loose) slice(actual, from, to - from).copy(slice(expected, from, to - from))
  if (expected.equals(actual)) return ''
  const i = expected.findIndex((b, i) => b !== actual[i]), at = i < LOW ? i : i - LOW + start
  return `byte ${at} is ${actual[i]} for ${expected[i]}${describePlace(layout, at)}`
}

function describePlace(layout, at) {
  for (const t of layout.tables) {
    if (at >= t.base && at < t.base + t.length * t.stride) return `, byte ${(at - t.base) % t.stride} of row ${Math.floor((at - t.base) / t.stride)}`
    if (at >= t.header && at < t.header + 24) return `, byte ${at - t.header} of an array header`
    if (at >= t.end && at < t.end + 16) return `, byte ${at - t.end} of a control block`
  }
  const record = layout.records.find(r => at >= r.base && at < Number(r.base) + 4096)
  return record ? `, byte ${at - Number(record.base)} of a record` : ''
}

// Functions

/** A small program has no index. Give it that of a function with its type, and infer its temporaries. */
function adopt(f) {
  const params = [...f.types].map(t => t === 'i' ? I32 : I64), wanted = { main: [params, []], callee: [params, f.returns ? [I64] : []] }
  const index = Object.fromEntries(Object.keys(f.bodies).map(k => [k, imports.length + declared.findIndex(t => String(types[t]) === String(wanted[k]))]))
  const groups = `W.Groups{${index.callee & 127}n, ${index.callee >> 7}n}`
  f.main = index.main
  f.bodies = Object.fromEntries(Object.entries(f.bodies).map(([k, code]) => [index[k], code.replace('W.Groups{9n, 0n}', groups).replace('callee9', `callee${index.callee}`)]))
  f.locals = Object.fromEntries(Object.entries(f.bodies).map(([i, code]) => [i, changes.infer(params, codeOf(parse(code)))]))
}

/** The values in a tuple of arguments, in the order of the callee's own inputs. */
function flat(given) {
  if (given.$ === 'Pair') return [...flat(given.first), ...flat(given.second)]
  if (given.$ === 'Field') return [...flat(given.value), ...flat(given.rest)]
  if (given.$ === 'EmptyRecord') return []
  return [given]
}

class WrongArgument extends Error {}

// Wasm gives a pointer and a Boolean the same i32 type. A mutation can
// replace one with the other, even though their Bend values differ.
function argument(type, given) {
  switch (type) {
    case 'List<&2, List<&2, Nat>>':
      if (given.$ === 'Table') return given.rows
      break
    case 'List<&2, Nat>':
      if (given.$ === 'View') return given.buffer
      // Include bytes already emitted by the caller.
      if (given.$ === 'Buffer') return list(items(given.prefix).concat(items(given.appended)))
      break
    case 'Bool':
      if (given.$ === 'Bit') return given.value
      break
    case 'Nat': {
      const n = bitsOf(given)
      if (n !== undefined) return n
      break
    }
    default: assert.fail(`unexpected callee parameter ${type}`)
  }
  throw new WrongArgument(`got ${given.$} for ${type}`)
}

function argumentsOf(callee, given) {
  const values = flat(given), env = { ...callee.env, m: 1n << 64n }
  for (const [name, type] of callee.params) {
    if (type === 'S.Atom') env[name] = callee.known[name]
    else if (/^p\d+$/.test(name)) {
      assert(values.length, `missing ${name} of ${callee.name}`)
      env[name] = argument(type, values.shift())
    } else env[name] = 65536n // The answer is independent of the address.
  }
  assert.equal(values.length, 0, `arguments of ${callee.name}`)
  return env
}

// The resolver writes the call opcode before handing the output to wb_u.
for (const appended of [[], [0x10n]]) {
  const buffer = { $: 'Buffer', prefix: list([0n, 255n]), appended: list(appended) }
  const given = { $: 'Pair', first: buffer, second: { $: 'Word', value: 16384n } }
  const writer = { name: 'wb_u', params: [['p0', 'List<&2, Nat>'], ['p1', 'Nat'], ['ptr0', 'Nat']] }
  const { p0, p1 } = argumentsOf(writer, given)
  assert.deepStrictEqual([p0, p1], [list([0n, 255n, ...appended]), 16384n])
  // A changed cg_vector_memory reuses the result of eqz as wb_u's output pointer.
  for (const first of [build('S.Bit', true), build('S.Word', 0n)]) {
    assert.throws(() => argumentsOf(writer, { ...given, first }), WrongArgument)
  }
}

// W.emit returns (events, code), or ((slot, locals), (events, code))
// when it allocates a local. A known call looks up updated fields by
// their source ordinals and expects the slot beside that record.
function emissionAnswer(value, fields) {
  assert(fields.length === 2 || fields.length === 3)
  const [events, code, locals] = fields.map(BigInt)
  assert.equal(new Set(fields).size, fields.length)
  assert.equal(value.$, 'Pair')
  let tail = build('S.EmptyRecord'), slot
  if (locals !== undefined) {
    const local = value.first
    assert.equal(local.$, 'Pair')
    assert.equal(local.first.$, 'Word')
    assert.equal(local.second.$, 'Table')
    slot = local.first
    tail = build('S.Field', locals, local.second, tail)
    value = value.second
  }
  assert.equal(value.$, 'Pair')
  assert.equal(value.first.$, 'Table')
  assert.equal(value.second.$, 'Buffer')
  const record = build('S.Field', events, value.first, build('S.Field', code, value.second, tail))
  return slot ? build('S.Pair', slot, record) : record
}

// Use different tables and nonconsecutive source ordinals. Swapping the
// two updated tables would otherwise be invisible on an empty body.
{
  const events = build('S.Table', list([list([33n, 7n, 0n])]))
  const locals = build('S.Table', list([list([126n])]))
  const code = build('S.Buffer', list([32n]), list([33n, 7n]))
  const slot = build('S.Word', 7n), updates = build('S.Pair', events, code)
  const record = tail => build('S.Field', 8n, events, build('S.Field', 2n, code, tail))
  assert.deepStrictEqual(emissionAnswer(updates, [8, 2]), record(build('S.EmptyRecord')))
  const allocated = build('S.Pair', build('S.Pair', slot, locals), updates)
  assert.deepStrictEqual(emissionAnswer(allocated, [8, 2, 0]),
    build('S.Pair', slot, record(build('S.Field', 0n, locals, build('S.EmptyRecord')))))
}

// A one-field writer can return its table or buffer directly. Known calls
// read updates by source ordinal, even when there is only one. For an
// append the new row index stays outside the record.
function fieldAnswer(records, value) {
  assert.equal(records.length, 1)
  const { fields } = records[0]
  assert.equal(fields.length, 1)
  return build('S.Field', BigInt(fields[0].ordinal), value, build('S.EmptyRecord'))
}

// A number in an answer map must be a Word, even inside a returned
// record. Expand the same compact literals as S.decoded before S.shaped
// reads the answer. S.answer_number gives other shapes zero, which would
// turn a failed search into a hit.
function answerWords(value) {
  switch (value.$) {
    case 'Limit': case 'Power': case 'Flags': return build('S.Word', bitsOf(value))
    case 'Pair': return build('S.Pair', answerWords(value.first), answerWords(value.second))
    case 'Field': return build('S.Field', value.ordinal, answerWords(value.value), answerWords(value.rest))
    default: return value
  }
}

function knownAnswer(callee, value) {
  value = answerWords(value)
  if (callee.eventFields) return emissionAnswer(value, callee.eventFields)
  if (/^W\.field_pairs\(/.test(callee.call)) {
    assert.equal(value.$, 'Buffer')
    return fieldAnswer(callee.records, value)
  }
  if (value.$ === 'Table') return fieldAnswer(callee.records, value)
  if (value.$ === 'Pair' && value.second.$ === 'Table') {
    assert(['Word', 'Bit'].includes(value.first.$))
    return build('S.Pair', value.first, fieldAnswer(callee.records, value.second))
  }
  return value
}

// Test the signed and unsigned boundaries, both alone and in a record.
// Boolean answers must stay Boolean.
{
  const number = atom => knownAnswer({}, atom)
  const word = n => build('S.Word', n)
  assert.deepStrictEqual(number(build('S.Limit', true, 0n)), word(0xffffffffffffffffn))
  assert.deepStrictEqual(number(build('S.Limit', false, 32n)), word(0xffffffffn))
  assert.deepStrictEqual(number(build('S.Power', 63n)), word(1n << 63n))
  assert.deepStrictEqual(number(build('S.Flags', list([true, true, false, true]))), word(11n))
  assert.deepStrictEqual(number(build('S.Bit', true)), build('S.Bit', true))
  const nested = x => build('S.Pair', build('S.Bit', false), build('S.Field', 6n, x, build('S.EmptyRecord')))
  assert.deepStrictEqual(number(nested(build('S.Limit', true, 1n))), nested(word(0xfffffffffffffffen)))
}

class Unanswered extends Error {}

/** The answers of a callee with its own proof, computed by its own interpreted code.
 * The engine runs the callee's real code, so this compares the two together. */
function answersOf(callee) {
  return { $: 'EmptyRecord', ask(given) {
    const env = argumentsOf(callee, given)
    env.inputs = evaluate(callee.inputs, env)
    const answer = evaluate(callee.run, env)
    if (answer.$ === 'Fault') throw new Unanswered(callee.name)
    return knownAnswer(callee, answer.value)
  } }
}

function prepare(f) {
  const callees = Object.values(f.known ?? {}).map(prepare)
  f.known = Object.fromEntries(Object.keys(f.known ?? {}).map((name, i) => [name, answersOf(callees[i])]))
  f.own = Object.assign({}, ...callees.map(callee => callee.bytes))
  if (f.main === null) adopt(f)
  f.call = f.run
  f.run = parse(f.run)
  if (f.name === 'life_fpw_field_ord') {
    // Bind only the expression and parameter order covered by FieldJoin.
    const trips = []
    visit(f.run, term => { if (term.call === 'G.trips') trips.push(term) })
    assert.deepStrictEqual(trips, [parse('G.trips(C.tree(), C.inputs(p0, p1, p2, p3, p4, p5, p6, p7, p8, p9))')])
    checkFieldTrips()
  }
  // A Turns plan restores the reserved rows before each round. For one
  // loop the Trip count bounds the total number of such reservations.
  if (f.constants.plan?.includes('W.Turns{') && f.inputs.includes('W.Reserved{')) {
    const trips = f.run.parts[constructors[f.run.call].indexOf('trips')]
    if (trips?.tag === 'W.Trip' && trips.parts[1].tag === 'W.NoTrips' && trips.parts[2].tag === 'W.NoTrips') {
      f.rowRounds = trips.parts[0]
    }
  }
  f.inputs = parse(f.inputs)
  f.params = f.params ? f.params.split(/, (?=\+?\w+: )/).map(p => p.replace(/^\+/, '').split(': ')) : [];
  [f.arguments, f.results] = signature(f.main)
  const number = i => f.run.parts[i]?.number, imported = i => Number(number(i)) - 1
  if (/^W\.output\(/.test(f.call)) f.streams = [imported(3), imported(4)]
  if (/^W\.run_traced\(/.test(f.call)) { f.traceKey = number(3); f.streams = [imported(4), imported(5)] }
  // The free bytes that a writer may use, as its statement promises.
  f.room = f.run.parts[constructors[f.run.call].indexOf('room')]
  f.list = Object.values(f.bodies).some(code => code.includes('W.OpenList{'))
  f.roles = rolesOf(f)
  // Some writers take an array itself, by the address of its header.
  if (/^W\.grow_(record|through)\(/.test(f.call)) Object.assign(f, { ownedAt: 'ptr0', owned: f.roles.p0.stride })
  visit(f.inputs, ({ tag, parts: p }) => {
    if (tag === 'W.Output') Object.assign(f, { ownedAt: p[0].name, owned: f.roles[p[1].name].bytes / 8, spare: /^W\.grow/.test(f.call) ? undefined : p[2] })
  })
  if (f.rowSize) f.rowColumns = Object.values(f.roles).find(r => r.rows && r.stride === f.rowSize).rows
  const offsets = f.records.flatMap(r => r.fields.map(x => x.offset))
  visit(f.inputs, ({ tag, parts: p }) => { if (tag === 'W.Entry' || tag === 'W.Cell') offsets.push(Number(p[0].number)) })
  f.recordSize = Math.max(f.ownerBytes ?? 0, 32 + Math.max(0, ...offsets))
  const code = Object.fromEntries(Object.entries(f.bodies).map(([i, text]) => [i, codeOf(parse(text))]))
  f.numbers = [1n, ...new Set(Object.values(code).flatMap(constantsOf))]
  f.code = code
  const names = {}
  for (const [name, body] of Object.entries(f.constants)) {
    if (/^(queries|leaves|recursion|helper|plan|target\d+)$/.test(name)) names[name] = evaluate(parse(body), names)
  }
  if (Object.hasOwn(names, 'helper')) assert(Object.hasOwn(f.bodies, indexOf(names.helper)), 'unbound frame helper')
  f.constants = names
  const { env, bytes } = assemble(f, code)
  Object.assign(f, { env, bytes, corpus: [] })
  f.linked = link(f, bytes)
  return f
}

const changes = new Changes({ below, pick, build, encode, signature, localsOf })
const functions = name => fs.readFileSync(path.join(folder, name), 'utf8').split('\n').filter(Boolean).map(line => JSON.parse(line))
const mine = (f, i) => i % Number(shares) === Number(share)
const [same, changed] = rounds.map(Number)
const failures = []
const record = found => { if (found) failures.push(found); return found }

/** Change a function further as long as the interpreter accepts it. */
function change(f) {
  const base = f.corpus.length && below(3) ? pick(f.corpus) : { code: f.code, what: '' }
  const next = changes.change(f, base)
  if (!next) return
  const { env, bytes } = assemble(f, next.code)
  const main = link(f, bytes)
  if (!main) return
  let accepted = 0
  for (let i = 0; i < 10; i++) {
    const found = compare(f, env, main, next.what)
    if (found) return record(found)
    if (found === '') accepted++
  }
  counts.changed++
  if (accepted) counts.accepted++
  if (accepted) f.corpus[f.corpus.length < 40 ? f.corpus.length : below(40)] = next
}

/** Whether the comparison notices that the interpreter runs something else. */
function noticed(f) {
  const next = changes.change(f, { code: f.code, what: '' })
  if (!next) return false
  const { env, bytes } = assemble(f, next.code)
  // The changed function may not end, so give the engine the original.
  return link(f, bytes) && compare(f, env, f.linked, next.what, f.env)
}

// New kinds of functions may have inputs that this test does not know yet. List them.
const unknown = {}
const attempt = (f, action) => {
  try { return [action()] } catch (error) {
    if (!(error instanceof Unknown)) throw error
    unknown[f.name] = error.message
    return []
  }
}
let own = functions('functions.jsonl').filter(mine).flatMap(f => attempt(f, () => prepare(f)))
for (let i = 0; i < 4 * same; i++) for (const f of own) if (!unknown[f.name]) attempt(f, () => record(compare(f, f.env, f.linked, '')))
own = own.filter(f => !unknown[f.name])
for (const f of own) if (EMPTY_REHASH.has(f.name)) {
  const env = { ...f.env, ...EMPTY_REHASH.get(f.name) }
  assert.strictEqual(compare(f, env, f.linked, ''), '', `${f.name} must rebuild the empty table`)
}
// operation_return appends a node and then links it to a child and to
// its parent. Both append_child calls must see the previous table update.
for (const f of own) if (f.name === 'operation_return') {
  const node = kind => list([kind, 0n, 0n, 0n, ...Array(10).fill(0xffffffffn)])
  const env = { ...f.env, p0: list([node(38n), node(17n)]), p1: 0n, p2: 1n, p3: 33n }
  assert.strictEqual(compare(f, env, f.linked, ''), '', 'operation_return must link both nodes')
}
const silent = own.filter(f => !answered.has(f.name)).map(f => f.name)
if (own.length > 50) {
  const seen = new Set()
  for (let i = 0; i < 200 && seen.size < own.length / 4; i++) for (const f of own) if (noticed(f)) seen.add(f.name)
  assert(seen.size >= own.length / 4, `noticed changes of only ${seen.size} functions`)
}
for (let i = 0; i < changed; i++) for (const f of own) change(f)
// The linked walk visits rows 0 and 2, but life_find searches the
// consecutive rows 0 and 1. Its second answer is the compact literal -1.
// Run this after the seeded changes so the extra inputs don't change them.
for (const f of own) if (f.name === 'life_root_relation') {
  const alt = (root, next) => list([root, 0n, 0n, 0n, next])
  const p0 = list([list([0n, 2n])])
  const p1 = list([alt(1n, 2n), alt(1n, 0xffffffffn), alt(29n, 0xffffffffn)])
  const env = { ...f.env, p0, p1, p2: 0n, p3: 0n }
  assert.strictEqual(compare(f, env, f.linked, ''), '', 'a missing root must not count as a match')
}
// Two variables predate this flow stamp. Clearing their masks appends an
// undo row on each iteration. Keep this after the seeded comparisons.
for (const f of own) if (f.name === 'lin_clear_empties') {
  const variable = mask => {
    const row = Array(21).fill(0n)
    row[5] = 0xffffffffn // not narrowed
    row[14] = 1n // linear
    row[18] = mask
    return list(row)
  }
  const env = { ...f.env, p0: list([variable(3n), variable(7n)]), p1: list([]), p2: list([]), p3: 1n, p4: 0n, p5: true }
  assert.strictEqual(compare(f, env, f.linked, ''), '', 'clearing both masks must write two undo rows')
}
for (const text of failures.slice(0, 20)) console.log(text)
assert.equal(failures.length, 0, `${failures.length} answers differ from the engine`)
console.log(JSON.stringify({ functions: own.length, silent, unknown, ...counts }))
