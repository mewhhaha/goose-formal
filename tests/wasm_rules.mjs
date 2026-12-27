// Run single instructions in the Bend interpreter and in this engine.
//
// Each numeric operand is given in every form that the interpreter has for
// its value. The encoder of the model supplies the bytes that run in the
// engine, so a wrong opcode is found as well.
import assert from 'node:assert'
import { pathToFileURL } from 'node:url'

const interpreter = await import(pathToFileURL(process.argv[2]))
const { step, encode } = interpreter.default
const W32 = 1n << 32n, W64 = 1n << 64n
const wrap = { i32: x => BigInt.asUintN(32, x), i64: x => BigInt.asUintN(64, x) }
const size = { i32: 32n, i64: 64n, f32: 32n, f64: 64n }

const SAME32 = 'Eq32 Ne32 Lt32 Gt32 Le32 Ge32 LtS32 GtS32 LeS32 GeS32'
const SAME64 = 'Eq64 Ne64 Lt64 Gt64 Le64 Ge64 LtS64 GtS64 LeS64 GeS64'
const SIGNATURES = [
  ['i32 i32', 'i32', 'Mul32 Shr32 ShrS32 Sub32 Xor32 Shl32 Or32 ByteOr Add32 And32 ' + SAME32],
  ['i64 i64', 'i64', 'Mul64 Product64 Double64 Shl64 Or64 Xor64 AndNot64 Add64 And64 DivS64 RemS64 DivU64 RemU64 ' +
    'Shr64 ShrS64 Sub64'],
  ['i64 i64', 'i32', SAME64],
  ['i32', 'i32', 'Extend8 Extend16 Eqz32'],
  ['i32', 'i64', 'Extend32 ExtendS32'],
  ['i64', 'i32', 'Wrap64 Eqz64'],
  ['i64', 'i64', 'Ctz64'],
  ['i32', 'f32', 'From32'], ['i64', 'f64', 'From64'], ['f32', 'i32', 'To32'], ['f64', 'i64', 'To64'],
  ['f64', 'f32', 'Demote'], ['f32', 'f64', 'Promote'],
]

const list = xs => xs.reduceRight((tail, head) => ({ $: 'Con', head, tail }), { $: 'Nil' })
function items(xs) {
  const out = []
  for (; xs.$ === 'Con'; xs = xs.tail) out.push(xs.head)
  return out
}
const bits = (x, n) => list(Array.from({ length: Number(n) }, (_, i) => (x >> BigInt(i) & 1n) === 1n))

// What a slot stands for. A slot outside its range is not a value.
function value(slot, type) {
  const within = (x, limit) => { assert(x < limit, `${show(slot)} out of range`); return x }
  const signed = (x, n) => wrap.i32(BigInt.asIntN(n, within(x, 1n << BigInt(n))))
  const as = (wanted, x) => { assert.equal(type, wanted, `${show(slot)} used as ${type}`); return within(x, 1n << size[type]) }
  switch (slot.$) {
    case 'Flag': return as('i32', slot.bit ? 1n : 0n)
    case 'Small': return as('i32', within(slot.byte, 256n))
    case 'Large': return as('i32', slot.value)
    case 'Half': return as('i32', within(slot.bits, 65536n))
    case 'Full32': return as('i32', slot.bits)
    case 'Signed8': return as('i32', signed(slot.bits, 8))
    case 'Signed16': return as('i32', signed(slot.bits, 16))
    case 'Mask': return as('i32', 255n)
    case 'LowMask': return as('i32', 65535n)
    case 'AllOnes32': return as('i32', W32 - 1n)
    case 'Offset': return as('i32', wrap.i32(within(slot.value, W64)))
    case 'Scaled': return as('i32', wrap.i32(slot.index * slot.stride))
    case 'Limb': return as('i32', within(slot.bits << slot.low, 1n << slot.high))
    case 'Raised': return as(slot.width === 32n ? 'i64' : 'i32', slot.bits << slot.width)
    case 'Long': return as('i64', slot.word)
    case 'Length': return as('i64', within(slot.word, W32))
    case 'Index': return as('i64', slot.word)
    case 'Wide': return as('i64', slot.bits)
    case 'Octet': return as('i64', within(slot.value, 256n))
    case 'Extended': return as('i64', within(slot.bits, W32))
    case 'Power': return as('i64', 1n << slot.bits)
    case 'Limit': return as('i64', slot.negative ? W64 - (1n << slot.bits) : (1n << slot.bits) - 1n)
    case 'Shifted64': return as('i64', wrap.i64(within(slot.value, W64) << (slot.count & 63n)))
    case 'Float32': return as('f32', slot.bits)
    case 'Float64': return as('f64', slot.bits)
    case 'Pattern': {
      const digits = items(slot.bits)
      assert(digits.length === (type === 'i32' ? 32 : 64), `pattern of ${digits.length} bits used as ${type}`)
      return digits.reduceRight((n, bit) => 2n * n + (bit ? 1n : 0n), 0n)
    }
  }
}

function forms(x, type) {
  if (type === 'f32') return [{ $: 'Float32', bits: x }]
  if (type === 'f64') return [{ $: 'Float64', bits: x }]
  const n = size[type], out = [{ $: 'Pattern', bits: bits(x, n) }]
  if (type === 'i32') {
    out.push({ $: 'Full32', bits: x }, { $: 'Offset', value: x }, { $: 'Offset', value: x + 5n * W32 })
    if (x < 2n) out.push({ $: 'Flag', bit: x === 1n })
    if (x < 256n) out.push({ $: 'Small', byte: x })
    if (x >= 256n && x < 16384n) out.push({ $: 'Large', value: x })
    if (x < 65536n) out.push({ $: 'Half', bits: x })
    if (x === 255n) out.push({ $: 'Mask' })
    if (x === 65535n) out.push({ $: 'LowMask' })
    if (x === W32 - 1n) out.push({ $: 'AllOnes32' })
    for (const k of [8, 16]) {
      if (wrap.i32(BigInt.asIntN(k, x)) === x) out.push({ $: `Signed${k}`, bits: BigInt.asUintN(k, x) })
    }
    if (x % 256n === 0n && x < 65536n) out.push({ $: 'Raised', width: 8n, bits: x >> 8n })
    if (x % 65536n === 0n) out.push({ $: 'Raised', width: 16n, bits: x >> 16n })
    for (const [low, high] of [[16n, 24n], [24n, 32n], [0n, 24n]]) {
      if (x < 1n << high && x % (1n << low) === 0n) out.push({ $: 'Limb', low, high, bits: x >> low })
    }
  } else {
    out.push({ $: 'Long', word: x }, { $: 'Wide', bits: x })
    out.push({ $: 'Shifted64', value: x, count: 64n })
    if (x < W32) out.push({ $: 'Length', word: x }, { $: 'Index', word: x, limit: W32 - 1n })
    if (x < 256n) out.push({ $: 'Octet', value: x })
    if (x < W32) out.push({ $: 'Extended', bits: x })
    if (x % W32 === 0n) out.push({ $: 'Raised', width: 32n, bits: x >> 32n })
    for (let k = 0n; k < 64n; k++) {
      // The word 2^63 is negative and has another form.
      if (k < 63n && x === 1n << k) out.push({ $: 'Power', bits: k })
      if (x === (1n << k) - 1n) out.push({ $: 'Limit', negative: false, bits: k })
      if (x === W64 - (1n << k)) out.push({ $: 'Limit', negative: true, bits: k })
      if (x && k && x % (1n << k) === 0n && k % 8n === 0n) {
        out.push({ $: 'Shifted64', value: x >> k, count: k }, { $: 'Shifted64', value: x >> k, count: k + 64n })
      }
    }
  }
  return out
}

// The engine receives and returns floats as integers, so every bit counts.
const CODE = { i32: 0x7f, i64: 0x7e, f32: 0x7d, f64: 0x7c }
const raw = { f32: 'i32', f64: 'i64', i32: 'i32', i64: 'i64' }
function compile(body, params, result) {
  const section = (id, data) => [id, data.length, ...data]
  const code = [0]
  params.forEach((type, i) => code.push(0x20, i, ...(type === 'f32' ? [0xbe] : type === 'f64' ? [0xbf] : [])))
  code.push(...body, ...(result === 'f32' ? [0xbc] : result === 'f64' ? [0xbd] : []), 0x0b)
  const type = [1, 0x60, params.length, ...params.map(t => CODE[raw[t]]), 1, CODE[raw[result]]]
  const bytes = [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, ...section(1, type), ...section(3, [1, 0]),
    ...section(7, [1, 1, 0x66, 0, 0]), ...section(10, [1, code.length, ...code])]
  const f = new WebAssembly.Instance(new WebAssembly.Module(new Uint8Array(bytes))).exports.f
  return args => {
    try {
      const x = f(...args.map((a, i) => raw[params[i]] === 'i32' ? Number(a) : a))
      return wrap[raw[result]](BigInt(x))
    } catch (error) {
      if (!(error instanceof WebAssembly.RuntimeError)) throw error
      return 'trap'
    }
  }
}

const show = x => JSON.stringify(x, (_, v) => typeof v === 'bigint' ? `${v}` : v)
const EMPTY = { $: 'EmptyStack' }
const STATE = { $: 'Plain', global: { $: 'Saved' } }

function run(instr, slots, below = EMPTY) {
  interpreter.reset()
  let flow = step(instr, slots.reduce((rest, top) => ({ $: 'Push', top, rest }), below), STATE)
  while (flow.$ === 'Fork') flow = flow.condition ? flow.yes : flow.no
  if (flow.$ === 'Trap') return null
  assert.equal(flow.$, 'Run')
  assert.deepEqual([flow.stack.$, flow.stack.rest], ['Push', below], `wrong stack after ${instr.$}`)
  assert.deepEqual(flow.state, STATE)
  return flow.stack.top
}

const EXPONENTS = [0n, 1n, 5n, 6n, 7n, 8n, 15n, 16n, 24n, 31n, 32n, 63n]
// The orders with rules for every power of two.
const EVERY = ['LtS64', 'GeS64']
function samples(type, every) {
  const n = size[type], found = new Set()
  for (const k of every ? Array.from({ length: 64 }, (_, i) => BigInt(i)) : EXPONENTS) {
    for (const d of [-1n, 0n, 1n]) for (const s of [1n, -1n]) found.add(BigInt.asUintN(Number(n), s * (1n << k) + d))
  }
  // Shift counts with rules of their own, and values with several bits.
  for (const x of [4n, 8n, 9n, 14n, 16n, 24n, 40n, 3n, 10n, 100n, 300n, 0x12345678n, 0xff00n, 0xab0000n]) found.add(x)
  // Two fixed words without a pattern.
  for (const x of [0x9e3779b97f4a7c15n, 0x3c6ef372fe94f82an]) found.add(BigInt.asUintN(Number(n), x))
  return [...found]
}

const FLOATS = {
  f32: [0n, 1n, 0x80000000n, 0x3f800000n, 0x7f7fffffn, 0x7f800000n, 0xff800000n, 0x7fc00000n, 0x7f800001n,
    0x007fffffn, 0x00800000n, 0xbfc00000n, 0x40490fdbn],
  f64: [0n, 1n, 1n << 63n, 0x3ff0000000000000n, 0x7fefffffffffffffn, 0x7ff0000000000000n, 0xfff0000000000000n,
    0x7ff8000000000000n, 0x7ff0000000000001n, 0x47efffffe0000000n, 0x47efffffefffffffn, 0x47effffff0000000n,
    0x36a0000000000000n, 0x3690000000000000n, 0x3690000000000001n, 0x380fffffffffffffn, 0x3fb999999999999an,
    0x3ff0000010000000n, 0x3ff0000030000000n],
}

const counts = { instructions: 0, forms: new Set(), compared: 0, refused: 0 }
const wrong = new Map()
const [share, shares] = process.argv.slice(3).map(Number)
let turn = 0
for (const [params, result, names] of SIGNATURES) {
  const types = params.split(' ')
  for (const name of names.split(' ')) {
    if (turn++ % shares !== share) continue
    const instr = { $: name }
    const engine = compile(items(encode(instr)).map(Number), types, result)
    const usual = types.map(t => (FLOATS[t] ?? samples(t)).map(x => [x, forms(x, t)]))
    const every = EVERY.includes(name) && samples('i64', true).map(x => [x, forms(x, 'i64')])
    let compared = 0
    const visit = (inputs, args, choices) => {
      if (args.length < types.length) {
        for (const [x, form] of inputs[args.length]) visit(inputs, [...args, x], [...choices, form])
        return
      }
      const expected = engine(args)
      const slots = choices.reduce((all, form) => all.flatMap(xs => form.map(x => [...xs, x])), [[]])
      for (const operands of slots) {
        const form = `${name} ${operands.map(x => x.$).join(' ')}`
        try {
          const top = run(instr, operands)
          // The interpreter may refuse any operands. It must refuse those that trap.
          if (top === null || top.$ === 'Unknown') { counts.refused++; continue }
          assert.notEqual(expected, 'trap', 'missing trap')
          assert.equal(value(top, result), expected)
          compared++
          counts.forms.add(form)
        } catch (error) {
          if (!wrong.has(form)) wrong.set(form, `${args} gives ${String(error.message).split('\n').join(' ')}, engine ${expected}`)
        }
      }
    }
    for (const inputs of every ? [[every, usual[1]], [usual[0], every]] : [usual]) visit(inputs, [], [])
    if (!compared) wrong.set(name, 'never compared')
    counts.compared += compared
    counts.instructions++
  }
}
for (const [form, reason] of wrong) console.log(`${form}: ${reason.slice(0, 260)}`)
console.log(`Compared ${counts.instructions} instructions in ${counts.forms.size} operand forms and ${counts.compared} ` +
  `cases with the engine. The interpreter refused ${counts.refused} other cases.`)
process.exitCode = wrong.size ? 1 : 0
