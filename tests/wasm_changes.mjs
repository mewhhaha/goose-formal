// Random changes of Wasm code that mostly stay valid.
//
// The stack effect of each instruction divides the code into statements and
// expressions. A change deletes, copies, moves or replaces a whole one, so
// the result usually has correct types and differs in what it computes.

const I32 = 127, I64 = 126, F32 = 125, F64 = 124
const TYPES = { i: I32, l: I64, f: F32, d: F64 }

// Operands and results by opcode
const EFFECTS = {}
for (const [from, to, operands, results] of [
  [0x28, 0x28, 'i', 'i'], [0x29, 0x29, 'i', 'l'], [0x2a, 0x2a, 'i', 'f'], [0x2b, 0x2b, 'i', 'd'], [0x2c, 0x2f, 'i', 'i'],
  [0x30, 0x35, 'i', 'l'], [0x36, 0x36, 'ii', ''], [0x37, 0x37, 'il', ''], [0x38, 0x38, 'if', ''], [0x39, 0x39, 'id', ''],
  [0x3a, 0x3b, 'ii', ''], [0x3c, 0x3e, 'il', ''], [0x3f, 0x3f, '', 'i'], [0x40, 0x40, 'i', 'i'], [0x41, 0x41, '', 'i'],
  [0x42, 0x42, '', 'l'], [0x45, 0x45, 'i', 'i'], [0x46, 0x4f, 'ii', 'i'], [0x50, 0x50, 'l', 'i'], [0x51, 0x5a, 'll', 'i'],
  [0x5b, 0x60, 'ff', 'i'], [0x61, 0x66, 'dd', 'i'],
  [0x67, 0x69, 'i', 'i'], [0x6a, 0x78, 'ii', 'i'], [0x79, 0x7b, 'l', 'l'], [0x7c, 0x8a, 'll', 'l'], [0xa7, 0xa7, 'l', 'i'],
  [0xac, 0xad, 'i', 'l'], [0xb6, 0xb6, 'd', 'f'], [0xbb, 0xbb, 'f', 'd'], [0xbc, 0xbc, 'f', 'i'], [0xbd, 0xbd, 'd', 'l'],
  [0xbe, 0xbe, 'i', 'f'], [0xbf, 0xbf, 'l', 'd'], [0xc0, 0xc1, 'i', 'i'], [0xc2, 0xc4, 'l', 'l'], [0x23, 0x23, '', 'i'],
  [0x24, 0x24, 'i', ''],
]) for (let op = from; op <= to; op++) EFFECTS[op] = [operands, results].map(types => [...types].map(t => TYPES[t]))

// The operand ranges of trusted/kernel.py. Its audit refuses all others.
const numbers = op => Object.values(op).flatMap(v => typeof v === 'bigint' ? [v] : v?.$ === 'Groups' ? [v.low, v.high] : v?.$ === 'Con' ? listed(v) : [])
const listed = xs => xs.$ === 'Con' ? [xs.head, ...listed(xs.tail)] : []
const bytes = xs => xs.every(x => x < 128n), padded = ([low, high]) => bytes([low, high]) && (high > 0n || low < 64n)
const RANGES = {
  Small32: ([n]) => n < 256n, Large32: padded, FrameAdd: padded, Extended64: xs => padded(xs) && xs[1] < 64n,
  Static32: ([a, b, c]) => bytes([a, b]) && c < 64n && (b > 0n || c > 0n || a < 64n),
  StaticView: ([a, b, c, width]) => bytes([a, b, c]) && width < 4096n, Power64: ([n]) => n < 63n, Boundary64: ([n]) => n < 64n,
  Unentered: xs => xs.every(x => x < 256n), Literal32: xs => bytes(xs) && (xs.length < 5 || xs[4] < 16n), Negative32: xs => bytes(xs) && xs.at(-1) < 64n,
}
const encodable = code => code.every(n => n.parts ? n.parts.every(encodable) : !n.op || (RANGES[n.op.$] ?? bytes)(numbers(n.op)))

// Instructions of the same type
const ALIKE = [
  'Add32 Sub32 Mul32 And32 Or32 Xor32 Shl32 Shr32 Eq32 Ne32 Lt32 Gt32 Le32 Ge32 LtS32 GtS32 LeS32 GeS32',
  'Add64 Sub64 Mul64 And64 Or64 Xor64 Shl64 Shr64 ShrS64 DivS64 RemS64 DivU64 RemU64',
  'FEq32 FNe32 FLt32 FGt32 FLe32 FGe32', 'FEq64 FNe64 FLt64 FGt64 FLe64 FGe64',
  'Eq64 Ne64 Lt64 Gt64 Le64 Ge64 LtS64 GtS64 LeS64 GeS64', 'Extend32 ExtendS32', 'ReadFrame ReadSP', 'WriteFrame WriteSP',
  'Load8 LoadS8 LoadS16 LoadU16', 'Extend8 Extend16 Eqz32',
].map(names => names.split(' '))

/** Where the numbers and flags of an instruction are, also in groups of bits. */
const operands = op => ['OpenList', 'ListReady'].includes(op.$) ? [] : Object.keys(op).flatMap(k => ['bigint', 'boolean'].includes(typeof op[k]) ? [[op, k]] : op[k]?.$ === 'Groups' ? operands(op[k]) : [])
const copy = code => code.map(n => n.parts ? { ...n, parts: n.parts.map(copy) } : n)
const name = n => n.nest ?? (n.call ? 'call' : n.op.$ + Object.values(n.op).slice(1).map(x => x?.$ === 'Groups' ? ` ${x.low}+${x.high}` : typeof x === 'object' ? '' : ` ${x}`).join(''))
const words = code => { const text = code.map(name).join(', '); return text.length > 90 ? `${text.slice(0, 90)}..` : text }

/** The integers that the code compares with or adds. */
export function constantsOf(code) {
  return code.flatMap(n => n.parts ? n.parts.flatMap(constantsOf) : !n.op ? []
    : ['Const64', 'Small32'].includes(n.op.$) ? [n.op.value] : ['Large32', 'Extended64'].includes(n.op.$) ? [n.op.value.low + 128n * n.op.value.high] : [])
}

export class Changes {
  constructor(tools) { Object.assign(this, tools); this.effects = {} }

  op(tag, ...parts) { return { op: this.build(`W.${tag}`, ...parts) } }

  /** The operand and result types of one entry, or nothing after a branch. */
  effect(n, locals) {
    if (n.nest) return [n.nest.startsWith('If') ? [I32] : [], n.nest === 'If32' ? [I32] : n.nest === 'If64' ? [I64] : []]
    if (n.call) return this.signature(Number(n.call.low + 128n * n.call.high))
    const { $: tag, index } = n.op, local = locals[Number(index)]
    if (['Get', 'Set', 'Tee'].includes(tag) && !local) return
    switch (tag) {
      case 'Get': return [[], [local]]
      case 'Set': return [[local], []]
      case 'Tee': return [[local], [local]]
      case 'Br': case 'Unreachable': case 'ReturnOne': case 'Abort': return
      // The bytes of code that must not run.
      case 'Unentered': return
      case 'BrIf': return [[I32], []]
      case 'Drop': return [[0], []]
      case 'Select': return [[0, 0, I32], [0]]
      case 'Copy': case 'Fill': return [[I32, I32, I32], []]
      case 'DeadCall': case 'WriteBytes': return this.signature(Number(index.low + 128n * index.high))
      // These stand for several instructions.
      case 'Ones64': return [[], [I64]]
      case 'AndNot64': return [[I64, I64], [I64]]
      case 'FrameAdd': return [[I32], [I32]]
      case 'OpenList': case 'ListReady': return [[], []]
      case 'StoreNext64': return [[I32, I64], []]
    }
    const effect = this.effects[tag] ??= EFFECTS[this.encode(n.op)]
    if (!effect) throw new Error(`unknown effect of ${tag}`)
    return effect
  }

  /** Give each temporary of a small program the type of its first value. */
  infer(params, code) {
    const locals = [...params]
    const walk = code => {
      const stack = []
      for (const n of code) {
        n.parts?.forEach(walk)
        if (n.op?.$ === 'Set' || n.op?.$ === 'Tee') locals[Number(n.op.index)] ??= stack.at(-1)
        const effect = this.effect(n, locals)
        if (!effect) return
        const taken = effect[0].map(() => stack.pop())
        stack.push(...effect[1].map(type => type || taken.at(-1)))
      }
    }
    walk(code)
    return Array.from(locals, type => type ?? I32)
  }

  /** Find the expressions, the statements and the places between them. */
  analyse(code, locals) {
    const expressions = [], statements = [], gaps = []
    const walk = (code, inLoop) => {
      const stack = []
      gaps.push({ code, at: 0, inLoop })
      for (const [i, n] of code.entries()) {
        n.parts?.forEach(part => walk(part, inLoop || n.nest === 'Loop'))
        const effect = this.effect(n, locals)
        if (!effect || effect[0].length > stack.length) return
        const taken = effect[0].map(() => stack.pop()), from = Math.min(i, ...taken.map(x => x.from))
        for (const type of effect[1]) stack.push({ type: type || taken.at(-1).type, from })
        if (effect[1].length === 1) expressions.push({ code, from, to: i + 1, type: stack.at(-1).type })
        if (stack.length) continue
        if (!effect[1].length) statements.push({ code, from, to: i + 1 })
        gaps.push({ code, at: i + 1, inLoop })
      }
    }
    walk(code, false)
    return { expressions, statements, gaps }
  }

  change(f, { code, what }) {
    const { below, pick } = this
    // A callee with its own proof has no code here, and what its call states must stay as it is.
    const chosen = below(6) ? f.main : Number(pick(Object.keys(code).filter(i => !(i in f.own)))), body = copy(code[chosen])
    let done = ''
    for (let n = below(3) ? 1 : 2; n--;) done += below(5) ? this.whole(f, chosen, body) : this.single(f, body)
    if (!done || !encodable(body)) return
    return { code: { ...code, [chosen]: body }, what: `${what}${chosen === f.main ? '' : `in ${chosen} `}${done}` }
  }

  /** Change a whole statement or expression. */
  whole(f, chosen, body) {
    const { below, pick } = this, locals = this.localsOf(f, chosen), n = locals.length
    if (n > 128) return ''
    const { expressions, statements, gaps } = this.analyse(body, locals)
    const integers = expressions.filter(e => e.type === I32 || e.type === I64), addresses = integers.filter(e => e.type === I32)
    // The last four locals are free: two of i32, then two of i64.
    const spare = type => BigInt(n - (type === I32 ? 4 : 2) + below(2)), loops = gaps.filter(g => g.inLoop)
    const gap = () => loops.length && below(2) ? pick(loops) : pick(gaps), read = e => copy(e.code.slice(e.from, e.to))
    const value = type => {
      const alike = integers.filter(e => e.type === type)
      if (below(3) && alike.length) return read(pick(alike))
      if (below(2)) return [this.op('Get', spare(type))]
      return [this.op('Const64', BigInt(below(20))), ...type === I32 ? [this.op('Wrap64')] : []]
    }
    const way = below(12)
    if (way <= 3) {
      if (!statements.length) return ''
      const s = pick(statements), taken = read(s)
      if (way === 0) { s.code.splice(s.from, s.to - s.from); return `delete [${words(taken)}]; ` }
      if (way < 3) { const g = gap(); g.code.splice(g.at, 0, ...taken); return `copy [${words(taken)}]${g.inLoop ? ' into a loop' : ''}; ` }
      const g = pick(gaps.filter(g => g.code === s.code && (g.at <= s.from || g.at >= s.to)))
      s.code.splice(g.at, 0, ...taken)
      s.code.splice(s.from + (g.at <= s.from ? taken.length : 0), taken.length)
      return `move [${words(taken)}]; `
    }
    if (way <= 5) {
      if (!integers.length) return ''
      const e = pick(integers), next = value(e.type), old = e.code.splice(e.from, e.to - e.from, ...next)
      return `[${words(old)}] becomes [${words(next)}]; `
    }
    if (way === 6) { // Use an old value in place of a later one.
      if (!integers.length) return ''
      const e = pick(integers), later = integers.filter(x => x.type === e.type && (x.code !== e.code || x.from >= e.to))
      if (!later.length) return ''
      const x = pick(later), local = spare(e.type), kept = read(e)
      x.code.splice(x.from, x.to - x.from, this.op('Get', local))
      e.code.splice(e.to, 0, this.op('Tee', local))
      return `keep [${words(kept)}] for later; `
    }
    if (way <= 8) { // Store to or load from an address that the code computes.
      if (!addresses.length) return ''
      const e = pick(addresses), g = gap(), offset = pick([0n, 0n, 0n, 4n, 8n]), local = spare(I32), early = below(2)
      const use = pick([() => [...value(I32), this.op('Store32', offset)], () => [...value(I64), this.op('Store64')],
        () => [this.op('Load32', offset), this.op('Set', spare(I32))]])()
      const steps = [...early ? [this.op('Get', local)] : read(e), ...use]
      g.code.splice(g.at, 0, ...steps)
      if (early) e.code.splice(e.to + (g.code === e.code && g.at < e.to ? steps.length : 0), 0, this.op('Tee', local))
      return `add [${words(steps)}]${g.inLoop ? ' in a loop' : ''}; `
    }
    if (way <= 10) { // Save, change and restore a stack pointer.
      const pointer = below(4) ? 'SP' : 'Frame', local = spare(I32)
      const parts = [[this.op(`Read${pointer}`), this.op('Set', local)], [...value(I32), this.op(`Write${pointer}`)],
        [this.op('Get', local), this.op(`Write${pointer}`)]]
      const added = (below(3) ? parts : [pick(parts)]).map(steps => [steps, gap()])
      for (const [steps, g] of added.sort((a, b) => b[1].at - a[1].at)) g.code.splice(g.at, 0, ...steps)
      return `${added.length === 3 ? 'save, change and restore' : `[${words(added[0][0])}] for`} ${pointer}; `
    }
    if (!expressions.length) return ''
    const g = gap(), steps = [...read(pick(expressions)), this.op('Drop')]
    g.code.splice(g.at, 0, ...steps)
    return `add [${words(steps)}]; `
  }

  /** Change one instruction, or the nesting. */
  single(f, body) {
    const { below, pick } = this, places = []
    const walk = code => { code.forEach((n, at) => { places.push({ code, at, n }); n.parts?.forEach(walk) }); places.push({ code, at: code.length }) }
    walk(body)
    const { code, at, n } = pick(places)
    switch (below(7)) {
      case 0:
        if (!n) return ''
        code.splice(at, 1)
        return `drop ${name(n)}; `
      case 1:
        if (!n || !code[at + 1]) return '';
        [code[at], code[at + 1]] = [code[at + 1], code[at]]
        return `swap ${name(n)} with ${name(code[at])}; `
      case 2: case 3: {
        const found = places.filter(p => p.n?.op && operands(p.n.op).length)
        if (!found.length) return ''
        const p = pick(found), op = structuredClone(p.n.op), [holder, key] = pick(operands(op)), old = holder[key]
        holder[key] = typeof old === 'boolean' ? !old : below(2) ? pick(f.numbers) : below(2) || !old ? old + 1n : old - 1n
        p.code[p.at] = { op }
        return `${name(p.n)} becomes ${name({ op })}; `
      }
      case 4: {
        const found = places.filter(p => p.n?.op && ALIKE.some(tags => tags.includes(p.n.op.$)))
        if (!found.length) return ''
        const p = pick(found), op = { $: pick(ALIKE.find(tags => tags.includes(p.n.op.$))) }
        p.code[p.at] = { op }
        return `${name(p.n)} becomes ${op.$}; `
      }
      case 5: code.splice(at, 0, this.op('Br', BigInt(below(3)))); return 'add a branch; '
      default: {
        const found = places.filter(p => p.n?.nest)
        if (!found.length) return ''
        const p = pick(found)
        if (below(2)) p.code.splice(p.at, 1, ...p.n.parts[0]); else p.code.splice(p.at, 0, copy([p.n])[0])
        return `${name(p.n)} opened or repeated; `
      }
    }
  }
}
