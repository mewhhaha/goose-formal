// Run functions that are read one statement at a time against the same updates
// in JavaScript. The receipt says where fields, rows and free rows are, and
// every other byte of the page has to stay the same.
import assert from "node:assert/strict";

class Fault extends Error {}
function at(rows, i) {
  if (i < 0n || i >= BigInt(rows.length)) throw new Fault();
  return rows[Number(i)];
}
const T_EOF = 0n, T_IDENT = 1n, T_GT = 40n, T_SHR = 44n, T_INVALID = 255n;
// Skip the tokens that the lexer refused.
function refresh(cursor) {
  let place = cursor.at, kind = T_EOF;
  if (place < cursor.end) {
    kind = at(cursor.tokens, place).kind;
    while (kind === T_INVALID && place + 1n < cursor.end) kind = at(cursor.tokens, ++place).kind;
  }
  Object.assign(cursor, {at: place, kind});
}
function advance(cursor) {
  const token = cursor.at, following = exact(token + 1n);
  cursor.half_angle = false;
  if (following < cursor.end) {
    cursor.at = following;
    cursor.kind = at(cursor.tokens, following).kind;
    if (cursor.kind === T_INVALID) refresh(cursor);
  } else refresh(cursor);
  return token;
}
// The proof says nothing about inputs that lead to an error report.
function report() { throw new Fault(); }
function parseError(cursor) {
  cursor.failed = true;
  const reported = cursor.at < cursor.end && at(cursor.tokens, cursor.at).kind === T_EOF && (at(cursor.tokens, cursor.at).flags & 1n) !== 0n;
  if (!cursor.tentative && !reported) report();
}
// Remove every row of the listed arrays, or of all arrays, and set the listed scalars.
function reset(record, values = {}) {
  for (const [name, old] of Object.entries(record)) if (Array.isArray(old)) record[name] = [];
  for (const name of Object.keys(values)) assert(name in record, name);
  Object.assign(record, values);
}
// The most rows that a resized array has room for in the test. Nothing is claimed about more.
const ROOM = 1100;
// Give an array another length. New rows hold the fill value.
function resize(rows, length, fill) {
  if (length < 0n || length > BigInt(ROOM)) throw new Fault();
  while (rows.length < Number(length)) rows.push(fill);
  rows.length = Number(length);
}
const word = x => BigInt.asIntN(32, x);
// A checked conversion to 32 bits, which stops when the number does not fit.
function narrow(x) { if (word(x) !== x) throw new Fault(); return x; }
// A sum of 64 bits, which stops when it overflows.
function exact(x) { if (word64(x) !== x) throw new Fault(); return x; }
// The number of an entry, which is added when it has none.
function intern(numbers, entries, id) {
  const known = at(numbers, id);
  if (known >= 0n) return known;
  const next = BigInt(entries.length);
  numbers[Number(id)] = next;
  entries.push(narrow(id));
  return next;
}
// The optimized code does not check 64-bit sums.
const word64 = x => BigInt.asIntN(64, x);
const next = x => word64(x + 1n);
// Reuse the row behind the used ones, or add one.
function put(rows, used, row) {
  if (used < BigInt(rows.length)) { at(rows, used); rows[Number(used)] = row; }
  else rows.push(row);
}
// Declared in selfhost/model.goose.
const TY_ARRAY = 5n, TY_REF = 7n, TY_STRUCT = 8n, TY_ENUM = 9n, TY_TUPLE = 13n;
const N_STRUCT = 5n, F_PAD = 1n << 19n, F_VARIABLE_MODE = 1n << 31n, F_ROOT = 1n << 43n;
const N_BLOCK = 11n, N_NAME = 17n, N_IF = 27n, N_ARM = 32n, N_RETURN = 33n, N_BINDING = 48n, N_PATTERN = 52n, F_REFERENCE = 32n;
const A_VAR = 1n, A_LIMITED = 2n, A_GROW = 3n, A_GROWSHRINK = 4n;
const first = (rows, id) => id >= 0n && id < BigInt(rows.length) ? rows[Number(id)] : 2147483647n;
const WCHK_TY_TUPLE = 6n, WCHK_TY_NOMINAL = 8n;
const S_FUNCTION = 1n, S_GLOBAL = 2n, S_BUILTIN = 64n, F_THREAD = 65536n, F_DISPATCH = 1n << 33n;
const N_MEMBER = 21n, N_INDEX = 22n, N_SLICE = 23n, N_CALL = 20n, N_WHILE = 28n, N_LOOP = 30n, N_MATCH = 31n, N_GUARD = 44n;
const TYPE_U8 = 6n, TF_OPTIONAL = 2n;
const TY_BOOL = 2n, TY_INT = 3n, TY_FLOAT = 4n, TY_FN = 10n, TF_UNSIGNED = 1n, F_BOUND_TYPE = 1n << 28n;
const N_FIELD = 6n, N_VARIABLE = 10n, N_ARRAY = 24n, N_INTEGER = 12n, N_FLOAT = 13n, N_BOOL = 15n, N_UNARY = 18n, T_MINUS = 22n;
const kind = (p, id) => id < 0n || id >= BigInt(p.types.length) ? 0n : p.types[Number(id)].kind;
// `(1 << n) - 1` with the shift count and the overflow of the machine.
const mask = n => BigInt.asIntN(64, (1n << (n & 63n)) - 1n);
// The encoding of Wasm instructions, for the functions that write them.
function unsigned(value) {
  const out = [];
  for (let n = BigInt.asUintN(64, value);;) {
    const digit = n & 127n;
    n >>= 7n;
    if (n === 0n) return [...out, digit];
    out.push(digit | 128n);
  }
}
function signed(n) {
  const out = [];
  for (;;) {
    const digit = n & 127n;
    n >>= 7n;
    if (n === (digit & 64n ? -1n : 0n)) return [...out, digit];
    out.push(digit | 128n);
  }
}
const op = (f, opcode, number) => { f.code.push(opcode, ...unsigned(number)); };
const access = (f, opcode, alignment) => { f.code.push(opcode, alignment, 0n); };
const constant = (f, number, wide) => { f.code.push(wide ? 0x42n : 0x41n, ...signed(wide ? number : word(number))); };
function slotSize(p, id, wide) {
  if (id < 0n || id >= BigInt(p.types.length)) return 0n;
  const {kind, array_kind, count, size, storage, length_storage} = at(p.types, id);
  if (kind === TY_REF && length_storage === 0n) return 10n;
  if (id >= 13n && kind === TY_ARRAY && ([A_VAR, A_GROW, A_GROWSHRINK].includes(array_kind) || array_kind === A_LIMITED && count < 0n)) return wide ? 48n : 24n;
  if (kind === TY_INT && storage === 1n || kind === TY_FN) return 8n;
  return id >= 13n && [TY_ARRAY, TY_STRUCT, TY_ENUM].includes(kind) && size === 0n ? 1n : size;
}
const ADDRESS = wide => wide ? 0x7en : 0x7fn;
// Notes where an instruction begins, so that a later pass can change it.
function note(f, opcode, operand) {
  // -O2 keeps the low 32 bits of the recorded operand. The instruction
  // itself uses the whole slot, even outside the source entry condition.
  if (f.record_events) f.events.push({start: BigInt(f.code.length), operand: word(operand), opcode});
}
function get(f, slot) {
  if (slot >= f.params) note(f, 0x20n, slot);
  op(f, 0x20n, slot);
}
function slotAddress(f, wide, address, index, offset) {
  get(f, address);
  get(f, index);
  f.code.push(0x42n, 3n, 0x86n, ...wide ? [0x7cn] : [0xa7n, 0x6an]);
  if (offset !== 0n) { constant(f, offset, wide); f.code.push(wide ? 0x7cn : 0x6an); }
}
function set(f, slot) {
  if (slot >= f.params) note(f, 0x21n, slot);
  op(f, 0x21n, slot);
}
function save(f, type) {
  const slot = word64(f.params + BigInt(f.locals.length));
  f.locals.push(type);
  note(f, 0x21n, slot);
  op(f, 0x21n, slot);
  return slot;
}
// The place of a symbol's slot: by its number, or in a table with a size that is a power of two.
function slotOf(f, symbol) {
  const last = BigInt(f.slots.length) - 1n;
  if (f.slot_base >= 0n) {
    const index = word64(symbol - f.slot_base);
    return index >= 0n && index < last ? index : last;
  }
  let place = symbol & last;
  for (let probes = 0; at(f.slots, place).symbol >= 0n && at(f.slots, place).symbol !== symbol; place = place + 1n & last)
    if (++probes > f.slots.length) throw new Fault(); // It never ends.
  return place;
}
// The variables that a function captures, in the order of their list. One that never ends gives no answer.
function* captures(m, node) {
  const row = node >= 0n && node < BigInt(m.capture_row_by_node.length) ? at(m.capture_row_by_node, node) : -1n;
  let i = row < 0n ? -1n : at(m.capture_rows, row).head;
  for (let round = 0; i >= 0n; i = at(m.captures, i).next) {
    if (++round > m.captures.length) throw new Fault();
    yield at(m.captures, i);
  }
}
const owner = (p, id) => id >= 13n && kind(p, id) === TY_ARRAY &&
  ([A_VAR, A_GROW, A_GROWSHRINK].includes(at(p.types, id).array_kind) || at(p.types, id).array_kind === A_LIMITED && at(p.types, id).count < 0n);
// The bytes of an array's length that stands before its elements, or 0.
function prefix(p, id) {
  const {array_kind, count} = at(p.types, id);
  if (array_kind !== A_LIMITED || owner(p, id)) return 0;
  return count < 256n ? 1 : count < 65536n ? 2 : count < 1n << 32n ? 4 : 8;
}
// Append a row to a list that is linked by numbers. Its two ends stand in another record.
// Changes a signed byte and a flag of a row of examples/live_rows.
function retag(b, i, tag, on) {
  const fact = at(b.facts, i);
  if (fact.tag === tag) return;
  if (fact.on) b.notes.push(fact.key);
  Object.assign(fact, {tag, on});
}

// Keeps what the variable was if its branch began after it, and lists a new narrowing.
function flow(c, id, assigned, maybeassigned, narrowed, linear = {}) {
  const v = at(c.variables, id), next = {assigned, maybeassigned, narrowed, ...linear};
  if (Object.entries(next).every(([name, value]) => v[name] === value)) return;
  if (v.born < c.flow_stamp) {
    const {lin_state, lin_empty, lin_claim, lin_at} = v;
    c.flow_trail.push({variable: id, assigned: v.assigned, maybeassigned: v.maybeassigned, narrowed: v.narrowed, lin_state, lin_empty, lin_claim, lin_at});
  }
  if (narrowed >= 0n && v.narrowed < 0n) {
    const list = c.narrowed_variables, count = c.narrowed_count;
    if (count === BigInt(list.length)) list.push(id);
    else {
      at(list, count);
      list[Number(count)] = id;
    }
    c.narrowed_count++;
  }
  Object.assign(v, next);
}
function link(rows, list, value) {
  const id = BigInt(rows.length);
  rows.push({...value, next: -1n});
  if (list.last < 0n) list.first = id; else at(rows, list.last).next = id;
  Object.assign(list, {last: id, count: next(list.count)});
}

// Add a row to the syntax tree and give its number.
function node(p, kind, token) {
  const columns = {integer: 0n, flags: 0n, kind, token, first: -1n, last: -1n, next: -1n, left: -1n, right: -1n, third: -1n,
    type_id: -1n, symbol: -1n, scope: -1n, aux: -1n};
  p.nodes.push(columns);
  return BigInt(p.nodes.length) - 1n;
}
// Put a node and those linked behind it at the end of a list.
function append(p, parent, child) {
  if (child < 0n) return;
  const owner = at(p.nodes, parent);
  if (owner.last < 0n) owner.first = word(child); else at(p.nodes, owner.last).next = word(child);
  let last = child;
  // Check the link before counting a visit. A dangling child traps, but
  // a repeated node would leave the Wasm loop running indefinitely.
  for (let turns = 0; at(p.nodes, last).next >= 0n; last = at(p.nodes, last).next) {
    if (++turns > p.nodes.length) throw new ProbeCycle();
  }
  owner.last = word(last);
}
// The width of a region. A struct or an enum needs the layout of all its fields and is left out.
class WidthLimit extends Fault {}
class ProbeCycle extends Fault {}
function width(p, id, depth = 0) {
  if (depth > 20) throw new WidthLimit(); // The type contains itself.
  if (id < 0n || id >= BigInt(p.types.length)) return 0n;
  const type = p.types[Number(id)], done = 1n << 20n;
  if (type.cc_memo_id === id && type.cc_memo_flags & done) return type.cc_region_width_cache;
  if (type.kind === TY_STRUCT || type.kind === TY_ENUM) throw new WidthLimit();
  // Whether the type is an image is kept in two bits.
  const memo = (keep, bits) => {
    if (type.cc_memo_id !== id) Object.assign(type, {cc_memo_id: id, cc_memo_flags: 0n});
    type.cc_memo_flags = type.cc_memo_flags & keep | bits;
  };
  let image = type.cc_memo_id === id ? type.cc_memo_flags >> 2n & 3n : 0n;
  if (!image) {
    image = type.kind === TY_ARRAY && (type.array_kind === A_VAR || type.array_kind === A_LIMITED && type.count < 0n) ? 2n : 1n;
    memo(~12n, image << 2n);
  }
  let result = 0n;
  if (image === 2n) result = 1n;
  else if (type.kind === TY_ARRAY) result = ![0n, A_VAR, A_LIMITED].includes(type.array_kind) ? 1n : 0n;
  else if (type.kind === TY_TUPLE) {
    let turns = 0;
    for (let field = type.first; field >= 0n; field = at(p.nodes, field).next) {
      if (++turns > 20) throw new WidthLimit(); // It never ends.
      result += width(p, at(p.nodes, field).type_id, depth + 1);
    }
  }
  memo(-1n, 0n);
  type.cc_region_width_cache = word(result);
  type.cc_memo_flags |= done;
  return result;
}

// A recursive layout beyond this small oracle is distinct from a reached bad read.
class FrameLimit extends Fault {}

// The nodes of a list, which are linked by numbers.
function* linked(p, id) {
  for (let turns = 0; id >= 0n; id = at(p.nodes, id).next) {
    if (++turns > 20) throw new FrameLimit(); // It never ends.
    yield at(p.nodes, id);
  }
}
// The Wasm backend keeps its answers on a type in pairs of bits, below the number of the type.
function remembered(p, frozen, id, predicate, compute) {
  const type = at(p.types, id), shift = 2n * predicate, own = type.codegen_memo >> 16n === id + 1n;
  const bits = own ? type.codegen_memo >> shift & 3n : 0n;
  if (bits & 1n) return bits === 3n;
  const answer = compute(type);
  if (!frozen) {
    const memo = type.codegen_memo >> 16n === id + 1n ? type.codegen_memo : id + 1n << 16n;
    type.codegen_memo = memo & ~(3n << shift) | (answer ? 3n : 1n) << shift;
  }
  return answer;
}
const encoded = (p, id) => id >= 0n && id < BigInt(p.types.length) &&
  (at(p.types, id).storage === 1n || kind(p, id) === TY_REF && at(p.types, id).length_storage === 0n);
function byteRecord(p, frozen, id) {
  if (id < 13n || kind(p, id) !== TY_STRUCT) return false;
  return remembered(p, frozen, id, 0n, type => {
    if (type.declaration >= 0n) {
      const {kind, flags} = at(p.nodes, type.declaration);
      if (kind === N_STRUCT && flags & F_ROOT) return false;
    }
    for (const field of linked(p, type.first)) if (!(field.flags & F_PAD) && encoded(p, field.type_id)) return true;
    return false;
  });
}
const enumImage = (p, id) => kind(p, id) === TY_ENUM && (at(p.types, id).flags & F_VARIABLE_MODE) !== 0n;
function recordImage(p, frozen, id, depth = 0) {
  if (depth > 20) throw new FrameLimit(); // The type contains itself.
  if (id < 13n || kind(p, id) !== TY_STRUCT || byteRecord(p, frozen, id) || at(p.types, id).tail < 0n) return false;
  return remembered(p, frozen, id, 2n, type => {
    const tail = at(p.nodes, type.tail).type_id;
    if (kind(p, tail) !== TY_ARRAY) return enumImage(p, tail) || recordImage(p, frozen, tail, depth + 1);
    const {array_kind, count} = at(p.types, tail);
    return array_kind === A_VAR || array_kind === A_LIMITED && count < 0n;
  });
}
function frameOwner(p, frozen, id) {
  if (kind(p, id) !== TY_STRUCT) return false;
  for (let turns = 0; kind(p, id) === TY_STRUCT; id = at(p.nodes, at(p.types, id).tail).type_id) {
    if (++turns > 20) throw new FrameLimit(); // It never ends.
    if (byteRecord(p, frozen, id) || at(p.types, id).tail < 0n) return false;
  }
  return owner(p, id) && [A_GROW, A_GROWSHRINK].includes(at(p.types, id).array_kind);
}
const imageOwner = (p, frozen, id) => byteRecord(p, frozen, id) || recordImage(p, frozen, id);

// The C backend keeps its answers on a type in the same way. What a struct or an enum needs
// beyond the bits that are already there is left out.
const own = (p, id) => at(p.types, id).cc_memo_id === id ? at(p.types, id).cc_memo_flags : 0n;
function mark(p, id, keep, bits) {
  const flags = own(p, id);
  Object.assign(at(p.types, id), {cc_memo_id: id, cc_memo_flags: flags & keep | bits});
}
function recalled(p, id, shift, compute) {
  if (id < 0n || id >= BigInt(p.types.length)) return false;
  const bits = own(p, id) >> shift & 3n;
  if (bits) return bits === 2n;
  const answer = compute(at(p.types, id));
  mark(p, id, ~(3n << shift), (answer ? 2n : 1n) << shift);
  return answer;
}
// Whether the size of a type is known, but not that of its value.
function oneImage(p, id) {
  const known = own(p, id) & 3n;
  if (!known) throw new FrameLimit();
  return known === 2n;
}
// Whether the size of a type is fixed (0), the length of its value decides (1), or it owns a pool (2).
function sizeClass(p, id, depth = 0) {
  if (id < 0n) return 0n;
  if (depth > 20) throw new Fault(); // The type contains itself.
  const known = own(p, id) & 3n;
  if (known) return known - 1n;
  const type = at(p.types, id), {kind, array_kind, count, declaration} = type;
  let answer = 0n;
  if (kind === TY_INT) answer = type.storage !== 0n ? 1n : 0n;
  else if (kind === TY_REF) answer = type.length_storage === 0n ? 1n : 0n;
  else if (kind === TY_ARRAY) answer = array_kind === 0n || array_kind === A_LIMITED && count >= 0n ? 0n : array_kind === A_VAR || array_kind === A_LIMITED ? 1n : 2n;
  else if (kind === TY_ENUM && !(type.flags & F_VARIABLE_MODE)) answer = 0n;
  else {
    if (kind === TY_ENUM) answer = 1n;
    const named = declaration >= 0n;
    if (named && (kind === TY_STRUCT || kind === TY_ENUM)) {
      for (const {flags, type_id} of linked(p, at(p.nodes, declaration).first)) {
        if (flags & F_PAD) continue;
        const part = sizeClass(p, type_id, depth + 1);
        if (part > answer) answer = part;
      }
    }
    if (answer > 0n && kind === TY_STRUCT && named) {
      const {kind: declared, flags} = at(p.nodes, declaration);
      if (declared === N_STRUCT && flags & F_ROOT) answer = 2n;
    }
  }
  mark(p, id, ~3n, answer + 1n);
  return answer;
}
const imageType = (p, id) => recalled(p, id, 2n, type => {
  if (type.kind === TY_ARRAY) return type.array_kind === A_VAR || type.array_kind === A_LIMITED && type.count < 0n;
  if (type.kind !== TY_STRUCT && type.kind !== TY_ENUM || !oneImage(p, id)) return false;
  if (type.kind === TY_STRUCT) throw new FrameLimit();
  return true;
});
function selfRun(p, id) {
  if (id < 0n) return false;
  const type = at(p.types, id);
  return type.kind === TY_ARRAY && type.array_kind === A_GROW && recalled(p, type.element, 4n, element => {
    if (element.kind !== TY_STRUCT || !oneImage(p, type.element)) return false;
    throw new FrameLimit();
  });
}
const tailStruct = (p, id) => recalled(p, id, 24n, type => {
  if (type.kind === TY_STRUCT) throw new FrameLimit();
  return false;
});
function frameSize(p, id, depth = 0) {
  if (depth > 20) throw new FrameLimit(); // The type contains itself.
  if (id < 0n || id >= BigInt(p.types.length)) return 0n;
  const type = at(p.types, id), done = 1n << 21n;
  if (own(p, id) & done) return type.cc_frame_size_cache;
  let size = 0n;
  if (imageType(p, id)) size = 24n;
  else if (selfRun(p, id)) size = 32n;
  else {
    if (type.kind === TY_STRUCT || type.kind === TY_ENUM) throw new FrameLimit();
    if (tailStruct(p, id)) size = word64(8n + frameSize(p, at(p.nodes, type.tail).type_id, depth + 1));
    else if (type.kind !== TY_TUPLE) size = type.size;
    else for (const field of linked(p, type.first)) {
      const part = at(p.types, field.type_id);
      size = word64(size + (part.kind === TY_REF || part.kind === TY_INT && part.storage !== 0n ? 8n : frameSize(p, field.type_id, depth + 1)));
    }
  }
  type.cc_frame_size_cache = size;
  mark(p, id, -1n, done);
  return size;
}
// Whether a value holds a reference that is relative to a place, or only one that is relative to its own.
const relative = (p, id, own = false, depth = 0) => recalled(p, id, own ? 10n : 8n, type => {
  if (depth > 20) throw new FrameLimit(); // The type contains itself.
  if (type.kind === TY_REF) return type.length_storage >= 0n && (!own || type.pool < 0n);
  if (type.kind === TY_ARRAY)
    return (type.array_kind === 0n || type.array_kind === A_LIMITED && type.count >= 0n) && relative(p, type.element, own, depth + 1);
  for (const {flags, type_id} of parts(p, type)) {
    if (flags & F_PAD || type.kind === TY_TUPLE && kind(p, type_id) === TY_REF) continue;
    if (relative(p, type_id, own, depth + 1)) return true;
  }
  return false;
});
// The fields of a struct or a tuple, or the variants of an enum.
function parts(p, type) {
  if ((type.kind === TY_STRUCT || type.kind === TY_ENUM) && type.declaration >= 0n) return linked(p, at(p.nodes, type.declaration).first);
  return linked(p, type.kind === TY_TUPLE ? type.first : -1n);
}
// Whether every value of a type takes the same number of bytes.
const fixed = (p, id, depth = 0) => id < 0n || id >= BigInt(p.types.length) || recalled(p, id, 12n, type => {
  if (depth > 20) throw new Fault(); // The type contains itself.
  if (type.kind === TY_INT) return type.storage === 0n;
  if (type.kind === TY_REF) return type.length_storage !== 0n;
  if (type.kind === TY_ARRAY)
    return (type.array_kind === 0n || type.array_kind === A_LIMITED && type.count >= 0n) && fixed(p, type.element, depth + 1);
  if (type.kind === TY_ENUM && type.flags & F_VARIABLE_MODE) return false;
  for (const {flags, type_id} of parts(p, type)) if (!(flags & F_PAD) && !fixed(p, type_id, depth + 1)) return false;
  return true;
});
// With no fields, a struct size miss stores class zero without making a recursive call.
const emptyFields = (p, type) => type.declaration < 0n || p.nodes[Number(type.declaration)]?.first < 0n;

// A self link and a trailing byte array can form a self-relative image.
const selfRelative = (p, id) => recalled(p, id, 4n, type => {
  if (type.kind !== TY_STRUCT) return false;
  if (!(own(p, id) & 3n) && emptyFields(p, type)) mark(p, id, ~3n, 1n);
  if (!oneImage(p, id)) return false;
  let link = false, text = false;
  for (const {flags, type_id, next} of linked(p, at(p.nodes, type.declaration).first)) {
    if (flags & F_PAD) continue;
    const t = at(p.types, type_id);
    if (t.kind === TY_REF && t.element === id && t.length_storage > 0n && t.pool < 0n && !(t.flags & TF_OPTIONAL)) link = true;
    else if (t.kind === TY_ARRAY && t.array_kind === A_VAR && t.element === TYPE_U8 && next < 0n) text = true;
    else if ((t.kind !== TY_INT && t.kind !== TY_BOOL) || t.storage !== 0n) return false;
  }
  return link && text;
});
// Whether a struct holds only numbers and relative references to parts whose image has a fixed size.
const flat = (p, id) => recalled(p, id, 6n, type => {
  if (type.kind !== TY_STRUCT) return false;
  if (!(own(p, id) & 3n) && emptyFields(p, type)) mark(p, id, ~3n, 1n);
  if (!oneImage(p, id)) return false;
  let found = false;
  for (const {flags, type_id} of linked(p, at(p.nodes, type.declaration).first)) {
    if (flags & F_PAD) continue;
    const {kind, length_storage, pool, element} = at(p.types, type_id);
    if (kind === TY_REF && length_storage >= 0n && pool >= 0n) {
      if (!imageType(p, element) && (!fixed(p, element) || width(p, element) !== 0n || frameSize(p, element) !== at(p.types, element).size)) return false;
      found = true;
    } else if (kind !== TY_INT && kind !== TY_BOOL) return false;
  }
  return found;
});
const composite = (p, id) => [TY_ARRAY, TY_STRUCT, TY_ENUM, TY_TUPLE].includes(kind(p, id));
const indirect = (p, id) => composite(p, id) && frameSize(p, id) > 4096n;
// Whether the caller gives the place for a result.
const placed = (p, id) => recalled(p, id, 16n, type => {
  if (imageType(p, id) || selfRun(p, id)) return true;
  if (type.kind !== TY_TUPLE) return [TY_ARRAY, TY_STRUCT, TY_ENUM].includes(type.kind) && fixed(p, id) && relative(p, id);
  for (const {type_id} of linked(p, type.first))
    if (kind(p, type_id) !== TY_REF && relative(p, type_id) && !fixed(p, type_id)) return false;
  return relative(p, id);
});
function channels(p, id) {
  if (kind(p, id) !== TY_TUPLE) return false;
  if (indirect(p, id)) return true;
  for (const {type_id} of linked(p, at(p.types, id).first)) if (composite(p, type_id)) return true;
  return false;
}
const resultIndirect = (p, id) => channels(p, id) || indirect(p, id) || placed(p, id);
const regionValue = (p, frozen, id) => owner(p, id) || frameOwner(p, frozen, id) || imageOwner(p, frozen, id) || enumImage(p, id);
// Whether a node hands on the memory of its result.
function forwards(p, id) {
  const {kind, flags, symbol} = at(p.nodes, id);
  if (kind === N_CALL) return !(flags & F_DISPATCH) && (symbol < 0n || !(at(p.symbols, symbol).flags & S_BUILTIN));
  return [N_BLOCK, N_IF, N_GUARD, N_MATCH, N_LOOP, N_WHILE].includes(kind);
}
// The type of one result of a function.
function resultAt(p, id, index) {
  if (id > -2n && kind(p, id) !== TY_TUPLE) return id;
  let ordinal = 0n;
  for (const part of linked(p, id <= -2n ? -2n - id : at(p.types, id).first)) if (ordinal++ === index) return part.type_id;
  return -1n;
}

// The C code that is written behind `out`, one byte in each row.
function print(out, text) { for (const byte of Buffer.from(text, "ascii")) out.push(BigInt(byte)); }
// Take the next number of a temporary in the C code.
function serial(f) { const id = f.serial; f.serial = next(id); return id; }

// A function of examples/two_writers that others call.
function addRow(book, key) {
  book.count = word64(book.count + 1n);
  return BigInt(book.rows.push({next: -1n, key, on: 0n}) - 1);
}

// A function of examples/loop_writers/turns.goose that others call.
function noteRow(book, next, key) {
  book.rows.push({next, key});
  book.count = word64(book.count + 1n);
}

// Two functions of examples/known/partial.goose that others call.
function stampRow(book, i, key) {
  const change = {5: [7n, 3n], 6: [9n, 4n], 7: [11n, 5n]}[key];
  if (change) [at(book.rows, i).small, book.last] = change;
  if (book.last > key) book.count = i;
}
function stampBoth(book, i, first, second) {
  stampRow(book, i, first);
  book.spare = second;
  stampRow(book, i, second);
  if (at(book.rows, i).on) book.count = first; else book.last = at(book.rows, i).key;
}
function claimRow(book, i, key) {
  if (at(book.rows, i).key !== key) report();
  book.count = exact(i + 1n);
  if (key !== 5n && key !== 6n) return book.last;
  [at(book.rows, i).small, book.last] = key === 5n ? [7n, 3n] : [9n, 4n];
  return key - 4n;
}

// The symbol at the start of a place, or a negative number.
function placeRoot(p, node) {
  for (let steps = 0; node >= 0n; steps++) {
    const {kind, symbol, left} = at(p.nodes, node);
    if (kind === N_NAME) return symbol;
    if (![N_MEMBER, N_INDEX, N_SLICE, N_UNARY].includes(kind) || steps > p.nodes.length) break;
    node = left;
  }
  // A cycle has no answer.
  if (node >= 0n && [N_MEMBER, N_INDEX, N_SLICE, N_UNARY].includes(at(p.nodes, node).kind)) throw new ProbeCycle();
  return -2n;
}
function tokenText(p, token) {
  if (token < 0n || token >= BigInt(p.tokens.length)) return [];
  const {start, end} = p.tokens[Number(token)];
  if (start < 0n || start > end || end > BigInt(p.text.length)) throw new Fault();
  return p.text.slice(Number(start), Number(end));
}
function sameName(p, a, b) {
  if (a === b) return true;
  const known = [a, b].every(i => i >= 0n && i < BigInt(p.tokens.length));
  const [left, right] = known ? [p.tokens[Number(a)], p.tokens[Number(b)]] : [];
  if (known && left.kind === T_IDENT && right.kind === T_IDENT && left.text_start > 0n && right.text_start > 0n) return left.text_start === right.text_start;
  return tokenText(p, a).join() === tokenText(p, b).join();
}
// Finds the field that a symbol names, and gives the symbol its type.
function resolveComponent(p, id) {
  const symbol = at(p.symbols, id);
  if (symbol.component_owner < 0n || symbol.component >= 0n) return true;
  const type = at(p.symbols, symbol.component_owner).type_id;
  if (type < 0n) return false;
  const {kind, declaration, size, flags} = at(p.types, type);
  if (kind !== TY_STRUCT || declaration < 0n) return false;
  const struct = at(p.nodes, declaration);
  if (struct.kind !== N_STRUCT || !(struct.flags & F_ROOT) || size < 0n) return false;
  let field = struct.first;
  for (let steps = 0; field >= 0n; steps++) {
    if (steps > p.nodes.length) throw new ProbeCycle();
    const {flags, token, next} = at(p.nodes, field);
    if (!(flags & F_PAD) && sameName(p, token, symbol.name_token)) break;
    field = next;
  }
  if (field < 0n || at(p.nodes, field).type_id < 0n) return false;
  const found = at(p.nodes, field);
  Object.assign(symbol, {component: field, type_id: found.type_id});
  if (found.flags & 2n || flags & 4n) symbol.flags &= ~8n;
  return true;
}
const UPDATES = {
  cc_map_value([p, f], type, value, target) {
    const count = width(p, type);
    if (count === 0n) return;
    f.publications_used = 1n;
    const links = serial(f);
    print(f.out, `GPublication g_links${links}[${count}];\ng_map_${type}(g_ref(&g_v${value}),g_v${target},g_links${links});\n`);
  },
  cc_emit_simple_while_leaf([p, f], index) {
    const {kind, symbol, type_id, integer} = at(p.nodes, index);
    if (kind === N_NAME) print(f.out, `g_s${symbol}`);
    else print(f.out, `(g_t${type_id})UINT64_C(${BigInt.asUintN(64, integer)})`);
  },
  cc_stage_leave([, f], depth) {
    // Every stage has five words. The fourth is its mark, the last its depth.
    for (let index = f.stages.length; index > 0;) {
      index -= 5;
      const word = i => at(f.stages, BigInt(index + i)).value;
      if (word(4) > depth && word(3) >= 0n) print(f.out, `g_stage_regions[${word(3)}]=NULL;\n`);
    }
  },
  cc_channel_target([, f], address, type, ordinal) {
    const target = serial(f);
    print(f.out, `GRef g_v${target}=0;\ng_v${target}=`);
    if (f.channels.some(c => c.address === address && c.run_capability < 0n)) {
      print(f.out, `((GRef*)g_address(g_v${address}))[${ordinal}];\n`);
    } else {
      print(f.out, `g_offset(g_v${address},offsetof(g_t${type},f${ordinal}));\n`);
    }
    return target;
  },
  cc_run_skip([p, f], array) { print(f.out, `g_self_skip_${at(p.types, array).element}`); },
  cc_run_writer([f], header) {
    const raw = serial(f), array = `g_writer_array${raw}`;
    print(f.out, `GArray ${array};memcpy(&${array},g_address(g_v${header}),sizeof(GArray));\n`);
    print(f.out, `GImage g_writer${raw}={${array}.region->stack.top,${array}.region->stack.top,${array}.region};\n`);
    const owner = serial(f);
    print(f.out, `GRef g_v${owner}=0;\ng_v${owner}=g_ref(&g_writer${raw});\n`);
    return owner;
  },
  cc_image_padding([f], owner, bytes) {
    if (bytes <= 0n) return;
    const cursor = serial(f), region = `g_pad_region${cursor}`, pad = `g_pad${cursor}`;
    print(f.out, `GRegion *${region}=((GImage*)g_address(g_v${owner}))->region;\n`);
    print(f.out, `uint8_t *${pad}=g_image_space(${region},${bytes});memset(${pad},0,${bytes});g_image_advance(${region},${pad}+${bytes});\n`);
  },
  life_fp_map_clear([m]) {
    // A count beyond the list has no answer, and neither has a key outside of the table.
    for (let i = 0n; i < m.touched_len; i++) at(m.keys, at(m.touched, i));
    for (let i = 0n; i < m.touched_len; i++) m.keys[Number(m.touched[Number(i)])] = -1n;
    m.touched_len = 0n;
    m.count = 0n;
  },
  life_depth_note([l], depths, depth) {
    if (depth <= 0n) return;
    const rows = l.map_depths, end = BigInt(rows.length);
    let place = depths;
    while (place < end && at(rows, place) < depth) place++;
    if (place < end && at(rows, place) === depth) return;
    rows.push(depth);
    for (let slot = end; slot > place; slot--) rows[Number(slot)] = at(rows, slot - 1n);
    at(rows, place);
    rows[Number(place)] = depth;
  },
  life_summary_insert([l], key, index, frame) {
    const slots = l.summary_slots, mask = BigInt(slots.length) - 1n;
    let slot = key & mask;
    // Even a table with a hole can cycle if the mask skips the hole.
    // The compiled code would not return on a repeated probe.
    for (let probes = 0; at(slots, slot).index >= 0n; slot = slot + 1n & mask)
      if (++probes >= slots.length) throw new ProbeCycle();
    const entry = () => ({key, index: word(index), frame: word(frame)});
    slots[Number(slot)] = entry();
    const recent = key & l.summary_l1_mask;
    at(l.summary_l1, recent);
    l.summary_l1[Number(recent)] = entry();
    l.summary_slot_count = word64(l.summary_slot_count + 1n);
  },
  cg_image_owner([p, {cg_type_memos_frozen: frozen}], id) { return Number(imageOwner(p, frozen, id)); },
  cg_region_value([p, {cg_type_memos_frozen: frozen}], id) {
    return Number(regionValue(p, frozen, id));
  },
  cc_result_indirect([p], id) { return Number(resultIndirect(p, id)); },
  cc_receives([p], id) { return Number(width(p, id) > 0n || resultIndirect(p, id)); },
  cg_forward_result_channel([p, {cg_type_memos_frozen: frozen}], id, ordinal) {
    if (!forwards(p, id)) return 0;
    const {kind, type_id} = at(p.nodes, id);
    return Number(kind === N_CALL || regionValue(p, frozen, resultAt(p, type_id, ordinal)));
  },
  cc_flat_relative_image([p], id) { return Number(flat(p, id)); },
  cc_bounded_relative_image([p], id) { return Number(flat(p, id) || selfRelative(p, id)); },
  cc_flat_image_reference([p], id) {
    if (id < 0n) return 0;
    const t = at(p.types, id);
    if (t.kind !== TY_REF || t.length_storage >= 0n || (t.flags & TF_OPTIONAL)) return 0;
    return Number(flat(p, t.element) || selfRelative(p, t.element));
  },
  // The name of a field in a record inside another one has both names.
  cg_push_parameter_use([m, use]) {
    const at = m["batch.parameter_uses_len"];
    put(m["batch.parameter_uses"], at, {...use});
    m["batch.parameter_uses_len"] = next(at);
  },
  cg_region_call([m, f], callee, node) {
    if (!m.regions_enabled || callee < 0n) return;
    const call = {caller: f.function_index, callee, live: f.region_live, node, next: -1n};
    if (!m["batch.active"]) { m.region_calls.push(call); return; }
    const rows = m["batch.calls"], index = m["batch.calls_len"];
    if (index === BigInt(rows.length)) rows.push(call);
    else { at(rows, index); rows[Number(index)] = call; }
    m["batch.calls_len"] = exact(index + 1n);
  },
  life_summary_seen([l, effect], index) {
    Object.assign(at(l.summaries, index), {
      places: effect.places, refs: effect["value.refs"], contents: effect["value.contents"], place: effect["value.place"],
    });
  },
  life_summary_base_hash([effect], site) {
    let hash = next(site) * 14029467366897019727n ^ effect.kind * 1609587929392839161n ^ (effect.cell + 1n) * 9650029242287828579n ^
      (effect["value.type_id"] + 1n) * 12682985525061530331n ^ (effect.field + 2n) * 6364136223846793005n;
    if (site < -1n) hash ^= 0x9e3779b97f4a7c15n;
    if (effect.kind === 4n) hash ^= effect.places * 2870177450012600261n;
    return word64(hash);
  },
  cc_field_index([f], field) {
    const indices = f["layout.field_indices"];
    return field < 0n || field >= BigInt(indices.length) ? -1n : at(indices, field).value;
  },
  cc_is_packed([f], id) {
    const packed = f["layout.packed_structs"];
    return Number(id >= 0n && id < BigInt(packed.length) && at(packed, id).value !== 0n);
  },
  inner_sum([o]) { return o["part.open"] ? exact(o["part.count"] + o.count) : exact(o["tail.count"] - o.total); },
  inner_key([o], i) {
    const rows = o["part.rows"];
    return i < 0n || i >= BigInt(rows.length) ? -1n : at(rows, i).key;
  },
  inner_note([o], key) {
    const place = BigInt(o["part.rows"].length);
    if (o["part.open"]) o["part.rows"].push({key, next: -1n, on: 0n});
    o["part.last"] = place;
    o.count = o["part.count"];
  },
  inner_place([g], i, to) { Object.assign(at(g["links.edges"], i), {from: to, to}); },
  inner_mark([g], i, to) {
    if (to > 3n) Object.assign(at(g["links.edges"], i), {from: to, to: 0n});
    g.total = 1n;
  },
  check_names_storage([p], pool, node) {
    if (pool < 0n || node < 0n) return 0;
    if (at(p.symbols, pool).component_owner < 0n) return Number(pool === placeRoot(p, node));
    if (!resolveComponent(p, pool)) return 0;
    const {kind, symbol, left} = at(p.nodes, node), {component, component_owner: owner} = p.symbols[Number(pool)];
    if (kind !== N_MEMBER || symbol !== component) return 0;
    const base = at(p.nodes, left);
    return Number(base.kind === N_NAME && base.symbol === owner);
  },
  wchk_commit_guses([v], base) {
    for (const name of ["vi", "lit", "nn", "wr"]) {
      const rows = v[`watch_chk_guse_undo_${name}`];
      // Without a fill value an array only gets shorter.
      if (base < 0n || base > BigInt(rows.length)) throw new Fault();
      rows.length = Number(base);
    }
  },
  check_nonnegative_set([{node_nonnegative: values}], node, proof) {
    if (node >= BigInt(values.length)) {
      if (proof === -2n) return;
      resize(values, next(node), -2n);
    }
    at(values, node);
    values[Number(node)] = proof;
  },
  wchk_set_replay_key([{watch_fn_replay_key: keys}], node, key) {
    if (node < 0n) return;
    if (BigInt(keys.length) <= node) resize(keys, next(node), -1n);
    keys[Number(node)] = key;
  },
  wchk_set_fn_syms([{watch_fn_sym_base: bases, watch_fn_sym_count: counts}], node, base, count) {
    if (node < 0n) return;
    if (BigInt(bases.length) <= node) resize(bases, next(node), -1n);
    if (BigInt(counts.length) <= node) resize(counts, next(node), 0n);
    bases[Number(node)] = base;
    counts[Number(node)] = count;
  },
  cg_owner_read_capacity([, m, f, {cg_wide: wide}], header) {
    const load = index => {
      get(f, header);
      f.code.push(wide ? 0x29n : 0x28n, wide ? 3n : 2n, index * (wide ? 8n : 4n));
    };
    if (m.ordinary_owners) {
      load(3n);
      return;
    }
    const control = opcode => { note(f, opcode, 0n); f.code.push(opcode); };
    load(5n);
    constant(f, 5n, wide);
    f.code.push(wide ? 0x51n : 0x46n);
    control(4n);
    f.code.push(ADDRESS(wide));
    f.serial = word64(f.serial + 1n);
    f.labels.push(f.serial);
    load(4n);
    f.code.push(wide ? 0x29n : 0x28n, 0n, 0n);
    control(5n);
    load(3n);
    control(0x0bn);
    f.labels.popped = [f.labels.pop()];
  },
  cg_region_cursor_slot([f, {cg_wide: wide, cg_dynamic_heap: dynamic}], header) {
    get(f, header);
    f.code.push(wide ? 0x29n : 0x28n, wide ? 3n : 2n, wide ? 16n : 8n);
    const word = save(f, ADDRESS(wide));
    if (!dynamic) return word;
    get(f, header);
    constant(f, wide ? 24n : 12n, wide);
    f.code.push(wide ? 0x7cn : 0x6an);
    get(f, word);
    get(f, word);
    constant(f, 1n, wide);
    f.code.push(wide ? 0x83n : 0x71n);
    if (wide) f.code.push(0x50n, 0x45n);
    f.code.push(0x1bn);
    return save(f, ADDRESS(wide));
  },
  cg_region_publish_at([f, {cg_wide: wide, cg_dynamic_heap: dynamic, cg_region_stats: stats}], slot, top) {
    const control = opcode => { note(f, opcode, 0n); f.code.push(opcode); };
    const begin = () => {
      control(4n);
      f.code.push(0x40n);
      f.serial = word64(f.serial + 1n);
      f.labels.push(f.serial);
    };
    // Popping a label shortens the live array. Its bytes remain in spare capacity.
    f.labels.popped = [];
    const end = () => { control(0x0bn); f.labels.popped.unshift(f.labels.pop()); };
    const write = offset => {
      get(f, slot);
      get(f, top);
      f.code.push(wide ? 0x37n : 0x36n, wide ? 3n : 2n, offset);
    };
    write(0n);
    if (!stats) return;
    if (dynamic) {
      get(f, slot);
      f.code.push(0x23n, 10n, wide ? 0x5an : 0x4fn);
      begin();
    }
    get(f, top);
    get(f, slot);
    const offset = wide ? 24n : 12n;
    f.code.push(wide ? 0x29n : 0x28n, wide ? 3n : 2n, offset, wide ? 0x56n : 0x4bn);
    begin();
    write(offset);
    end();
    if (dynamic) end();
  },
  cg_set_array_anchor([p, f, {cg_wide: wide}], header, anchor, id) {
    const {array_kind: kind, length_storage: length} = at(p.types, id);
    const bytes = wide ? 8n : 4n;
    const variable = kind === A_VAR && length === 0n;
    const width = variable ? 1n : kind === A_LIMITED ? 2n * bytes : length;
    const mode = variable ? 6n : kind === A_LIMITED ? 5n :
      width === 1n ? 1n : width === 2n ? 2n : width === 4n ? 3n : 4n;
    const store = offset => f.code.push(wide ? 0x37n : 0x36n, wide ? 3n : 2n, bytes * offset);
    get(f, header);
    get(f, anchor);
    store(4n);
    get(f, header);
    constant(f, mode, wide);
    store(5n);
    get(f, header);
    get(f, anchor);
    constant(f, width, wide);
    f.code.push(wide ? 0x7cn : 0x6an);
    store(0n);
    for (const [offset, value] of [[1n, 0n], [3n, variable ? 1n : 0n]]) {
      get(f, header);
      constant(f, value, wide);
      store(offset);
    }
  },
  cg_message_bytes([f, text, {cg_wide: wide}], cursor) {
    get(f, cursor);
    get(f, text.data);
    get(f, text.length);
    f.code.push(0xfcn, 10n, 0n, 0n);
    get(f, cursor);
    get(f, text.length);
    f.code.push(wide ? 0x7cn : 0x6an);
    set(f, cursor);
  },
  cg_index_add_scaled([f, {cg_wide: wide}], index, size) {
    get(f, index);
    if (!wide) f.code.push(0xa7n);
    // A power of two up to 256 becomes a shift.
    const bits = [2n, 4n, 8n, 16n, 32n, 64n, 128n, 256n].indexOf(size) + 1;
    if (bits) { constant(f, BigInt(bits), wide); f.code.push(wide ? 0x86n : 0x74n); }
    else if (size !== 1n) { constant(f, size, wide); f.code.push(wide ? 0x7en : 0x6cn); }
    f.code.push(wide ? 0x7cn : 0x6an);
  },
  cg_publish_header([m, f, {cg_wide: wide}], header, word) {
    if (m.header_helper < 0n || m.omit_publications) return;
    get(f, header);
    constant(f, wide && word === 4n ? 8n : word, wide);
    op(f, 0x10n, m.header_helper);
  },
  wB_slice_repoint([f, {cg_wide: wide}], pointer) {
    if (wide) { get(f, pointer); f.code.push(0xfdn, 0x1en, 0n); return; }
    f.code.push(0x42n, ...signed(-(1n << 32n)), 0x83n);
    get(f, pointer);
    f.code.push(0xadn, 0x84n);
  },
  cc_tuple_channels([p], id) { return Number(channels(p, id)); },
  cc_indirect([p], id) { return Number(indirect(p, id)); },
  cc_helper_indirect([p], id) {
    if (imageType(p, id) || selfRun(p, id) || tailStruct(p, id)) return 0;
    const aggregate = composite(p, id);
    return Number(indirect(p, id) || aggregate && relative(p, id, true));
  },
  // The place where a library node was inlined, found by a binary search.
  location_token([p], node) {
    if (node < 0n || node >= BigInt(p.nodes.length)) return -1n;
    const token = p.nodes[Number(node)].token, sites = p.inline_sites;
    if (!sites.length || node < sites[0].first) return token;
    if (token < 0n || token >= BigInt(p.tokens.length) || !at(p.sources, p.tokens[Number(token)].source).library) return token;
    let low = 0, high = sites.length;
    while (low < high) {
      const middle = low + high >> 1;
      if (sites[middle].first <= node) low = middle + 1; else high = middle;
    }
    return low > 0 && node < sites[low - 1].end ? sites[low - 1].site : token;
  },
  parse_refresh([c]) { refresh(c); },
  parse_next([c]) { return advance(c); },
  parse_defer_body([p, c], paths) {
    const open = c.at;
    let depth = 0, pos = open;
    for (; pos < c.end; pos++) {
      const kind = at(p.tokens, pos).kind;
      if (kind === 9n || kind === 101n) {
        if (kind === 101n) paths.add("lazy");
        if (++depth === 2) paths.add("nested");
      } else if (kind === 10n) {
        if (--depth === 0) break;
      } else if (kind === T_EOF) {
        paths.add("eof");
        return -1n;
      }
    }
    if (pos === c.end) {
      paths.add("end");
      return -1n;
    }
    const body = BigInt(p.nodes.length);
    p.nodes.push({integer: open + 1n, flags: 1n << 42n, kind: N_BLOCK, token: open,
                  first: -1n, last: -1n, next: -1n, left: c.namespace_token, right: -1n, third: -1n,
                  type_id: -1n, symbol: -1n, scope: -1n, aux: -1n});
    c.at = pos;
    advance(c);
    paths.add(pos === c.at ? "last" : c.at === pos + 1n ? "next" : "skipped");
    return body;
  },
  parse_rewind([p], count) {
    for (let i = count; i < BigInt(p.nodes.length); i++) {
      Object.assign(at(p.nodes, i), {
        integer: 0n, flags: 0n, kind: 47n, token: -1n, first: -1n, last: -1n, next: -1n,
        left: -1n, right: -1n, third: -1n, type_id: -1n, symbol: -1n, scope: -1n, aux: -1n,
      });
    }
  },
  parse_accept([c], kind) {
    if ((c.half_angle ? T_GT : c.kind) !== kind) return 0;
    advance(c);
    return 1;
  },
  parse_error([p, c]) { parseError(c); },
  parse_angle_end([p, c]) {
    if (UPDATES.parse_accept([c], T_GT)) return;
    if (c.kind !== T_SHR) return parseError(c);
    c.half_angle = true;
  },
  parse_expect([p, c], kind) {
    const token = c.at;
    if (!UPDATES.parse_accept([c], kind)) parseError(c);
    return token;
  },
  operation_return([p], body, value, token) {
    const id = node(p, N_RETURN, word(token));
    append(p, id, value);
    append(p, body, id);
  },
  operation_reject_if([p], body, condition, token) {
    const branch = node(p, N_IF, word(token));
    at(p.nodes, branch).left = word(condition);
    const rejected = node(p, N_BLOCK, word(token));
    at(p.nodes, branch).right = word(rejected);
    UPDATES.operation_return([p], rejected, node(p, N_BOOL, word(token)), token);
    append(p, body, branch);
  },
  operation_variant_arm([p], token, name, shared, right) {
    const arm = node(p, N_ARM, word(token)), pattern = node(p, N_PATTERN, word(token));
    at(p.nodes, arm).left = word(pattern);
    append(p, pattern, node(p, N_NAME, word(token)));
    if (name >= 0n) {
      const binding = node(p, N_BINDING, word(name));
      if (shared) at(p.nodes, binding).flags |= F_REFERENCE;
      at(p.nodes, pattern).left = word(binding);
    }
    at(p.nodes, arm).right = word(right);
    return arm;
  },
  cg_literal_saved([, f], captured, node) {
    // An entry holds a node, the local with its value and one more number.
    for (let i = captured; i < BigInt(f.work.length); i += 3n) {
      if (at(f.work, i) === node) return at(f.work, i + 1n);
    }
    if (!f.parallel) report();
    f.failed = 1n;
    constant(f, 0n);
    return save(f, 0x7fn);
  },
  region_sum(records, node, left, right) {
    if (left < 0n || right < 0n || word64(left + right) !== left + right) report();
    return left + right;
  },
  validation_thread_call_target([p], call, symbol) {
    if (symbol < 0n || !(at(p.symbols, symbol).flags & S_FUNCTION)) return;
    const {node: target} = at(p.symbols, symbol);
    if (target >= 0n && at(p.nodes, target).flags & F_THREAD) report(at(p.nodes, call));
  },
  validation_value_type([p], id) {
    if (id < 0n) return;
    const {kind, storage} = at(p.types, id);
    if (kind === TY_INT && storage === 1n) report();
  },
  cc_transfer_width([p], id) { return width(p, id) + 1n; },
  check_binding_push([c, list, value]) { link(c.binding_work, list, value); },
  check_interval_push([c, list, value]) { link(c.interval_work, list, value); },
  check_flow_set([c], id, assigned, maybe, narrowed) { flow(c, id, assigned, maybe, narrowed); },
  check_flow_set_full([c], id, assigned, maybe, narrowed, lin_state, lin_empty, lin_claim, lin_at) {
    flow(c, id, assigned, maybe, narrowed, {lin_state, lin_empty, lin_claim, lin_at});
  },
  lin_set([c], id, lin_state, lin_empty, lin_claim, lin_at) {
    const {assigned, maybeassigned, narrowed} = at(c.variables, id);
    flow(c, id, assigned, maybeassigned, narrowed, {lin_state, lin_empty, lin_claim, lin_at});
  },
  lin_release_scope_claims([c], serial) {
    c.variables.forEach((row, i) => {
      const {assigned, maybeassigned, narrowed, lin_state, lin_claim, lin_at} = row;
      if (!row.linear || lin_state !== 1n || lin_claim !== serial) return;
      flow(c, BigInt(i), assigned, maybeassigned, narrowed, {lin_state: 2n, lin_empty: 0n, lin_claim: 0n, lin_at});
    });
  },
  check_logical_capture([c, list], outcomes) {
    c.flow_clock = next(c.flow_clock);
    let used = 0n;
    for (let i = 0n; i < c.narrowed_count; i++) {
      const id = at(c.narrowed_variables, i), row = at(c.variables, id);
      if (row.narrowed < 0n || row.seen === c.flow_clock) {
        outcomes.add(row.narrowed < 0n ? "inactive" : "already seen");
        continue;
      }
      row.seen = c.flow_clock;
      outcomes.add(used === i ? "retain" : "compact");
      c.narrowed_variables[Number(used++)] = id;
      outcomes.add(list.last < 0n ? "first" : "link");
      link(c.integer_work, list, {value: row.symbol});
    }
    outcomes.add(used === 0n ? "empty" : used === 1n ? "one" : "several");
    c.narrowed_count = used;
  },
  check_logical_apply([c], node) {
    for (const kill of c.logical_kills) {
      if (kill.node !== node || kill.symbol < 0n || kill.symbol >= BigInt(c.variable_lookup.length)) continue;
      const id = at(c.variable_lookup, kill.symbol);
      if (id < 0n) continue;
      const {assigned, maybeassigned} = at(c.variables, id);
      flow(c, id, assigned, maybeassigned, -1n);
    }
  },
  lin_clear_empties([c]) {
    if (!c.linear_used) return;
    c.variables.forEach((row, i) => {
      if (!(row.linear || row.linear_borrow) || row.lin_empty === 0n) return;
      const {assigned, maybeassigned, narrowed, lin_state, lin_claim, lin_at} = row;
      flow(c, BigInt(i), assigned, maybeassigned, narrowed, {lin_state, lin_empty: 0n, lin_claim, lin_at});
    });
  },
  check_set_assigned([c], id, assigned, maybe) { flow(c, id, assigned, maybe, at(c.variables, id).narrowed); },
  check_set_narrowed([c], id, narrowed) {
    const {assigned, maybeassigned} = at(c.variables, id);
    flow(c, id, assigned, maybeassigned, narrowed);
  },
  cg_length_store([p, f, {cg_wide: wide}], id) {
    const bytes = prefix(p, id);
    if (wide) { access(f, {1: 0x3cn, 2: 0x3dn, 4: 0x3en}[bytes] ?? 0x37n, 0n); return; }
    // A count of 32 bits becomes one of 64 bits.
    if (![1, 2, 4].includes(bytes)) f.code.push(0xadn);
    access(f, {1: 0x3an, 2: 0x3bn, 4: 0x36n}[bytes] ?? 0x37n, 0n);
  },
  cg_length_load([p, f, {cg_wide: wide}], id) {
    const bytes = prefix(p, id);
    if (wide) { access(f, {1: 0x31n, 2: 0x33n, 4: 0x35n}[bytes] ?? 0x29n, 0n); return; }
    access(f, {1: 0x2dn, 2: 0x2fn, 4: 0x28n}[bytes] ?? 0x29n, 0n);
    if (![1, 2, 4].includes(bytes)) f.code.push(0xa7n);
  },
  cg_sp_slot_addr([f, {cg_wide: wide}], address, index, offset) {
    slotAddress(f, wide, address, index, offset);
  },
  cg_sp_load64([f, {cg_wide: wide}], address, index, offset) {
    slotAddress(f, wide, address, index, offset);
    access(f, 0x29n, 3n);
  },
  cg_copy_frame_prefix([p, m, f, flags], id, destination, source) {
    // Follow every tail before touching the destination or recording a local.
    const seen = new Set();
    let bytes = 0n;
    while (kind(p, id) === TY_STRUCT && at(p.types, id).tail >= 0n) {
      if (seen.has(id)) throw new FrameLimit();
      seen.add(id);
      const field = at(p.nodes, at(p.types, id).tail);
      bytes = word64(bytes + field.integer);
      id = field.type_id;
    }
    if (!bytes) return;
    for (const slot of [destination, source]) {
      get(f, slot);
      UPDATES.cg_canonical_address([m, f, flags], bytes);
    }
    constant(f, bytes, flags.cg_wide);
    f.code.push(0xfcn, 10n, 0n, 0n);
  },
  cg_canonical_address([m, f, {cg_wide: wide}], bytes) {
    if (m.prefix_helper < 0n || m.omit_publications || bytes <= 0n) return;
    constant(f, bytes, wide);
    op(f, 0x10n, m.prefix_helper);
  },
  cg_wire_add_i64([f], total, amount) {
    get(f, total);
    constant(f, amount, true);
    f.code.push(0x7cn);
    set(f, total);
  },
  cg_emit_in_span([f], low, high) {
    get(f, f.coro_state);
    constant(f, low, false);
    if (low === high) { f.code.push(0x46n); return; }
    f.code.push(0x6bn);
    constant(f, word64(high - low), false);
    f.code.push(0x4dn);
  },
  cg_sp_call_fix([m, f], path, head, length, before, now, guarded, at) {
    for (const slot of [0n, path, head, length]) get(f, slot);
    if (before >= 0n) get(f, before); else constant(f, before === -1n ? 0n : (1n << 63n) - 1n, true);
    if (now >= 0n) get(f, now); else constant(f, 0n, true);
    if (guarded) get(f, at);
    op(f, 0x10n, guarded ? m.spc_fix : m.spans_fix);
  },
  cg_resolve_pointer([m, f]) { if (m.resolver >= 0n) op(f, 0x10n, m.resolver); },
  cg_vector_memory([f], opcode, offset) {
    f.code.push(0xfdn, ...unsigned(opcode), 0n, ...unsigned(offset));
  },
  cg_sp_resolve_params([m, f], checked) {
    if (!checked || m.resolver < 0n) return;
    for (const slot of [0n, 1n]) { get(f, slot); op(f, 0x10n, m.resolver); set(f, slot); }
  },
  cg_temporary([p, f, {cg_wide: wide}], id) {
    const bytes = slotSize(p, id, wide), {align} = at(p.types, id);
    f.frame_used = 1n;
    const offset = align <= 1n ? f.frame_bytes : word64(f.frame_bytes + align - 1n & -align);
    f.frame_bytes = word64(offset + (bytes < 1n ? 1n : bytes));
    get(f, f.frame);
    if (offset) {
      constant(f, offset, wide);
      f.code.push(wide ? 0x7cn : 0x6an);
    }
    return save(f, ADDRESS(wide));
  },
  cg_resolve_location([m, f, {cg_wide: wide}], location) {
    if (m.resolver < 0n) return location;
    get(f, location);
    op(f, 0x10n, m.resolver);
    return save(f, ADDRESS(wide));
  },
  cg_forward_span([, m, f], original, bytes, replacement) {
    if (m.forward_helper < 0n) return;
    for (const slot of [original, bytes, replacement]) get(f, slot);
    op(f, 0x10n, m.forward_helper);
  },
  ws_pack([f, {cg_wide: wide}]) {
    if (!wide) { f.code.push(0x42n, 32n, 0x86n, 0x84n); return; }
    const count = save(f, 0x7en);
    f.code.push(0xfdn, 0x12n);
    get(f, count);
    f.code.push(0xfdn, 0x1en, 1n);
  },
  cg_mark_regions([f, {cg_wide: wide, cg_dynamic_heap: dynamic}]) {
    note(f, 0x23n, 3n);
    op(f, 0x23n, 3n);
    const mark = save(f, 0x7fn);
    if (dynamic) {
      note(f, 0x23n, 13n);
      op(f, 0x23n, 13n);
      save(f, ADDRESS(wide));
    }
    return mark;
  },
  cg_value_array_adaptation([p, destination, {cg_dynamic_heap: dynamic}], natural) {
    if (!owner(p, natural) || !owner(p, destination.type_id) || at(p.types, natural).array_kind !== A_VAR) return 0;
    const {array_kind, length_storage} = at(p.types, destination.type_id), grows = array_kind === A_GROW || array_kind === A_GROWSHRINK;
    if (dynamic && grows) return 0;
    return +(!!destination.elements || grows || array_kind === A_VAR && length_storage !== at(p.types, natural).length_storage);
  },
  opt_watch_dependency([cache], node, summary) {
    const next = at(cache.watch_heads, node);
    if (next >= 0n && at(cache.watches, next).summary === summary) return;
    cache.watch_heads[Number(node)] = BigInt(cache.watches.length);
    cache.watches.push({summary, next});
  },
  cg_abort_helper([m], address, length) {
    let i = m.abort_helpers.findIndex(x => x.address === address && x.length === length);
    if (i < 0) i = m.abort_helpers.push({address, length}) - 1;
    return word64(m.abort_base + BigInt(i));
  },
  coro_path_pop([c], saved) {
    if (saved >= 0n && saved < BigInt(c.coro_path.length)) c.coro_path.length = Number(saved);
  },
  life_bump_gval_cell([l], cell) {
    if (l.discovery || cell < 0n) return;
    l.gcell_any_val_epoch = next(l.gcell_any_val_epoch);
    if (BigInt(l.gcell_val_epoch.length) <= cell) resize(l.gcell_val_epoch, next(cell), 0n);
    l.gcell_val_epoch[Number(cell)] = l.gcell_any_val_epoch;
  },
  life_mark_cell_read([l], cell) {
    if (l.cls_act <= 0n || l.cls_self_dirty || cell < 0n || at(l.cells, cell).frame !== l.island) return;
    if (BigInt(l.cell_read_act.length) <= cell) resize(l.cell_read_act, BigInt(l.cells.length), 0n);
    l.cell_read_act[Number(cell)] = l.cls_act;
  },
  life_mark_root_read([l], root) {
    if (l.cls_act <= 0n || l.cls_self_dirty || root <= 0n) return;
    const row = at(l.roots, root);
    if (row.frame !== l.island && row.class_frame !== l.island) return;
    if (BigInt(l.root_read_act.length) <= root) resize(l.root_read_act, BigInt(l.roots.length), 0n);
    l.root_read_act[Number(root)] = l.cls_act;
  },
  life_set_contents([l], root, contents) {
    const row = at(l.roots, root);
    if (row.contents !== contents) {
      l.held_epoch = next(l.held_epoch);
      if (l.discovery && l.cls_act > 0n && root < BigInt(l.root_read_act.length) && at(l.root_read_act, root) === l.cls_act)
        l.cls_self_dirty = true;
    }
    row.contents = word(contents);
    if (!l.discovery && row.frame === 0n && row.class_frame < 0n && !(row.flags & 2n) && row.live_contents !== row.contents) {
      row.flags |= 2n;
      l.dirty_groots.push(word(root));
    }
    if (BigInt(l.root_stamps.length) <= root) resize(l.root_stamps, root + 1n, 0n);
    l.contents_stamp = next(l.contents_stamp);
    l.root_stamps[Number(root)] = l.contents_stamp;
  },
  // The marks lie in blocks of 1024, which are added when they are needed.
  life_par_vis_mark([st], node) {
    const chunk = node >> 10n;
    if (chunk >= BigInt(st.vis_keys.length)) resize(st.vis_keys, chunk + 64n, -1n);
    let base = at(st.vis_keys, chunk);
    if (base < 0n) {
      base = BigInt(st.vis_gen.length);
      resize(st.vis_gen, base + 1024n, 0n);
      st.vis_keys[Number(chunk)] = word(base);
    }
    const place = base + (node & 1023n);
    if (at(st.vis_gen, place) === st.vis_cur) return 0;
    st.vis_gen[Number(place)] = st.vis_cur;
    return 1;
  },
  // The functions of examples/step_rows.
  // The functions of examples/loop_writers/turns.goose. A chain that never ends gives no answer.
  find([b], key) {
    for (let i = BigInt(b.rows.length) - 1n; i >= 0n; i--) {
      if (at(b.rows, i).key !== key) continue;
      noteRow(b, i, key);
      at(b.rows, i).next = b.count;
      return 1;
    }
    b.open = 0n;
    return 0;
  },
  chase([b], first, key) {
    let i = first;
    for (let round = 0; i >= 0n; round++) {
      if (round > b.rows.length) throw new Fault();
      b.count = i;
      if (at(b.rows, i).key < 0n) { b.open = 1n; noteRow(b, i, key); return; }
      i = at(b.rows, i).next;
    }
  },
  renew([b], v, w) {
    for (const row of b.rows) {
      row.next = v;
      if (row.key === v) { b.count = word64(b.count + 1n); b.open = 1n; }
    }
    noteRow(b, v, w);
  },
  paces([b], first, key) {
    let i = first, taken = 0n;
    for (; i >= 0n; i = at(b.rows, i).next) {
      if (++taken > BigInt(b.rows.length)) throw new Fault();
      if (at(b.rows, i).key < 0n) { noteRow(b, i, key); break; }
    }
    b.last = taken;
  },
  either([b], on) {
    if (on) noteRow(b, 1n, 2n);
    b.last = on ? word64(b.old.reduce((sum, x) => sum + x, 0n)) : 0n;
  },
  stamp([b], i, key) { stampRow(b, i, key); },
  stamp_both([b], i, first, second) { stampBoth(b, i, first, second); },
  stamp_four([b], i, first, second) {
    stampBoth(b, i, first, second);
    at(b.rows, i).on = b.count > b.last ? 1n : 0n;
    stampBoth(b, exact(i + 1n), second, first);
  },
  claim([b], i, key) { return claimRow(b, i, key); },
  claim_both([b], i, first, second) {
    b.spare = claimRow(b, i, first);
    return claimRow(b, exact(i + 1n), second);
  },
  cg_branch([, f], label, conditional) {
    const place = f.labels.lastIndexOf(label);
    if (place < 0) {
      if (!f.parallel) report();
      f.failed = 1n;
      return;
    }
    const depth = BigInt(f.labels.length - place - 1), opcode = conditional ? 0x0dn : 0x0cn;
    if (f.record_events) f.events.push({start: BigInt(f.code.length), operand: depth, opcode});
    f.code.push(opcode, depth);
  },
  cg_symbol_address([p, m, f, v], symbol) {
    if (symbol < 0n || symbol >= BigInt(p.symbols.length)) report();
    if (at(p.symbols, symbol).flags & S_GLOBAL) {
      if (symbol >= BigInt(m.globals.length) || at(m.globals, symbol) < 0n) report();
      constant(f, at(m.globals, symbol), v.cg_wide);
      return;
    }
    const slot = at(f.slots, slotOf(f, symbol));
    if (slot.local < 0n || slot.value || slot.sroa_count > 0n) report();
    slot.address_used = 1n;
    get(f, slot.local);
  },
  cg_emit_coro_frame_ptr([p, m, f, v], from) {
    const symbol = at(p.nodes, at(p.nodes, f.function).first).symbol, slot = at(f.slots, slotOf(f, symbol));
    if (slot.value) {
      get(f, slot.local);
    } else {
      UPDATES.cg_symbol_address([p, m, f, v], symbol);
      access(f, v.cg_wide ? 0x29n : 0x28n, v.cg_wide ? 3n : 2n);
    }
    if (m.resolver >= 0n) op(f, 0x10n, m.resolver);
  },
  cg_capture_arguments([p, m, f, v], node) {
    for (const capture of captures(m, node)) UPDATES.cg_symbol_address([p, m, f, v], capture.symbol);
  },
  cg_closure([p, m, f, v], symbol) {
    const index = symbol >= 0n && symbol < BigInt(m.functions_by_symbol.length) ? at(m.functions_by_symbol, symbol).first : -1n;
    if (index < 0n) {
      if (!f.parallel) report();
      f.failed = 1n;
      return;
    }
    const {capture_count: count, node, table_index: place} = at(m.functions, index), wide = v.cg_wide, size = wide ? 8n : 4n;
    const offset = exact(f.frame_bytes + size - 1n) & -size;
    f.frame_used = 1n;
    f.frame_bytes = exact(offset + exact(count * size));
    get(f, f.frame);
    if (offset !== 0n) {
      constant(f, offset, wide);
      f.code.push(wide ? 0x7cn : 0x6an);
    }
    const environment = save(f, ADDRESS(wide));
    let ordinal = 0n;
    for (const capture of captures(m, node)) {
      get(f, environment);
      UPDATES.cg_symbol_address([p, m, f, v], capture.symbol);
      f.code.push(wide ? 0x37n : 0x36n, wide ? 3n : 2n, ...unsigned(ordinal++ * size));
    }
    constant(f, place, true);
    get(f, environment);
    if (!wide) f.code.push(0xadn);
    f.code.push(0x42n, 0x20n, 0x86n, 0x84n);
  },
  // The functions of examples/live_rows. A name leads to the row as it is now.
  follow([b], i, key) {
    const row = at(b.rows, i);
    b.last = row.key;
    at(b.rows, row.next).key = key;
    b.notes.push(key);
    b.count = word64(row.key + key);
    return row.next;
  },
  record([b], i) {
    const fact = at(b.facts, i), {key, tag, on} = fact;
    if (BigInt.asIntN(64, key) > BigInt.asIntN(64, b.last)) b.log.push({key, tag, on});
    fact.key = 0n;
    return BigInt(b.log.length);
  },
  retag([b], i, tag, on) { retag(b, i, tag, on); },
  retag_both([b], i, j, tag) {
    retag(b, i, tag, true);
    retag(b, j, tag, false);
    b.last = j;
  },
  share([b], i, j, n) {
    const row = at(b.rows, i), other = at(b.rows, j);
    if (row.on) { other.key = n; b.notes.push(n); }
    other.on = row.key === n ? 1n : 0n;
    b.last = other.next;
    return row.key;
  },
  // The functions of examples/two_writers.
  link([b, e, v]) {
    const id = BigInt(b.rows.length);
    b.rows.push({...v, next: -1n});
    if (e.last < 0n) e.first = id; else at(b.rows, e.last).next = id;
    e.last = id;
  },
  enter([e, b, v]) {
    const id = BigInt(b.rows.length);
    b.rows.push({...v});
    if (e.count === id) b.open = 1n; else e.last = b.count;
    e.count = id;
    return id;
  },
  trade([b, m, e, g], i) {
    const row = at(b.rows, i), mark = at(g.marks, i), old = row.next;
    row.next = mark.next;
    mark.next = old;
    if (m.on) { at(b.rows, e.first).next = b.count; g.last = m.base; }
    e.count = e.last;
    e.last = i;
  },
  // Calls of functions that write some of these records.
  add_line([b, t], k) {
    const line = t.lines;
    t.lines = word64(line + 1n);
    print(t.text, k < 0n ? "row -" : "row  no ");
    if (k === b.count) { b.open = 1n; print(t.text, " last"); }
    b.count = line;
    print(t.text, ";");
  },
  add_first([s, t], k) {
    const seen = k >= 0n && k < t.text.length ? at(t.text, k) : 0n;
    s.width = k;
    print(s.text, k < 0n ? "-" : " no ");
    t.lines = seen;
  },
  add_second([s, t], k) {
    const seen = k >= 0n && k < s.text.length ? at(s.text, k) : 0n;
    s.width = k;
    print(t.text, k < 0n ? "-" : " no ");
    t.lines = seen;
  },
  called([b, e], i) {
    at(b.rows, i).next = e.last;
    if (b.open) {
      if (i > e.last) e.last = i;
      e.count = i;
    }
    const old = b.count, answer = e.count;
    if (old > e.last) e.last = old;
    e.count = old;
    b.count = e.last;
    return answer;
  },
  append_first([b, e], key) { e.first = addRow(b, key); e.last = e.first; },
  attach([b, e], key) {
    const id = addRow(b, key);
    at(b.rows, id).key = b.count;
    e.first = id;
    if (e.last < id) { e.last = id; e.count = word64(e.count + 1n); }
    return id;
  },
  pass_on([e, g, b], key) {
    g.last = e.first;
    UPDATES.append_first([b, e], key);
    g.last = word64(g.last + e.last);
  },
  seek([b, e], key) {
    let id = BigInt(b.rows.findIndex(row => row.key === key));
    if (id < 0n) id = addRow(b, key);
    e.last = id;
    return id;
  },
  count_in([b], k) {
    if (k > b.count) { b.count = k; b.open = true; }
    if (k === BigInt(b.rows.length)) b.count = word64(b.count * 2n - 5n);
    b.count = word64(b.count + 1n);
    if (b.count > 30n) { b.count = 0n; b.open = !b.open; return; }
    b.count = word64(b.count * 2n + k);
  },
  tally([b, e], k) { e.last = k; UPDATES.count_in([b], k); e.first = b.count; },
  enlist([e, b], k) { UPDATES.tally([b, e], k); },
  exchange([b, v], i) { b.count = at(b.rows, i).key; b.rows[Number(i)] = {...v}; },
  restart([b], i, key) {
    if (at(b.flags, i)) return;
    at(b.rows, i);
    b.rows[Number(i)] = {key, small: 0n, on: 1n};
    b.flags[Number(i)] = 1n;
  },
  hand_over([b], i) {
    const old = {...at(b.rows, i)};
    Object.assign(b.rows[Number(i)], {key: b.last, on: 0n});
    b.count = old.key;
    if (old.on) b.last = old.key;
  },
  opt_snap_discard([bs], id) {
    if (id < 0n) return;
    const {sg0, sn0, sa0, sm0, se0} = at(bs.snaps, id);
    bs.snap_depth = word64(bs.snap_depth - 1n);
    Object.assign(bs, {sglen: sg0, snlen: sn0, salen: sa0, smlen: sm0, selen: se0});
    if (bs.snap_depth === 0n) Object.assign(bs, {mut_slen: 0n, mut_flen: 0n});
  },
  coro_reset([c]) { reset(c); },
  cc_scratch_reset([s]) { reset(s); },
  life_isl_clear_dec_tables([module]) { reset(module); },
  life_isl_watch_clear([module]) {
    reset(module, {watch_isl_dec_delta_count: 0n, watch_isl_dec_delta_bytes: 0n,
                   watch_lfp_gen: -1n, watch_lfp_env0: 0n, watch_lfp_env1: 0n,
                   watch_lisl_fp_gen: -1n, watch_lisl_fp_env0: 0n, watch_lisl_fp_env1: 0n});
  },
  cg_ws_clear_pending([module]) {
    reset(module, {cg_ws_pend_active: 0n, cg_ws_pend_is_aot: 0n, cg_ws_pend_same_layout: 0n, cg_ws_pend_sid: -1n, cg_ws_pend_payload_len: 0n});
  },
  watch_chk_clear_syn_cache([module]) { reset(module); },
  watch_chk_end_build([module]) {
    reset(module, {watch_chk_rec_active: 0n, watch_chk_replay_active: 0n, watch_chk_dmem_cnt: 0n,
                   watch_chk_dmem_built: 0n, watch_chk_op_ht_synced: 0n});
  },
  watch_chk_save_replay_marks([module]) {
    for (const kind of ["fn", "scc", "cg"]) module[`watch_chk_added_${kind}_slots`] = [];
    const source = {tuples: "tuple_elems", strs: "str_pool", mdeps: "mod_deps", scc_mems: "scc_members"};
    for (const mark of ["types", "tuples", "fns", "scopes", "syms", "nodes", "extras", "binds", "calls", "effs",
                        "rrs", "dtoks", "strs", "params", "specs", "mdeps", "guses", "sccs", "scc_mems", "cgs",
                        "cg_edges", "req_tys"]) {
      module[`watch_chk_mark_${mark}`] = BigInt(module[`watch_chk_${source[mark] ?? mark}`].length);
    }
  },
  ws_life_clear([module]) {
    reset(module, {ws_life_want_capture: 0n, ws_life_valid: 0n, ws_life_pend_valid: 0n, ws_life_pend_fn: -1n,
                   ws_life_last_fast_hit: 0n, ws_life_last_used_extra: 0n, ws_life_dirty_base_prov: 0n});
  },
  driver_stats_clear([module]) { reset(module, {ws_stats_valid: 0n, ws_stats_functions: 0n}); },
  cg_watch_wasm_clear([module]) {
    reset(module, {watch_wasm_valid: 0n, watch_wasm_mod_h0: 0n, watch_wasm_mod_h1: 0n, watch_wasm_live_bytes: 0n});
  },
  opt_ws_clear([module]) {
    reset(module, {opt_ws_recording: 0n, opt_ws_valid: 0n, opt_ws_can_flip: 0n, opt_ws_is_pre: 0n, opt_ws_decls: 0n});
  },
  life_watch_fp_clear([module]) {
    reset(module, {watch_lfp_gen: -1n, watch_lfp_env0: 0n, watch_lfp_env1: 0n,
                   watch_lisl_fp_gen: -1n, watch_lisl_fp_env0: 0n, watch_lisl_fp_env1: 0n});
  },
  wchk_note_op_fn([module], sym, op, lf, rf, rt) {
    if (!module.watch_chk_rec_active || sym < 0n) return;
    const ids = module.watch_chk_op_by_sym, ops = module.watch_chk_op_recs;
    if (sym >= BigInt(ids.length)) resize(ids, next(sym), -1n);
    if (at(ids, sym) >= 0n) return;
    ids[Number(sym)] = BigInt(ops.length);
    ops.push({op: word(op), left_tid: word(lf), right_tid: word(rf), res_tid: word(rt)});
  },
  watch_chk_note_call([module], sym, tok) {
    if (!module.watch_chk_rec_active || !module.watch_chk_rec_frames.length || sym < 0n) return;
    module.watch_chk_rec_calls.push({sym: word(sym), tok: word(tok)});
  },
  check_defer_pointee([p, c], type_id, token) {
    if (type_id < 0n || c.type_build_depth === 0n) return;
    const {kind} = at(p.types, type_id);
    if ([TY_STRUCT, TY_ENUM, TY_ARRAY].includes(kind)) c.pointees.push({type_id, token, chain: c.type_chain});
  },
  check_push_function([c, mark], value) {
    const row = {function_node: value, "mark.trail": mark.trail, "mark.stamp": mark.stamp, "mark.outer": mark.outer,
                 "mark.work": mark.work, "mark.exits": mark.exits, "mark.narrowed": mark.narrowed};
    const i = c.checking_count;
    if (i === BigInt(c.checking.length)) c.checking.push(row);
    else {
      at(c.checking, i);
      c.checking[Number(i)] = row;
    }
    c.checking_count = exact(i + 1n);
  },
  check_push_type_chain([c], declaration) {
    c.integer_work.push({value: declaration, next: c.type_chain});
    c.type_chain = BigInt(c.integer_work.length) - 1n;
  },
  check_note_literal_use([c], symbol, type_id) {
    if (!c.literal_uses.some(x => x.symbol === symbol && x.type_id === type_id)) c.literal_uses.push({symbol, type_id});
  },
  cg_ws_push_ext_line([module], tok, orig_line, sid) {
    const table = module.cg_ws_ext_lines;
    if (!table.some(row => row.tok === tok)) table.push({tok, orig_line, sid});
  },
  watch_set_last_probe_sid([module], source_id) {
    if (module.watch_probes.length) module.watch_probes.at(-1).source_id = word(source_id);
  },
  wchk_mapped_type([module], store_tid) {
    return store_tid < 0n ? -1n : at(module.watch_chk_type_map, store_tid);
  },
  life_watch_can_decode_lsyms([{watch_fn_sym_base: bases, watch_fn_sym_count: counts}, p], fn, enc, first, count, expected) {
    if (fn < 0n || fn >= BigInt(bases.length)) return 0;
    const base = at(bases, fn), locals = at(counts, fn);
    if (base < 0n || locals !== expected) return 0;
    let formals = 0n, i = at(p.nodes, fn).first;
    while (i >= 0n) {
      i = at(p.nodes, i).next;
      if (++formals > BigInt(p.nodes.length)) throw new ProbeCycle();
    }
    for (let i = 0n; i < count; i++) {
      const code = at(enc, first + i);
      if (code >= 0n ? code >= BigInt(p.symbols.length) :
          code <= -1000000n ? -1000000n - code >= formals : -1n - code >= locals) return 0;
    }
    return 1;
  },
  watch_syntax_slot([module, p], id) {
    if (id < 0n) return -1n;
    const {token} = at(p.nodes, id);
    if (token < 0n) return -1n;
    const {source} = at(p.tokens, token), known = module.watch_source_modules;
    if (source >= BigInt(known.length)) return -1n;
    const index = at(known, source);
    if (index < 0n) return -1n;
    const {root, node_count, nodes} = at(module.watch_modules, index);
    const offset = word64(id - word64(at(p.sources, source).root - root));
    return offset < 0n || offset >= node_count ? -1n : word64(nodes + offset);
  },
  wchk_ty_rec_eq([{watch_chk_tuple_elems: elements}, a, b], extra) {
    if (["kind", "a", "b", "c", "d", "e"].some(x => a[x] !== b[x])) return 0;
    if (a.kind !== WCHK_TY_TUPLE && a.kind !== WCHK_TY_NOMINAL) return +(a.first === b.first && a.count === b.count);
    if (a.count !== b.count || BigInt(extra.length) !== a.count) return 0;
    return +extra.every((x, i) => at(elements, a.first + BigInt(i)) === x);
  },
  cc_split_mark_fn([st], nid) {
    if (!at(st.fn_seen, nid)) { st.fn_seen[Number(nid)] = 1n; st.fns.push(narrow(nid)); }
  },
  cc_split_mark_glob([p, st], sid) {
    const mark = id => { st.glob_seen[Number(id)] = 1n; st.globs.push(narrow(id)); };
    if (at(st.glob_seen, sid)) return;
    mark(sid);
    const owner = at(p.symbols, sid).component_owner;
    if (owner >= 0n && !at(st.glob_seen, owner)) mark(owner);
  },
  cc_split_intern_type([st], id) { return intern(st.type_map, st.types, id); },
  cc_split_intern_local([st], id) { return intern(st.loc_map, st.loc_syms, id); },
  cg_destination([f], type_id, header, lifetime, elements, normal, escape, entry, construction) {
    let state = construction;
    if (state < 0n) state = BigInt(f.constructions.push({open: 0n}) - 1);
    const open0 = at(f.constructions, state).open;
    return BigInt(f.construction_destinations.push(
      {type_id, header, lifetime, elements, normal, escape, construction: state, open0,
       publication: -1n, entry, start: -1n}) - 1);
  },
  cg_frame_tail_destination([p, f, {cg_wide: wide}], destination, field) {
    const {header, lifetime, entry, construction} = at(f.construction_destinations, destination), {integer, type_id} = at(p.nodes, field);
    get(f, header);
    constant(f, integer, wide);
    f.code.push(wide ? 0x7cn : 0x6an);
    return UPDATES.cg_destination([f], type_id, save(f, ADDRESS(wide)), lifetime, 0n, 0n, 0n, entry, construction);
  },
  cg_member_memory_offset([p, m, {cg_wide: wide, cg_type_memos_frozen: frozen}], node, id) {
    if (p.optimization < 2n || !m.safe_refs || m.resolver >= 0n || m.prefix_helper >= 0n || id < 0n) return -1n;
    if (id >= 13n && [TY_ARRAY, TY_STRUCT, TY_ENUM].includes(kind(p, id))) return -1n;
    if (kind(p, id) === TY_REF && at(p.types, id).length_storage >= 0n || at(p.types, id).storage !== 0n) return -1n;
    const {symbol, left} = at(p.nodes, node);
    if (symbol < 0n || symbol >= BigInt(p.nodes.length) || at(p.nodes, symbol).kind !== N_FIELD) return -1n;
    let object = at(p.nodes, left).type_id;
    if (kind(p, object) === TY_REF) object = at(p.types, object).element;
    if (byteRecord(p, frozen, object) || recordImage(p, frozen, object)) return -1n;
    const offset = at(p.nodes, symbol).integer;
    if (offset <= 0n) return -1n;
    return !wide && offset > exact(4294967295n - exact(p.maximum_pages * 65536n)) ? -1n : offset;
  },
  cc_empty_global_owner_init([p], symbol) {
    const {node, type_id} = at(p.symbols, symbol);
    if (node < 0n || type_id < 0n) return 0;
    const n = at(p.nodes, node);
    if (n.kind !== N_VARIABLE || n.first >= 0n || n.symbol !== symbol || n.right < 0n) return 0;
    const value = at(p.nodes, n.right);
    if (value.kind !== N_ARRAY || value.first >= 0n || value.right >= 0n || value.third >= 0n) return 0;
    const grows = kind(p, type_id) === TY_ARRAY && [A_GROW, A_GROWSHRINK].includes(at(p.types, type_id).array_kind);
    if (!grows || imageType(p, type_id) || selfRun(p, type_id)) return 0;
    return Number(sizeClass(p, at(p.types, type_id).element) !== 1n);
  },
  opt_collect_name([p, c], node, depsOnly, events) {
    const {symbol, flags} = at(c.nodes, node);
    const prior = c.last_dep;
    if (c.track_deps || depsOnly) UPDATES.opt_collect_name_owner([p, c], symbol);
    if (depsOnly || !(flags & (1n << 51n)) || symbol < 0n) {
      if (c.last_dep !== prior) events.add("dependency only");
      return;
    }
    const moved = 3n;
    if (!c.slots.length) {
      at(c.facts, symbol).flags |= moved;
      events.add("direct");
    } else {
      const mask = BigInt(c.slots.length) - 1n;
      let slot = (symbol ^ (symbol >> 11n)) & mask;
      let visits = 0;
      while (at(c.slots, slot).value >= 0n) {
        assert(++visits <= c.slots.length, "generated a probe that never stops");
        const entry = at(c.entries, c.slots[slot].value);
        if (entry.symbol === symbol) {
          entry.flags |= moved;
          events.add("match");
          if (c.last_dep !== prior) events.add("both");
          return;
        }
        events.add("collision");
        slot = (slot + 1n) & mask;
      }
      if (c.used === BigInt(c.entries.length)) {
        events.add("full");
        c.overflow = 1n;
        return;
      }
      at(c.entries, c.used);
      c.slots[slot].value = c.used;
      c.entries[c.used++] = {symbol, flags: moved, calls: 0n};
      events.add("insert");
    }
    if (c.last_dep !== prior) events.add("both");
  },
  opt_collect_name_owner([p, c], sym) {
    if (sym < 0n || sym >= BigInt(p.symbols.length)) return;
    const owner = at(p.symbols, sym).owner;
    if (owner < 0n || owner === c.cur_fn || owner >= BigInt(c.fn_to_idx.length)) return;
    const oi = at(c.fn_to_idx, owner).value;
    if (oi >= 0n) UPDATES.opt_collect_dep_val([c], -1n - oi);
  },
  opt_collect_dep_val([c], val) {
    if (val === c.last_dep) return;
    c.last_dep = val;
    if (!c.slots.length) {
      c.dep_edges_vec.push(val);
      c.dep_used = BigInt(c.dep_edges_vec.length);
    } else if (c.dep_used === BigInt(c.dep_edges.length)) {
      c.overflow = 1n;
    } else {
      at(c.dep_edges, c.dep_used).value = val;
      c.dep_used++;
    }
  },
  opt_push_map([o], from, to) { put(o.maps, o.maps_len, {from, to}); o.maps_len = next(o.maps_len); },
  opt_push_node_map([o], from, to) { put(o.node_maps, o.node_maps_len, {from, to}); o.node_maps_len = next(o.node_maps_len); },
  cg_bundled_host_param([p], id, form) {
    if (id < 0n) return 0;
    const type = at(p.types, id);
    if (form === 105n) return Number(id === 5n); // i64
    if (form === 115n) return Number(type.kind === 6n && type.element === TYPE_U8 && type.flags === 4n);
    if (type.kind !== TY_REF || type.length_storage >= 0n || type.element < 0n) return 0;
    const target = at(p.types, type.element);
    if (form === 111n) return Number(type.flags === 0n && target.kind === TY_ARRAY &&
      target.array_kind === A_GROW && target.element === TYPE_U8 && target.flags === 0n);
    if (type.flags !== 4n) return 0;
    if (form === 112n) return Number(type.element === TYPE_U8);
    if (form !== 98n || target.kind !== TY_STRUCT || target.declaration < 0n) return 0;
    const token = at(p.nodes, target.declaration).token;
    if (token < 0n || token >= BigInt(p.tokens.length)) return 0;
    const {source, start, end} = at(p.tokens, token);
    if (!at(p.sources, source).library) return 0;
    if (start < 0n || start > end || end > BigInt(p.text.length)) throw new Fault();
    const spelling = Buffer.from(p.text.slice(Number(start), Number(end)).map(Number));
    return Number(spelling.toString("latin1") === "ByteSet" && target.size === 293n);
  },
  cg_ws_res_first_fn([module], packed) {
    const names = ["cg_ws_seg_first_fn", "cg_ws_abort_first_fn"];
    return first(module[names[Number(packed & 3n)] ?? "cg_ws_sig_first_fn"], packed >> 2n);
  },
  opt_index_pool_path([p, bounds], expr, inclusive) {
    if (expr < 0n) return 0;
    const ty = at(p.nodes, expr).type_id;
    if (ty < 0n) return 0;
    const type = at(p.types, ty);
    if (type.kind !== TY_INT || type.index_type < 0n || type.pool < 0n) return 0;
    if (inclusive && (type.flags & F_BOUND_TYPE) !== 0n) return 0;
    const {component_owner: owner, component} = at(p.symbols, type.pool);
    bounds.path_sym = owner < 0n ? type.pool : owner;
    bounds.path_field = owner < 0n ? -1n : component;
    bounds.path_imm = 0n;
    return 1;
  },
  cg_const_divisor([p, out], id, rhs) {
    if (rhs < 0n || kind(p, id) !== TY_INT) return 0;
    const type = at(p.types, id);
    if (type.storage !== 0n || type.index_type >= 0n) return 0;
    const node = at(p.nodes, rhs), v = node.integer, bits = type.count;
    if (node.kind !== N_INTEGER || v === 0n) return 0;
    if ((type.flags & TF_UNSIGNED) !== 0n) {
      if (v < 0n && (bits < 64n || node.type_id !== id)) return 0;
      if (bits < 64n && v > mask(bits)) return 0;
    } else if (v < 0n || bits < 64n && v > mask(bits - 1n)) {
      return 0;
    }
    out.value = v;
    return 1;
  },
  cc_const_scalar_elem([p, out], node, mode) {
    let n = at(p.nodes, node);
    const neg = n.kind === N_UNARY && n.integer === T_MINUS && n.left >= 0n;
    if (neg) {
      if (mode === 1n && p.debug) return 0;
      n = at(p.nodes, n.left);
    }
    const ty = n.type_id < 0n ? 0n : kind(p, n.type_id);
    const word = BigInt.asUintN(64, n.integer);
    if (mode === 1n) {
      if (!(n.kind === N_INTEGER || !neg && n.kind === N_BOOL)) return 0;
      if (!(ty === TY_INT || !neg && ty === TY_BOOL)) return 0;
      out.value = BigInt.asIntN(64, neg ? -word : word);
      return 1;
    }
    if (n.kind !== N_FLOAT || ty !== TY_FLOAT || at(p.types, n.type_id).count !== 64n) return 0;
    // An infinity or a value that is not a number has no constant.
    if ((word >> 52n & 0x7ffn) === 0x7ffn) return 0;
    out.value = BigInt.asIntN(64, neg ? word ^ 1n << 63n : word);
    return 1;
  },
};
// A type below 13 is built in and never owns its elements, so some functions
// need more rows, and arguments that find them.
const TYPES = {
  rows: 18, arguments: [13n, 14n, 15n, 16n, 17n, 3n], kind: [TY_ARRAY, TY_ARRAY, TY_STRUCT],
  array_kind: [0n, A_VAR, A_LIMITED, A_LIMITED, A_GROW, A_GROWSHRINK],
  count: [-1n, 0n, 255n, 256n, 65535n, 65536n, (1n << 32n) - 1n, 1n << 32n],
};
const IMAGES = {
  rows: 18, arguments: [13n, 14n, 15n, 16n, 17n, 3n], kind: [TY_STRUCT, TY_STRUCT, TY_STRUCT, TY_ARRAY, TY_ENUM, TY_REF, N_STRUCT],
  array_kind: [0n, A_VAR, A_LIMITED, A_GROW, A_GROWSHRINK], count: [-1n, 4n], declaration: [-1n, 0n, 1n], tail: [-1n, 0n, 1n, 2n, 3n],
  type_id: [3n, 13n, 14n, 15n, 16n, 17n], next: [-1n, -1n, 4n], storage: [0n, 0n, 0n, 1n], flags: [0n, 0n, F_PAD, F_VARIABLE_MODE, F_ROOT],
  codegen_memo: [0n, 0n, 14n << 16n, 15n << 16n | 1n, 16n << 16n | 3n, 16n << 16n | 16n, 17n << 16n | 48n, 18n << 16n | 49n],
};
const FRAMES = {
  arguments: [0n, 1n, 2n, 3n], kind: [TY_INT, TY_REF, TY_ARRAY, TY_ARRAY, TY_ARRAY, TY_ARRAY, TY_STRUCT, TY_ENUM, TY_TUPLE, TY_TUPLE, TY_TUPLE],
  element: [0n, 1n, 2n], type_id: [0n, 1n, 2n], first: [-1n, 0n, 1n], array_kind: [0n, 0n, A_VAR, A_LIMITED, A_GROW, A_GROWSHRINK], count: [-1n, 4n], size: [8n, 4096n, 4097n, 5000n, 9000n],
  cc_frame_size_cache: [24n, 4096n, 4097n, 70000n], cc_memo_id: [0n, 1n, 2n, 3n], next: [-1n, -1n, 1n, 2n], flags: [0n, 0n, F_PAD],
  cc_memo_flags: [0n, 4n, 5n, 6n, 1n << 24n | 5n, 1n << 24n | 20n | 1n << 21n, 1n << 24n | 5n | 1n << 21n, 1n << 24n | 21n | 2n << 10n | 1n << 21n],
};
const RESULTS = {
  ...FRAMES, storage: [0n, 1n], length_storage: [-1n, 0n, 4n],
  cc_memo_flags: [...FRAMES.cc_memo_flags, 1n << 8n, 2n << 8n, 2n << 8n | 2n << 12n, 1n << 12n, 1n << 16n, 2n << 16n, 1n << 20n],
};
// Values that a table field often has, so that many calls get past the tests.
// A cursor of the parser in a list of up to four tokens.
const TOKENS = {at: [0n, 0n, 1n, 2n, 3n], end: [0n, 1n, 2n, 3n, 4n], kind: [0n, 1n, 40n, 255n, 255n], arguments: [0n, 1n, 40n, 255n]};
const STAMPS = {arguments: [0n, 0n, 1n, 2n, 5n, 6n, 7n], key: [0n, 5n, 6n]};
const CLAIMS = {arguments: [0n, 0n, 0n, 1n, 1n, 6n], key: [0n, 0n, 1n, 1n, 6n]};
const WIDTHS = {
  kind: [TY_INT, TY_ARRAY, TY_ARRAY, TY_TUPLE, TY_TUPLE, TY_STRUCT], array_kind: [0n, A_VAR, A_LIMITED, A_GROW, A_GROWSHRINK],
  count: [-1n, 4n], cc_memo_flags: [0n, 4n, 8n, 1n << 20n, 1n << 9n], arguments: [0n, 1n, 2n, 3n],
};
// A bool and a small index are both one of the arguments.
const FLOWS = {
  rows: 3, arguments: [0n, 1n], narrowed: [-1n, 0n, 1n, 2n], narrowed_count: [0n, 0n, 1n, 2n, 3n, 4n],
  born: [0n, 1n, 2n], flow_stamp: [0n, 1n, 2n],
};
const COMMON = {
  stamp: STAMPS,
  stamp_both: STAMPS,
  stamp_four: STAMPS,
  claim: CLAIMS,
  claim_both: CLAIMS,
  find: {arguments: [0n, 1n, 2n, 3n], key: [0n, 1n, 2n, 3n]},
  chase: {arguments: [0n, 1n, 2n, 3n], next: [-1n, 0n, 1n, 2n, 3n]},
  paces: {arguments: [0n, 1n, 2n, 3n], next: [-1n, 0n, 1n, 2n, 3n]},
  cg_frame_tail_destination: {arguments: [0n, 0n, 0n, 0n, 1n, 2n], construction: [-1n, 0n, 0n, 1n], integer: [0n, 1n, 24n, 64n, 300n, -1n, 1n << 33n], header: [0n, 3n, 64n, 200n, 20000n]},
  cg_member_memory_offset: {
    ...IMAGES, arguments: [0n, 1n, 2n, 3n, 4n, 5n, 13n, 14n], kind: [N_FIELD, N_FIELD, N_FIELD, TY_REF, TY_STRUCT, TY_ARRAY], symbol: [0n, 1n, 2n, 3n, 4n, 5n, -1n],
    left: [0n, 1n, 2n, 3n], element: [3n, 13n, 14n, 15n], optimization: [2n, 2n, 2n, 1n], safe_refs: [1n, 1n, 1n, 0n], resolver: [-1n, -1n, -1n, 0n], prefix_helper: [-1n, -1n, -1n, 5n],
    integer: [0n, 8n, 24n, 65535n, 4294901759n, 4294901760n, -8n], maximum_pages: [0n, 1n, 65535n, 65536n], length_storage: [-1n, -1n, 0n],
  },
  cc_empty_global_owner_init: {
    rows: 4, arguments: [0n, 0n, 1n, 2n, 3n], node: [0n, 1n, 2n, 3n, -1n], symbol: [0n, 0n, 1n, 2n, 3n], type_id: [0n, 1n, 2n, 3n], right: [-1n, 0n, 1n, 2n, 3n], first: [-1n, -1n, -1n, 0n],
    third: [-1n, -1n, -1n, 0n], kind: [TY_ARRAY, TY_ARRAY, N_VARIABLE, N_VARIABLE, N_ARRAY, N_ARRAY, TY_INT, TY_REF, TY_STRUCT, TY_ENUM], array_kind: [0n, A_VAR, A_LIMITED, A_GROW, A_GROW, A_GROWSHRINK],
    element: [0n, 1n, 2n, 3n], count: [-1n, 4n], storage: [0n, 1n], length_storage: [-1n, 0n], declaration: [-1n, 0n, 1n], next: [-1n, -1n, 1n, 2n], flags: [0n, 0n, F_PAD, F_VARIABLE_MODE, F_ROOT],
    cc_memo_id: [0n, 1n, 2n, 3n], cc_memo_flags: [0n, 0n, 1n, 2n, 3n, 4n, 5n, 8n, 21n],
  },
  cg_branch: {arguments: [0n, 1n, 2n], labels: [0n, 1n, 2n], parallel: [0n, 1n, 1n]},
  cg_symbol_address: {
    rows: 4, arguments: [-1n, 0n, 0n, 0n, 0n, 1n, 1n, 1n, 2n, 3n, 4n], flags: [0n, 0n, 1n, 2n], globals: [-1n, 5n, 63n, 64n, 300n, 8192n, (1n << 31n) - 1n], slot_base: [-1n, 0n, 1n],
    symbol: [-1n, 0n, 1n, 2n], local: [-1n, 0n, 3n, 64n, 200n, 20000n], value: [0n, 0n, 0n, 0n, 0n, 0n, 1n], sroa_count: [0n, 0n, 0n, 0n, 0n, 0n, 2n],
  },
  cg_capture_arguments: {
    rows: 4, arguments: [0n, 1n, 2n, 3n], capture_row_by_node: [-1n, 0n, 1n, 2n, 3n], head: [-1n, 0n, 1n, 2n], next: [-1n, -1n, 0n, 1n, 2n, 3n],
    flags: [0n, 0n, 1n, 2n], globals: [0n, 5n, 63n, 64n, 300n, 8192n, (1n << 31n) - 1n], slot_base: [-1n, 0n, 0n, 1n], symbol: [0n, 0n, 1n, 1n, 2n],
    local: [0n, 3n, 64n, 200n, 20000n], value: [0n], sroa_count: [0n],
  },
  cg_literal_saved: {rows: 4, arguments: [0n, 0n, 1n, 2n, 3n, 4n, 6n], work: [0n, 1n, 2n, 3n, 4n], parallel: [1n, 1n, 1n, 0n]},
  region_sum: {arguments: [0n, 0n, 1n, 40n, 1n << 62n, (1n << 63n) - 1n, -1n]},
  cg_closure: {
    rows: 4, arguments: [0n, 1n, 2n, 3n], capture_row_by_node: [-1n, 0n, 1n, 2n, 3n], head: [-1n, 0n, 1n, 2n], next: [-1n, -1n, 0n, 1n, 2n, 3n],
    flags: [0n, 0n, 1n, 2n], globals: [0n, 5n, 63n, 64n, 300n, 8192n, (1n << 31n) - 1n], slot_base: [-1n, 0n, 0n, 1n], symbol: [0n, 0n, 1n, 1n, 2n],
    local: [0n, 3n, 64n, 200n, 20000n], value: [0n], sroa_count: [0n],
    first: [-1n, 0n, 1n, 2n], node: [0n, 1n, 2n, 3n], capture_count: [0n, 1n, 2n, 3n, 40n],
    table_index: [-65n, -64n, -1n, 0n, 5n, 63n, 64n, 8191n, 8192n, 1n << 40n], frame_bytes: [0n, 1n, 4n, 8n, 60n, 120n, 9000n],
  },
  cg_emit_coro_frame_ptr: {
    rows: 4, function: [0n, 1n, 2n, 3n], first: [0n, 1n, 2n, 3n], flags: [0n, 0n, 1n, 2n], globals: [-1n, 5n, 63n, 64n, 300n, 8192n, (1n << 31n) - 1n], slot_base: [-1n, 0n, 1n],
    symbol: [0n, 1n, 1n, 2n], local: [-1n, 0n, 3n, 64n, 200n, 20000n], value: [0n, 0n, 0n, 0n, 1n], sroa_count: [0n, 0n, 0n, 0n, 0n, 0n, 2n], resolver: [-1n, 0n, 5n, 200n],
  },
  opt_collect_name: {rows: 4, owner: [-1n, 0n, 1n, 2n], dep_used: [-1n, 0n, 1n, 2n]},
  life_bump_gval_cell: {arguments: [0n, 1n, 3n, 5n, 40n, 1099n]},
  life_mark_cell_read: {arguments: [0n, 0n, 1n, 2n, 3n], cls_act: [1n, 1n, 2n, 0n], frame: [0n, 0n, 1n], island: [0n, 0n, 1n]},
  life_mark_root_read: {
    arguments: [-1n, 0n, 1n, 1n, 2n, 3n], cls_act: [1n, 1n, 2n, 0n], cls_self_dirty: [0n, 0n, 0n, 1n],
    frame: [0n, 1n, -1n], class_frame: [0n, 1n, -1n], island: [0n, 1n, -1n],
  },
  life_set_contents: {
    arguments: [-1n, 0n, 0n, 1n, 2n, 3n], contents: [-1n, 0n, 1n], live_contents: [0n, 1n, 2n],
    cls_act: [1n, 1n, 0n], root_read_act: [1n, 1n, 2n], cls_self_dirty: [0n, 0n, 1n],
    frame: [0n, 0n, 1n], class_frame: [-1n, -1n, 1n], flags: [0n, 1n, 2n, 4n],
  },
  life_par_vis_mark: {
    arguments: [0n, 0n, 1n, 2n, 3n, 1023n, 1024n, 3072n, 5121n], vis_keys: [-1n, -1n, 0n, 1n, 2n], vis_gen: [0n, 1n, 2n], vis_cur: [0n, 1n, 2n],
  },
  cc_run_skip: {arguments: [0n, 0n, 1n, 2n]},
  life_fp_map_clear: {touched_len: [0n, 0n, 1n, 1n, 2n], touched: [0n, 0n, 1n, 2n]},
  life_depth_note: {arguments: [0n, 0n, 1n, 2n, 3n, 5n], map_depths: [1n, 2n, 3n, 4n, 5n]},
  life_summary_insert: {arguments: [0n, 1n, 2n, 3n, 6n, -5n], index: [-1n, -1n, 0n], summary_l1_mask: [0n, 1n, 1n, 3n]},
  parse_refresh: TOKENS,
  parse_next: TOKENS,
  parse_rewind: {rows: 7, arguments: [-1n, 0n, 0n, 1n, 2n, 3n, 7n, 8n, (1n << 63n) - 1n]},
  parse_defer_body: {rows: 7, kind: [9n, 9n, 101n, 10n, 10n, 1n, 0n, 255n, 255n]},
  parse_accept: TOKENS,
  parse_error: {...TOKENS, tentative: [1n, 1n, 0n], flags: [0n, 1n, 1n]},
  parse_angle_end: {...TOKENS, kind: [0n, 40n, 44n, 44n, 255n], tentative: [1n, 1n, 0n], flags: [0n, 1n, 1n]},
  parse_expect: {...TOKENS, tentative: [1n, 1n, 0n], flags: [0n, 1n, 1n]},
  location_token: {
    arguments: [0n, 1n, 2n, 3n], token: [0n, 1n, 2n], source: [0n, 1n], first: [0n, 0n, 1n, 2n], end: [2n, 3n, 4n],
  },
  cg_image_owner: IMAGES,
  cg_region_value: IMAGES,
  cc_indirect: FRAMES,
  cc_result_indirect: RESULTS,
  cc_tuple_channels: RESULTS,
  cg_publish_header: {arguments: [0n, 1n, 4n, 4n, 64n], header_helper: [0n, 5n, 127n, 128n, 20000n]},
  cg_owner_read_capacity: {arguments: [-1n, 0n, 127n, 128n, 2147483647n], serial: [-1n, 0n, 127n, 128n]},
  cg_region_cursor_slot: {arguments: [-1n, 0n, 127n, 128n, 2147483647n], params: [0n, 1n, 127n, 128n]},
  cg_region_publish_at: {arguments: [-1n, 0n, 127n, 128n, 2147483647n], serial: [-1n, 0n, 127n, 128n]},
  cg_set_array_anchor: {
    rows: 3, arguments: [-1n, 0n, 1n, 2n, 127n, 128n, 2147483647n], params: [0n, 1n, 128n],
    array_kind: [0n, A_VAR, A_GROW, A_LIMITED], length_storage: [0n, 1n, 2n, 4n, 8n, 127n, -1n, 1n << 34n],
  },
  cg_message_bytes: {arguments: [-1n, 0n, 127n, 128n, 16384n], data: [1n, 5n, 127n, 128n, 300n], length: [0n, 2n, 64n, 8191n, 8192n]},
  cg_index_add_scaled: {arguments: [0n, 1n, 2n, 4n, 8n, 16n, 32n, 64n, 65n, 128n, 256n, 300n, 20000n]},
  check_names_storage: {
    arguments: [0n, 0n, 1n, 2n, 3n], kind: [N_NAME, N_MEMBER, N_MEMBER, N_INDEX, N_SLICE, N_UNARY, N_STRUCT, TY_STRUCT, TY_STRUCT, T_IDENT],
    flags: [0n, 2n, 4n, F_ROOT, F_ROOT, F_PAD], component_owner: [-1n, 0n, 1n, 2n], component: [-1n, -1n, 0n, 1n], symbol: [0n, 1n, 2n],
    left: [0n, 1n, 2n, 3n], declaration: [0n, 1n, 2n], type_id: [-1n, 0n, 1n, 2n], first: [-1n, 0n, 1n, 2n], next: [-1n, -1n, 0n, 1n],
    token: [0n, 1n, 2n], name_token: [0n, 1n, 2n], start: [0n], end: [0n, 0n, 1n], text_start: [0n, 1n, 2n], size: [0n, 8n, -1n],
  },
  wchk_commit_guses: {arguments: [0n, 0n, 1n, 2n, 3n]},
  check_nonnegative_set: {arguments: [-2n, -1n, 0n, 1n, 2n, 7n, 9n, BigInt(ROOM - 1), 0xffffffffn, (1n << 63n) - 1n]},
  wchk_set_replay_key: {arguments: [0n, 1n, 2n, 5n, 40n, -1n]},
  wchk_set_fn_syms: {arguments: [0n, 1n, 2n, 5n, 40n, -1n]},
  inner_mark: {arguments: [0n, 1n, 2n, 3n, 4n, 5n]},
  inner_place: {arguments: [0n, 1n, 2n, 3n, 4n]},
  inner_key: {arguments: [0n, 1n, 2n, 3n, 4n]},
  cg_push_parameter_use: {"batch.parameter_uses_len": [0n, 1n, 2n, 3n, 4n, 5n]},
  cg_bundled_host_param: {
    rows: 7, kind: [5n, 6n, 7n, 8n], flags: [0n, 4n], element: [1n, 2n, 6n], length_storage: [-1n, 0n],
    declaration: [-1n, 0n, 1n, 2n], array_kind: [1n, 3n], size: [8n, 293n],
  },
  cg_region_call: {arguments: [0n, 1n, 7n, -1n], "batch.calls_len": [0n, 1n, 2n, 3n, 4n]},
  life_summary_seen: {arguments: [0n, 0n, 1n, 2n]},
  life_summary_base_hash: {arguments: [-3n, -2n, -1n, 0n, 9n], kind: [0n, 4n, 4n, 5n]},
  cc_field_index: {arguments: [-1n, 0n, 1n, 2n, 3n, 4n, 1n << 32n, -(1n << 63n)]},
  cc_is_packed: {arguments: [-1n, 0n, 1n, 2n, 3n, 4n, 1n << 32n, -(1n << 63n)]},
  cc_flat_image_reference: {
    ...RESULTS, kind: [TY_INT, TY_STRUCT, TY_REF, TY_REF, TY_REF, TY_BOOL, TY_REF], declaration: [0n, 1n],
    flags: [0n, 0n, 2n, 0n, F_PAD], length_storage: [-1n, -1n, -1n, 0n, 1n], element: [0n, 1n, 1n, -1n], pool: [-1n, 0n],
    size: [8n, 24n, 4096n], cc_frame_size_cache: [8n, 24n], cc_region_width_cache: [0n, 0n, 1n],
    cc_memo_id: [0n, 1n, 0n, 1n, -1n], cc_memo_flags: [1n, 2n, 3n, 64n, 128n, 192n, 96n, 112n, 160n, 224n, 240n],
    arguments: [0n, 0n, 1n, 1n, 2n, -1n, 1n << 31n],
  },
  cc_bounded_relative_image: {
    ...RESULTS, kind: [TY_INT, TY_BOOL, TY_STRUCT, TY_STRUCT, TY_REF, TY_ARRAY], declaration: [0n, 1n], pool: [-1n, 0n],
    size: [8n, 24n, 4096n], cc_frame_size_cache: [8n, 24n], cc_region_width_cache: [0n, 0n, 1n],
    cc_memo_flags: [2n, 1n, 3n, 64n, 128n, 192n, 96n, 112n, 160n, 224n, 240n],
  },
  cc_flat_relative_image: {
    ...RESULTS, kind: [TY_STRUCT, TY_STRUCT, TY_REF, TY_REF, TY_REF, TY_INT, TY_BOOL, TY_ARRAY], pool: [-1n, 0n, 0n, 1n], declaration: [0n, 1n],
    size: [8n, 24n, 4096n], cc_frame_size_cache: [8n, 24n], cc_region_width_cache: [0n, 0n, 1n],
    cc_memo_flags: [2n, 2n, 2n | 2n << 2n, 2n | 1n << 2n | 2n << 12n | 1n << 20n | 1n << 21n, 1n, 3n, 2n | 1n << 6n, 2n | 2n << 6n],
  },
  cc_receives: RESULTS,
  cg_forward_result_channel: {
    ...IMAGES, kind: [...IMAGES.kind, TY_TUPLE, N_CALL, N_CALL, N_BLOCK, N_IF, N_GUARD, N_MATCH, N_LOOP, N_WHILE], first: [-1n, 0n, 1n, 2n],
    type_id: [-3n, -2n, ...IMAGES.type_id], symbol: [-1n, 0n, 1n], flags: [...IMAGES.flags, 0n, F_DISPATCH, S_BUILTIN],
    arguments: [0n, 1n, 2n, 13n, 14n, 17n],
  },
  cc_helper_indirect: FRAMES,
  validation_thread_call_target: {flags: [0n, 1n, F_THREAD, F_THREAD + 1n], node: [-1n, 0n, 1n, 2n, 3n], arguments: [-1n, 0n, 1n, 2n]},
  validation_value_type: {kind: [TY_INT, TY_INT, TY_BOOL], storage: [0n, 1n, 2n], arguments: [-1n, 0n, 1n, 2n]},
  cg_copy_frame_prefix: {
    arguments: [-1n, 0n, 0n, 1n, 2n, 128n], kind: [TY_STRUCT, TY_STRUCT, TY_STRUCT, TY_REF],
    tail: [-1n, 0n, 0n, 1n, 2n], type_id: [-1n, 0n, 1n, 2n, 4n],
    integer: [-1n, 0n, 1n, 64n, 128n, 8192n], prefix_helper: [-1n, 0n, 1n, 128n, 16384n],
  },
  cg_temporary: {
    ...TYPES, arguments: [0n, 1n, ...TYPES.arguments], kind: [TY_ARRAY, TY_STRUCT, TY_REF, TY_INT, TY_FN, TY_ENUM], length_storage: [-1n, 0n, 4n],
    storage: [0n, 1n], size: [-1n, 0n, 1n, 12n, 300n], align: [0n, 1n, 4n, 8n, 16n],
  },
  record: {rows: 3, arguments: [0n, 1n, 2n]},
  retag: {rows: 3, arguments: [0n, 1n, 2n, 255n]},
  retag_both: {rows: 3, arguments: [0n, 1n, 2n, 255n]},
  check_flow_set: FLOWS,
  check_flow_set_full: FLOWS,
  lin_set: FLOWS,
  lin_clear_empties: {...FLOWS, lin_empty: [0n, 1n, 2n, 0x80000000n, 0xffffffffn]},
  lin_release_scope_claims: {...FLOWS, linear: [0n, 1n, 1n], lin_state: [0n, 1n, 1n, 2n], lin_claim: [0n, 1n]},
  check_logical_capture: {rows: 4, flow_clock: [0n, 1n, 2n], narrowed_count: [-1n, 0n, 1n, 2n, 3n, 4n]},
  check_logical_apply: {...FLOWS, node: [0n, 1n], symbol: [-1n, 0n, 1n, 2n], variable_lookup: [-1n, 0n, 1n, 2n]},
  check_set_assigned: FLOWS,
  check_set_narrowed: FLOWS,
  cc_transfer_width: WIDTHS,
  cc_emit_simple_while_leaf: {
    arguments: [0n, 0n, 1n, 2n], kind: [N_NAME, 0n, N_NAME, 12n],
    symbol: [-2147483648n, -1n, 0n, 2147483647n], type_id: [-2147483648n, -1n, 0n, 2147483647n],
    integer: [-(1n << 63n), -1n, 0n, 1n, (1n << 63n) - 1n],
  },
  cc_map_value: {...WIDTHS, serial: [0n, 7n, -1n]},
  cg_length_store: TYPES,
  cg_length_load: TYPES,
  cg_value_array_adaptation: {
    ...TYPES, array_kind: [A_VAR, A_VAR, A_VAR, A_GROW, A_GROWSHRINK, A_LIMITED], type_id: TYPES.arguments, length_storage: [4n, 8n],
  },
  watch_syntax_slot: {
    token: [0n, 1n, 2n], source: [0n, 1n, 2n], value: [0n, 1n, 2n], root: [0n, 1n, 2n], node_count: [1n, 2n, 3n],
  },
  cg_const_divisor: {
    kind: [TY_INT, N_INTEGER], storage: [0n], index_type: [-1n], count: [8n, 16n, 32n, 64n],
    integer: [-(1n << 63n), -1n, 0n, 1n, 127n, 128n, 255n, 256n, 65535n, 65536n,
      (1n << 31n) - 1n, 1n << 31n, (1n << 32n) - 1n, 1n << 32n],
  },
  wchk_ty_rec_eq: {kind: [WCHK_TY_TUPLE, WCHK_TY_NOMINAL, 0n], first: [0n, 0n, 1n, 2n], count: [0n, 1n, 2n, 3n, 4n]},
  cc_const_scalar_elem: {
    kind: [N_INTEGER, N_UNARY, N_UNARY, N_FLOAT, N_FLOAT, N_BOOL, TY_INT, TY_FLOAT, TY_BOOL], count: [64n, 64n, 32n],
    integer: [T_MINUS, T_MINUS, T_MINUS, 0n, 5n, -1n, -(1n << 63n), 0x3ff0n << 48n, 0x7ff0n << 48n,
      (0x7ff0n << 48n) - 1n, (0x7ff0n << 48n) + 1n, -(0x10n << 48n), -(0x10n << 48n) - 1n, (1n << 63n) - 1n],
  },
};
// Minimum successful runs among the 20,000 inputs, including writers
// promoted from partial proofs that still have entry conditions.
const LEAST = {cg_set_array_anchor: 18000, cc_flat_image_reference: 11800, cg_frame_tail_destination: 6000, cc_empty_global_owner_init: 18000, record: 17000, check_flow_set_full: 16000, lin_set: 17900, retag: 13500, retag_both: 9300, check_flow_set: 16000, check_set_assigned: 17500, check_set_narrowed: 16000, cg_literal_saved: 13500, region_sum: 11000, inner_mark: 15900, inner_place: 7700, cc_stage_leave: 18200, check_names_storage: 6400, wchk_commit_guses: 9400, cg_region_call: 18400, life_summary_seen: 12000, cg_symbol_address: 8100, cg_closure: 14200, cg_emit_coro_frame_ptr: 11500, cg_capture_arguments: 16100, cc_tuple_channels: 18700, cc_flat_relative_image: 18600, cc_bounded_relative_image: 18200, stamp: 15000, stamp_both: 7000, stamp_four: 4800, claim: 3400, claim_both: 700, chase: 6000, paces: 6000, cg_branch: 14000, parse_error: 10000, parse_expect: 11000, parse_angle_end: 14000, life_mark_cell_read: 16500, life_par_vis_mark: 13700, parse_refresh: 13000, parse_next: 13000, parse_rewind: 16000, parse_accept: 13000, location_token: 18500, cc_run_skip: 11000, life_depth_note: 14500, life_fp_map_clear: 12500, life_summary_insert: 7600, cg_image_owner: 18000, cg_region_value: 17500, cc_indirect: 17000, cc_helper_indirect: 7000, check_binding_push: 13000, check_interval_push: 13000, link: 13000, trade: 2300, called: 12500, cc_transfer_width: 16500, operation_return: 3000, operation_reject_if: 11000, opt_watch_dependency: 3000, cc_map_value: 17000, cg_temporary: 18000, validation_thread_call_target: 11000, validation_value_type: 11500, cc_result_indirect: 16500, cc_receives: 16500, cg_forward_result_channel: 18300, share: 2300, follow: 1000};
// More than the rounds of any loop here, whose arrays have at most four rows.
const ROUNDS = 6;
// Random inputs that seldom agree are made to agree here.
const ALIKE = {
  // Fill a prefix with valid variable indices, including repeated
  // entries. Other runs can still encounter a bad index or link.
  check_logical_capture([c, list], pick) {
    if (!pick(4)) return;
    const ids = c.narrowed_variables;
    c.narrowed_count = BigInt(pick(ids.length + 1));
    for (let i = 0; i < ids.length; i++) ids[i] = BigInt(pick(c.variables.length));
    list.last = pick(2) ? -1n : BigInt(pick(c.integer_work.length));
  },
  parse_defer_body([p, c], pick) {
    p.nodes.length = pick(p.nodes.length + 1);
    c.at = BigInt(pick(4));
    c.end = c.at + BigInt(pick(8 - Number(c.at)));
    c.namespace_token = BigInt.asIntN(32, c.namespace_token);
  },
  // An empty array as the initial value of a global that owns a growing array.
  cc_empty_global_owner_init([p], symbol, pick) {
    const type = p.types[p.symbols[symbol]?.type_id];
    if (!type || p.nodes.length < 2 || pick(3) === 0) return;
    p.symbols[symbol].node = 0n;
    Object.assign(p.nodes[0], {kind: N_VARIABLE, first: -1n, symbol, right: 1n});
    Object.assign(p.nodes[1], {kind: N_ARRAY, first: -1n, right: -1n, third: -1n});
    Object.assign(type, {kind: TY_ARRAY, array_kind: pick(2) ? A_GROW : A_GROWSHRINK});
  },
  opt_collect_name([p, c], node, depsOnly, pick) {
    // All searches must terminate. For a collision we need a second
    // reachable slot, so use only a power-of-two length on that path.
    for (const cell of c.slots) cell.value = -1n;
    const n = c.nodes[node];
    if (!n) return;
    if (pick(4)) n.flags |= 1n << 51n;
    if (pick(3)) n.symbol = BigInt(pick(3));
    if (c.slots.length && c.entries.length && pick(2)) {
      const mask = BigInt(c.slots.length - 1);
      const slot = (n.symbol ^ (n.symbol >> 11n)) & mask;
      c.slots[slot].value = 0n;
      const collision = mask && !(BigInt(c.slots.length) & mask) && pick(2);
      c.entries[0].symbol = collision ? -1n : n.symbol;
    }
    c.used = BigInt(pick(c.entries.length + 1));
  },
  wchk_ty_rec_eq([module, a, b], extra, pick) {
    if (pick(8) === 0) return;
    const {first, count} = b;
    Object.assign(b, a);
    if (pick(6) === 0) b.first = first;
    if (pick(6) === 0) b.count = count;
    const start = Number(a.first), part = start < 0 ? [] : module.watch_chk_tuple_elems.slice(start, start + extra.length);
    if (pick(6)) extra.splice(0, part.length, ...part);
    if (pick(6)) a.count = b.count = BigInt(extra.length);
  },
};
export const stepWriters = Object.keys(UPDATES);

function random(state) {
  return n => {
    state = BigInt.asUintN(64, state * 6364136223846793005n + 1442695040888963407n);
    return Number((state >> 33n) % BigInt(n));
  };
}

function store(bytes, type, pos, value) {
  // A signed byte is given by its bits.
  if (type === 1 || type === 2 || type === 6) bytes.writeUInt8(Number(value), pos);
  else if (type === 7) bytes.writeUInt16LE(Number(value), pos);
  else if (type === 4) bytes.writeInt32LE(Number(value), pos);
  else if (type === 8) bytes.writeUInt32LE(Number(value), pos);
  else bytes.writeBigInt64LE(value, pos);
}

// Count flat hits and the primitive self-relative paths before the call changes the memo.
function boundedPath(types, id) {
  if (id < 0n || id >= 2147483648n) return;
  const row = types[Number(id)];
  if (!row || row.cc_memo_id !== id) return;
  const flat = row.cc_memo_flags >> 6n & 3n;
  if (flat === 2n) return "short circuit";
  if (!flat || ![TY_INT, TY_BOOL].includes(row.kind)) return;
  const self = row.cc_memo_flags >> 4n & 3n;
  return self === 2n ? "self yes" : self ? "self no" : "self miss";
}

export function stepWriter(name, call, instance, {signature, wasm, partial}) {
  const memory = Buffer.from(instance.exports.memory.buffer), pick = random(0x57e9n);
  const {rows: spares, stack, room: once, plan = ""} = wasm.procedure ?? {rows: [], stack: 0, room: 0};
  // Each round of a loop that follows a plan finds the free room of the first one.
  const rounds = plan.includes("Turns{") ? ROUNDS : 1, room = once * rounds, free = new Map(spares.map(([at, n]) => [at, n * rounds]));
  const records = [signature.projected, ...signature.projected.others ?? []];
  // The switches of the compiler that the function reads stand behind its arguments.
  const switches = signature.globals ?? [], buffer = signature.emission?.code;
  // Several written records stand one after the other in the list of free rows.
  const shifts = new Map(), joined = signature.emission?.joined ?? [];
  joined.reduce((sum, i) => { shifts.set(i, sum); return sum + records[i].bytes; }, 0);
  // Their fields are numbered one after the other in the same way.
  const numbered = new Map();
  joined.reduce((sum, i) => { numbered.set(i, sum); return sum + records[i].fields.length; }, 0);
  const params = signature.parameters.slice(records.reduce((n, r) => n + r.observed.length, 0), signature.parameters.length - switches.length)
    // Stands for the answers of a function with its own proof, which the code calls.
    .filter(type => type !== -1);
  const common = COMMON[name] ?? {}, integers = signature.integer_slices?.[0]?.[0];
  const value = (type, field) => {
    if (field in common && pick(8)) return common[field][pick(common[field].length)];
    if (type === 1) return BigInt(pick(2));
    if (type === 2 || type === 6) return BigInt(pick(256));
    if (type === 7) return BigInt(pick(4) ? pick(4) : pick(65536));
    if (type === 8) return BigInt.asUintN(32, BigInt(pick(65536)) << BigInt(pick(17)));
    if (pick(40)) return [-2n, -1n, -1n, 0n, 0n, 1n, 2n, 3n, 3n, 3n, 1n << 28n][pick(11)];
    const limit = 2n ** (type === 4 ? 31n : 63n);
    return [-limit, 1n - limit, limit - 2n, limit - 1n][pick(4)];
  };
  const resized = signature.emission?.fits ?? signature.resized ?? [];
  const branches = new Set();
  const counts = {returns: 0, faults: 0}, answers = new Set(), page = resized.length ? 32768 : 16384;
  const linked = {check_binding_push: "binding_work", check_interval_push: "interval_work"}[name];
  const links = {first: 0, previous: 0};
  const anchor = name === "cg_set_array_anchor";
  if (anchor) counts.outside = 0;
  const slots = {cg_forward_span: 3, cg_sp_slot_addr: 2, cg_sp_load64: 2}[name];
  const cursorSlot = name === "cg_region_cursor_slot", publishAt = name === "cg_region_publish_at";
  const capacity = name === "cg_owner_read_capacity";
  if (cursorSlot || publishAt || capacity) counts.outside = 0;
  const saves = {ws_pack: 1, cg_mark_regions: 2}[name];
  const search = {first: 0, later: 0, appended: 0};
  const abort = name === "cg_abort_helper";
  const lines = name === "cg_ws_push_ext_line";
  const scanning = abort || lines || name === "check_note_literal_use";
  const span = name === "cg_emit_in_span";
  const channelTarget = name === "cc_channel_target";
  const serialWriter = name === "cc_run_writer" || name === "cc_image_padding" || channelTarget;
  const epochs = name === "life_bump_gval_cell";
  const widthCaller = !partial && (name === "cc_transfer_width" || name === "cc_map_value");
  const helper = !partial && name === "cc_helper_indirect";
  const frameCaller = !partial && (name === "cc_indirect" || helper);
  const imageCaller = !partial && (name === "cg_image_owner" || name === "cg_region_value");
  const tupleCaller = !partial && name === "cc_tuple_channels";
  const flatCaller = !partial && name === "cc_flat_relative_image";
  const boundedCaller = !partial && name === "cc_bounded_relative_image";
  const referenceCaller = !partial && name === "cc_flat_image_reference";
  const flatPaths = new Set();
  const layoutCaller = name === "cg_copy_frame_prefix" || frameCaller || imageCaller || tupleCaller || flatCaller || boundedCaller || referenceCaller;
  const summary = name === "life_summary_insert";
  const attaches = name === "operation_return" || name === "operation_reject_if";
  const storage = name === "check_names_storage";
  const decodeSymbols = name === "life_watch_can_decode_lsyms";
  // Two globals, two locals and two formals. Exercise the last valid
  // and first missing indices before generating arbitrary links.
  const encodings = decodeSymbols ? [
    [[1n, -2n, -1000001n], 1], [[2n], 0], [[-3n], 0],
    [[-999999n], 0], [[-1000000n], 1], [[-1000002n], 0],
    [[2n], 0, (1n << 63n) - 1n],
  ] : [];
  if (attaches || storage || decodeSymbols) counts.cycles = 0;
  if (summary) counts.cycles = counts.outside = 0;
  const parameterUse = name === "cg_push_parameter_use", baseHash = name === "life_summary_base_hash";
  const undo = name === "wchk_commit_guses", symbols = name === "wchk_set_fn_syms" || name === "wchk_set_replay_key";
  if (parameterUse || baseHash) counts.outside = 0;
  const frames = [[4096n, 0], [4097n, 1], [-1n, 0]];
  // The first three queries can each stop a large frame from being passed
  // indirectly. The last query can require it even at exactly 4096.
  if (helper) frames.push([4097n, 0, "image"], [4097n, 0, "self"], [4097n, 0, "tail"], [4096n, 1, "relative"]);
  if (layoutCaller || widthCaller) counts.unmodeled = 0;
  if (slots || saves || abort || span || serialWriter || epochs || widthCaller) counts.outside = 0;
  let secondOnly = 0;
  const pathCases = new Set();
  const notes = new Set();
  const rootMarks = new Set(), cellMarks = new Set();
  const contentsPaths = new Set();
  const outcomes = new Set();
  // The compiled code names a module variable by its address.
  const own = records.map(r => r.variables ? 1024 : null);
  assert(!switches.length || !own.some(x => x !== null), "switches beside a record of module variables");
  const first = Math.max(8203 + (records.find(r => r.variables)?.bytes ?? 0), ...switches.map(x => x.address + 72));
  for (let run = 0; run < 20000; run++) {
    const encoding = encodings[run];
    memory.fill(0xa7, first - 64, first + page);
    let next = first;
    const take = size => { const pos = next; next += size + 1 + pick(17); return pos; };
    const places = [], tables = [], bases = [], model = [], lists = new Map();
    for (const [i, {observed, bytes}] of records.entries()) {
      const base = own[i] ?? take(bytes), state = {};
      bases.push(base);
      model.push(state);
      for (const field of observed) {
        const pos = base + field.offset;
        if (!field.table) {
          // A borrowed number is a record with one field that has no name.
          const key = field.name || "value";
          state[key] = value(field.type, key);
          places.push(() => [[field.type, pos, state[key]]]);
          continue;
        }
        const {mode, stride, columns, fields, row: element} = field.table;
        const length = name === "cg_bundled_host_param" && field.name === "text" ? 9
          : encoding ? 2 : common.rows && fields.length ? common.rows : pick(5);
        // Reserve exactly what the receipt asks for.
        const spare = (numbered.get(i) ?? 0) + field.ordinal === buffer ? room : resized.includes(field.ordinal) ? stride * ROOM :
          stride * (free.get((shifts.get(i) ?? 0) + field.offset) ?? 0);
        if (mode === "slice" || mode === "mutable") {
          // The address and length stay put, even if a row changes.
          if (mode === "mutable") assert.equal(spare, 0);
          const rows = Array.from({length}, () => Object.fromEntries(columns.map(c => [c.name, value(c.type, c.name)])));
          const data = take(length * stride);
          state[field.name] = rows;
          places.push(() => [[5, pos, BigInt(length) << 32n | BigInt(data)],
            ...rows.flatMap((row, i) => columns.map(c => [c.type, data + i * stride + c.offset, row[c.name]]))]);
          continue;
        }
        assert(["dynamic", "inline"].includes(mode));
        const header = mode === "inline" ? pos : take(24), data = take(length * stride + spare + 16), pool = data + length * stride + spare;
        if (mode === "dynamic") memory.writeUInt32LE(header, pos);
        memory.fill(0, header, header + 24);
        memory.writeUInt32LE(data, header);
        memory.writeUInt32LE(pool, header + 8);
        memory.fill(0, pool, pool + 16);
        memory.writeUInt32LE(data, pool + 8);
        state[field.name] =
          Array.from({length}, () => fields.length ? Object.fromEntries(columns.map(c => [c.name, value(c.type, c.name)])) : value(element, field.name));
        tables.push(bytes => {
          bytes.writeUInt32LE(state[field.name].length, header + 4);
          bytes.writeUInt32LE(data + state[field.name].length * stride, pool);
        });
        // The update may put another array of rows in the place of this one.
        const cells = (row, pos) => fields.length ? columns.map(c => [c.type, pos + c.offset, row[c.name]]) : [[element, pos, row]];
        places.push(() => {
          const rows = state[field.name];
          const written = rows.popped ? [...rows, ...rows.popped] : rows;
          return written.flatMap((row, i) => cells(row, data + i * stride));
        });
      }
    }
    // A slice of i32 numbers is an address and a length in one word.
    const draw = () => params.map(type => {
      if (type === 12) {
        const text = Array.from({length: pick(5)}, () => value(6)), pos = take(text.length);
        places.push(() => text.map((x, i) => [6, pos + i, x]));
        lists.set(text, BigInt(text.length) << 32n | BigInt(pos));
        return text;
      }
      if (type !== integers) return value(type, "arguments");
      const numbers = encoding?.[0] ?? Array.from({length: pick(5)}, () => value(4)), pos = take(4 * numbers.length);
      places.push(() => numbers.map((x, i) => [4, pos + 4 * i, x]));
      lists.set(numbers, BigInt(numbers.length) << 32n | BigInt(pos));
      return numbers;
    });
    if (switches.length) {
      const values = {};
      for (const {name, address} of switches) {
        values[name] = BigInt(pick(2));
        places.push(() => [[1, address, values[name]]]);
      }
      model.push(values);
    }
    let args = (integers || params.includes(12) || ALIKE[name]) ? draw() : undefined;
    if (name === "cg_bundled_host_param") {
      const [p] = model;
      args = [BigInt(pick(10) - 1), [98n, 105n, 111n, 112n, 115n, value(6)][pick(6)]];
      if (run < 16) {
        const [type, target] = p.types;
        args = [0n, 98n];
        Object.assign(type, {kind: TY_REF, element: 1n, length_storage: -1n, flags: 4n});
        Object.assign(target, {kind: TY_STRUCT, declaration: 0n, size: run === 8 ? 292n : 293n});
        p.nodes[0].token = 0n;
        p.sources[0].library = run === 9 ? 0n : 1n;
        Object.assign(p.tokens[0], {start: 1n, end: 8n, source: 0n});
        p.text = Array.from(Buffer.from(".ByteSet."), BigInt);
        if (run > 0 && run <= 7) p.text[run] ^= 1n;
        if (run === 10) args = [5n, 105n];
        if (run === 11) { args[1] = 115n; type.kind = 6n; type.element = TYPE_U8; }
        if (run === 12) { args[1] = 112n; type.element = TYPE_U8; }
        if (run === 13) {
          args[1] = 111n;
          type.flags = 0n;
          Object.assign(target, {kind: TY_ARRAY, array_kind: A_GROW, element: TYPE_U8, flags: 0n});
        }
        if (run === 14) target.declaration = 7n;
        if (run === 15) p.tokens[0].end = 10n;
      }
    }
    if (name === "opt_collect_name" && pick(4)) args[0] = BigInt(pick(model[1].nodes.length));
    ALIKE[name]?.(model, ...args, pick);
    if (decodeSymbols && (encoding || pick(4))) {
      // Draw valid frames and boundary codes as well as arbitrary links.
      const [{watch_fn_sym_base: bases, watch_fn_sym_count: counts}, p] = model;
      const enc = args[1], end = BigInt(p.symbols.length);
      const codes = [0n, end - 1n, end, -1n, -2n, -3n, -999999n, -1000000n, -1000001n, -1000002n];
      if (bases.length) bases[0] = 0n;
      if (counts.length) counts[0] = 2n;
      if (p.nodes.length && (encoding || pick(4))) {
        p.nodes[0].first = 0n;
        p.nodes.forEach((node, i) => { node.next = i + 1 < p.nodes.length ? BigInt(i + 1) : -1n; });
      }
      if (!encoding) for (let i = 0; i < enc.length; i++) enc[i] = codes[pick(codes.length)];
      const start = encoding ? 0n : BigInt(pick(2));
      const count = encoding?.[2] ?? BigInt(enc.length) - start + BigInt(!encoding && !pick(8));
      args = [0n, enc, start, count, 2n];
    }
    if (parameterUse && run < 3) {
      // Both sides of the signed increment and the first missing row.
      model[0]["batch.parameter_uses_len"] = [(1n << 63n) - 2n, (1n << 63n) - 1n, -1n][run];
    }
    if (capacity && run < 8) {
      const [, m, f, flags] = model;
      args ??= draw();
      // Overflow is relevant only on the branch that opens a block.
      m.ordinary_owners = BigInt(run & 1);
      flags.cg_wide = BigInt((run >> 1) & 1);
      f.record_events = BigInt(run >> 2);
      f.serial = (1n << 63n) - BigInt(1 + (run >> 1));
      args[0] = run === 2 ? 1n << 31n : 0n;
    }
    if ((cursorSlot || publishAt) && run < 3) {
      const [f, flags] = model;
      args ??= draw();
      args[0] = run === 2 ? 1n << 31n : 0n;
      flags.cg_dynamic_heap = f.record_events = 1n;
      if (cursorSlot) f.params = (1n << 31n) - BigInt(f.locals.length) - BigInt(run + 1);
      else {
        flags.cg_region_stats = 1n;
        f.serial = (1n << 63n) - BigInt(run + 2);
      }
    }
    // Force the last encodable slot, with a second recorded save just beyond it.
    if (saves === 2 && run === 0) {
      const [f, flags] = model;
      f.params = (1n << 31n) - 1n - BigInt(f.locals.length);
      f.record_events = flags.cg_dynamic_heap = 1n;
    }
    // Choose the size of a cached frame independently of the size of its type.
    const example = frameCaller && model[0].types.length && frames.shift();
    if (example) {
      const [size, , positive] = example;
      const memo = (query, bit) => (positive === query ? 2n : 1n) << bit;
      args ??= draw();
      args[0] = 0n;
      Object.assign(model[0].types[0], {
        kind: TY_TUPLE, first: -1n, size: 8n, length_storage: 0n,
        ...(positive === "self" ? {kind: TY_ARRAY, array_kind: A_GROW, element: 0n} : {}),
        cc_memo_id: 0n, cc_memo_flags: memo("image", 2n) | memo("relative", 10n) | 1n << 21n | memo("tail", 24n)
          | (positive === "self" ? 2n << 4n : 0n),
        cc_frame_size_cache: size,
      });
    }
    const frame = take(stack);
    assert(next < first + page && next < memory.length);
    if (stack) {
      // The scratch area ends exactly where the receipt lets it end.
      instance.exports.s.value = frame;
      if (!["restart", "hand_over", "inner_mark", "inner_place"].includes(name)) instance.exports.l.value = frame + stack;
    }
    if (anchor) {
      args ??= draw();
      // Exercise all six modes with each address width before the random draws.
      if (run < 12) {
        const [kind, width] = [[0n, 1n], [A_VAR, 2n], [0n, 4n], [0n, -65n], [A_LIMITED, 1n], [A_VAR, 0n]][run >> 1];
        Object.assign(model[0].types[0], {array_kind: kind, length_storage: width});
        model[2].cg_wide = BigInt(run & 1);
        args = [127n, 128n, 0n];
      } else if (pick(10)) args[2] = BigInt(pick(model[0].types.length));
    }
    const write = bytes => {
      for (const table of tables) table(bytes);
      for (const cells of places) for (const [type, pos, v] of cells()) store(bytes, type, pos, v);
    };
    write(memory);
    const expected = Buffer.from(memory);
    args ??= draw();
    if (baseHash && run < 6) args[0] = [-(1n << 63n), -2n, -1n, 0n, (1n << 63n) - 2n, (1n << 63n) - 1n][run];
    if (symbols && args[0] >= BigInt(ROOM)) args[0] = BigInt(ROOM - 1);
    if (name === "cg_vector_memory" && run < 18) {
      // Check both sides of each length boundary, including the sign bit.
      const next = 1n << (7n * BigInt(1 + (run >> 1)));
      const pair = [next - 1n, word64(next)];
      args = run & 1 ? pair.reverse() : pair;
    }
    if (name === "called" && model[0].rows.length && run % 4) {
      // Exercise both arms after a valid access. Keep the other draws
      // for out-of-bounds indices, including negative numbers.
      args[0] = BigInt(pick(model[0].rows.length));
      branches.add(model[0].open);
    }
    // The test buffers are short enough for all the recorded positions.
    // Keep checking the complete memory even if a slot is out of range.
    const firstSlot = saves && model[0].params + BigInt(model[0].locals.length);
    const outsideSlot = slots ? args.slice(0, slots).some(x => word(x) !== x) :
      saves && (word(firstSlot) !== firstSlot || (saves === 2 && word(firstSlot + 1n) !== firstSlot + 1n));
    if (linked) {
      // The machine can also write a self-link at the newly appended index
      // or wrap an overflowing count. Neither counts as a valid input here.
      const [c, {last, count}] = model;
      if (count < (1n << 63n) - 1n && last < BigInt(c[linked].length)) {
        links[last < 0n ? "first" : "previous"]++;
      }
    }
    // Keep checking wrapped answers and all memory even when the base
    // is a sentinel or the index of the next insertion could overflow.
    let outside = outsideSlot || abort && (model[0].abort_base < 0n ||
      model[0].abort_base + BigInt(model[0].abort_helpers.length) >= 1n << 63n);
    if (capacity) {
      const [, m, f] = model;
      outside ||= word(args[0]) !== args[0] || (!m.ordinary_owners && f.serial === (1n << 63n) - 1n);
    }
    if (cursorSlot || publishAt) {
      const [f, flags] = model;
      outside ||= args.some(x => word(x) !== x);
      if (cursorSlot) {
        const first = f.params + BigInt(f.locals.length);
        const last = first + flags.cg_dynamic_heap;
        outside ||= word(first) !== first || word(last) !== last;
      } else {
        const increments = flags.cg_region_stats ? 1n + flags.cg_dynamic_heap : 0n;
        outside ||= f.serial + increments >= 1n << 63n;
      }
    }
    if (anchor) outside ||= word(args[0]) !== args[0] || word(args[1]) !== args[1];
    if (parameterUse || baseHash) {
      const current = parameterUse ? model[0]["batch.parameter_uses_len"] : args[0];
      outside ||= current === (1n << 63n) - 1n;
    }
    // These conversions and the increment wrap in Wasm. Still compare
    // both tables, but don't count those calls as inside the contract.
    if (summary) outside ||= word(args[1]) !== args[1] || word(args[2]) !== args[2]
      || model[0].summary_slot_count === (1n << 63n) - 1n;
    if (span) {
      const diff = args[1] - args[0], slot = model[0].coro_state;
      if (word(slot) !== slot) outcomes.add("slot");
      if (word64(diff) !== diff) outcomes.add("overflow");
      outside ||= word(slot) !== slot || word64(diff) !== diff;
      if (!outside) outcomes.add(diff === 0n ? "equal" : "range");
    }
    if (serialWriter) {
      const increments = name === "cc_run_writer" ? 2n : channelTarget || args[1] > 0n ? 1n : 0n;
      outside ||= model[channelTarget ? 1 : 0].serial + increments >= 1n << 63n;
    }
    if (epochs) {
      const [{discovery, gcell_val_epoch, gcell_any_val_epoch}] = model;
      if (discovery) outcomes.add("discovery");
      else if (args[0] < 0n) outcomes.add("negative");
      else {
        // Only the active branch needs space. Keep the extreme indices on skipped calls.
        if (args[0] >= BigInt(ROOM)) args[0] = BigInt(ROOM - 1);
        outside ||= gcell_any_val_epoch === (1n << 63n) - 1n;
        const i = Number(args[0]);
        if (!outside) {
          outcomes.add(i < gcell_val_epoch.length ? "overwrite" : i === gcell_val_epoch.length ? "append" : "gap");
          if (i === ROOM - 1) outcomes.add("last");
        }
      }
    }
    if (!outside && scanning) {
      let match;
      if (lines) match = model[0].cg_ws_ext_lines.findIndex(row => row.tok === args[0]);
      else if (abort) match = model[0].abort_helpers.findIndex(row => row.address === args[0] && row.length === args[1]);
      else match = model[0].literal_uses.findIndex(row => row.symbol === args[0] && row.type_id === args[1]);
      search[match < 0 ? "appended" : match === 0 ? "first" : "later"]++;
    }
    if (name === "coro_path_pop") {
      const [saved] = args, n = BigInt(model[0].coro_path.length);
      pathCases.add(saved < 0n ? "negative" : saved > n ? "longer" : saved === n ? "same" : saved ? "prefix" : "empty");
    }
    const opCount = name === "wchk_note_op_fn" ? model[0].watch_chk_op_recs.length : undefined;
    const oldIds = name === "wchk_note_op_fn" ? model[0].watch_chk_op_by_sym.length : undefined;
    const oldMarks = name === "life_mark_root_read" ? model[0].root_read_act.length : undefined;
    const oldCells = name === "life_mark_cell_read" ? model[0].cell_read_act.length : undefined;
    const before = name === "life_set_contents" && {
      epoch: model[0].held_epoch, dirty: model[0].cls_self_dirty,
      published: model[0].dirty_groots.length, stamps: model[0].root_stamps.length,
    };
    if (name === "opt_collect_dep_val" || name === "opt_collect_name_owner") {
      const c = model.at(-1), [arg] = args;
      const owner = model[0].symbols?.[arg]?.owner;
      const oi = c.fn_to_idx?.[owner]?.value;
      const val = name === "opt_collect_dep_val" ? arg : owner !== c.cur_fn && oi >= 0n ? -1n - oi : undefined;
      if (val === undefined) outcomes.add("skip");
      else if (c.last_dep === val) outcomes.add("duplicate");
      else if (!c.slots.length) outcomes.add("append");
      else if (c.dep_used === BigInt(c.dep_edges.length)) outcomes.add("overflow");
      else if (c.dep_used >= 0n && c.dep_used < BigInt(c.dep_edges.length)) outcomes.add("store");
    }
    if (name === "cc_emit_simple_while_leaf") {
      const row = model[0].nodes[Number(args[0])];
      if (row?.kind === N_NAME) outcomes.add(row.symbol < 0n ? "negative symbol" : "symbol");
      else if (row) {
        outcomes.add(row.type_id < 0n ? "negative type" : "type");
        if (row.integer === -1n || row.integer === -(1n << 63n) || row.integer === 0n) outcomes.add(row.integer);
      }
    }
    const priorSerial = name === "cc_map_value" ? model[1].serial : undefined;
    // Check the full-proof entry separately from the other modeled paths.
    let flatEntry;
    if (boundedCaller) flatEntry = boundedPath(model[0].types, args[0]);
    if (referenceCaller) {
      const row = model[0].types[Number(args[0])];
      if (args[0] < 0n) flatEntry = "negative";
      else if (row && row.kind !== TY_REF) flatEntry = "other";
      else if (row && row.length_storage >= 0n) flatEntry = "stored";
      else if (row && (row.flags & TF_OPTIONAL)) flatEntry = "optional";
      else if (row) flatEntry = boundedPath(model[0].types, row.element);
    }
    if (flatCaller) {
      const row = model[0].types[Number(args[0])];
      if (row && args[0] >= 0n && args[0] < 2147483648n) {
        const flags = row.cc_memo_id === args[0] ? row.cc_memo_flags : 0n;
        const bits = flags >> 6n & 3n;
        if (bits) flatEntry = bits === 2n ? "cached true" : "cached false";
        else if (row.kind !== TY_STRUCT) flatEntry = "nonstruct miss";
        else if (emptyFields(model[0], row) && (flags & 3n) !== 2n) flatEntry = "terminal size";
      }
    }
    if (name === "check_nonnegative_set") {
      const n = BigInt(model[0].node_nonnegative.length);
      // Keep extreme skipped indices and overflow checks. A successful
      // growth must stay within the space reserved by this harness.
      if (args[1] !== -2n && args[0] >= BigInt(ROOM) && args[0] < 0xffffffffn) args[0] = BigInt(ROOM - 1);
      const [i, v] = args;
      if (i < 0n) outcomes.add("negative");
      else if (i < n) outcomes.add(v === -2n ? "clear" : "replace");
      else if (v === -2n) outcomes.add("skip");
      else if (i >= 0xffffffffn) outcomes.add("overflow");
      else outcomes.add(i === n ? "append" : "gap");
    }
    if (name === "check_push_function") {
      const [{checking_count: i, checking}] = model, length = BigInt(checking.length);
      if (0n <= i && i <= length) outcomes.add(i === length ? "append" : i ? "later" : "first");
    }
    let answer, fault = false;
    try {
      answer = name === "opt_collect_name" || name === "check_logical_capture" || name === "parse_defer_body"
        ? UPDATES[name](model, ...args, outcomes) : UPDATES[name](model, ...args);
    } catch (error) {
      if (example || flatEntry) throw error; // Each selected case must run through the oracle.
      // Omitted layouts and the width model's traversal limits say
      // nothing about Wasm. A dangling tuple link must still trap.
      if (widthCaller && error instanceof WidthLimit) { counts.unmodeled++; continue; }
      if (layoutCaller && error instanceof FrameLimit) { counts.unmodeled++; continue; }
      if ((summary || attaches || storage || decodeSymbols) && error instanceof ProbeCycle) { counts.cycles++; continue; }
      if (!(error instanceof Fault)) throw error;
      fault = true;
    }
    if (example) assert.equal(answer, example[1]);
    if (encoding) assert.equal(answer, encoding[1]);
    const passed = args.map((v, i) => lists.get(v) ?? (params[i] === 5 ? v : Number(params[i] === 2 ? BigInt.asIntN(8, v) : v))), given = bases.filter((_, i) => own[i] === null);
    // A record can stand behind other arguments.
    const all = wasm.parameters.filter(type => !/^(const )?module&$/.test(type))
      .map(type => /^(const )?([iu]\d+|bool)(\[:\])?$/.test(type) ? passed.shift() : given.shift());
    assert.equal(given.length + passed.length, 0, "every argument has its place");
    const invoke = () => call(...all);
    if (fault) {
      // Nothing is claimed about the code then.
      if (partial) { counts.faults++; continue; }
      assert.throws(invoke, /unreachable|unexpected import call/);
      counts.faults++;
      continue;
    }
    assert.equal(invoke(), answer, `${name}(${args})`);
    if (flatEntry) flatPaths.add(flatEntry);
    answers.add(answer);
    write(expected);
    expected.set(memory.subarray(frame, frame + stack), frame);
    assert.equal(Buffer.compare(memory, expected), 0, `${name}(${args}) left other memory`);
    if (widthCaller) {
      const zero = name === "cc_transfer_width" ? answer === 1n : model[1].serial === priorSerial;
      outcomes.add(zero ? "zero" : "nonzero");
      // A checked increment would overflow. Wasm must still match the wrapped result.
      outside ||= !zero && priorSerial === (1n << 63n) - 1n;
    }
    if (oldCells !== undefined) {
      const [l] = model, [cell] = args;
      if (l.cell_read_act.length > oldCells) {
        cellMarks.add(cell === 0n ? "zero" : "grow");
      } else if (l.cls_act > 0n && !l.cls_self_dirty && cell >= 0n && l.cells[cell].frame === l.island) {
        cellMarks.add("in place");
      }
    }
    if (oldMarks !== undefined && model[0].root_read_act.length > oldMarks) {
      const {roots, island} = model[0];
      const {frame, class_frame} = roots[Number(args[0])];
      if (frame !== class_frame) rootMarks.add(frame === island ? "frame" : "class_frame");
    }
    if (opCount !== undefined) {
      const [sym] = args;
      const {watch_chk_rec_active: active, watch_chk_op_recs: ops} = model[0];
      notes.add(!active ? "inactive" : sym < 0n ? "negative" : ops.length === opCount ? "duplicate" :
        sym < BigInt(oldIds) ? "vacant" : sym === BigInt(oldIds) ? "end" : "gap");
    }
    if (before) {
      const {held_epoch, cls_self_dirty, dirty_groots, root_stamps} = model[0];
      if (!before.dirty && cls_self_dirty) contentsPaths.add("observer");
      if (held_epoch === before.epoch) contentsPaths.add("unchanged");
      if (dirty_groots.length > before.published)
        contentsPaths.add(root_stamps.length > before.stamps ? "push and resize" : "push");
    }
    if (stack) assert.equal(instance.exports.s.value, frame);
    if (saves === 2 && outside && word(firstSlot) === firstSlot && model[0].record_events && model[1].cg_dynamic_heap) secondOnly++;
    if (outside) counts.outside++;
    else counts.returns++;
  }
  if (name === "cg_copy_frame_prefix") assert(counts.returns > 14000 && counts.unmodeled > 0 && counts.faults > 0);
  if (name === "cg_bundled_host_param") assert(counts.returns > 14500 && counts.faults > 0 && answers.size === 2);
  if (name === "called") assert(branches.size === 2 && counts.faults > 0, "missing branch or invalid index");
  if (parameterUse || baseHash) assert(counts.outside > 0 && counts.returns > 18000);
  if (symbols || name === "operation_variant_arm") assert.equal(counts.returns, 20000);
  if (attaches || storage || decodeSymbols) assert(counts.cycles > 0 && counts.faults > 0);
  if (imageCaller || tupleCaller) assert(counts.unmodeled > 0);
  if (summary) assert(counts.cycles > 0 && counts.outside > 0);
  const flowWriter = ["check_flow_set", "check_set_assigned", "check_set_narrowed", "check_logical_apply"].includes(name);
  if (boundedCaller || referenceCaller) {
    const paths = ["short circuit", "self yes", "self no", "self miss"];
    if (referenceCaller) paths.push("negative", "other", "stored", "optional");
    assert.deepEqual(flatPaths, new Set(paths));
  }
  if (flatCaller) {
    assert.deepEqual(flatPaths, new Set(["cached true", "cached false", "nonstruct miss", "terminal size"]));
  }
  if (anchor) assert(counts.outside > 0 && counts.returns >= 18000);
  const indexed = anchor || linked || imageCaller || tupleCaller || flatCaller || boundedCaller || referenceCaller || storage || flowWriter || name === "cc_stage_leave" ||
    attaches || summary || undo || parameterUse || name === "life_depth_note" ||
    name === "life_summary_seen" || name === "cg_region_call" || ["cg_length_load", "cg_length_store", "opt_watch_dependency",
                             "life_fp_map_clear", "cc_run_skip", "life_mark_cell_read",
                             "parse_refresh", "parse_next", "parse_accept", "parse_rewind"].includes(name);
  if (span) {
    assert.deepEqual(outcomes, new Set(["slot", "overflow", "range", "equal"]));
    assert(!counts.faults && counts.returns >= 18000);
  }
  if (epochs) assert.deepEqual(outcomes, new Set(["discovery", "negative", "overwrite", "append", "gap", "last"]));
  if (serialWriter || epochs) assert(counts.outside > 0 && !counts.faults && counts.returns >= 19000);
  if (indexed) assert(counts.faults > 0, `${name} never tried an invalid index`);
  if (linked) assert(links.first > 0 && links.previous > 0, `${name} missed a valid way to link the new row`);
  if (cursorSlot || publishAt || capacity) assert(counts.outside >= 2 && !counts.faults && counts.returns >= 19000);
  if (saves === 2) assert(secondOnly > 0, "missed a second save beyond the signed slot range");
  if (slots || saves) {
    assert(counts.outside > 0 && counts.returns >= (saves ? 19000 : 18000), `${name} missed a slot boundary`);
    assert.equal(counts.faults, 0);
  }
  if (scanning) {
    assert(Object.values(search).every(n => n > 0), "expected an append and both early and late matches");
  }
  if (abort) assert(counts.outside > 0 && counts.returns >= 13000 && !counts.faults, "expected both sides of the base bound");
  const total = ["lin_clear_empties", "lin_release_scope_claims",
                 "check_note_literal_use", "cg_ws_push_ext_line", "check_push_type_chain", "cg_value_array_adaptation",
                 "cg_canonical_address", "cg_vector_memory", "cc_field_index", "cc_is_packed"].includes(name);
  if (total) assert.equal(counts.faults, 0, `${name} should handle every generated input`);
  if (widthCaller) {
    assert.deepEqual(outcomes, new Set(["zero", "nonzero"]));
    assert(counts.unmodeled > 0 && counts.faults > 0);
  }
  if (frameCaller) {
    assert(!frames.length && counts.unmodeled > 0 && counts.faults > 0);
  }
  const least = partial || indexed || total || baseHash || frameCaller || widthCaller ? LEAST[name] ?? 19000 : 500;
  if (name === "cc_emit_simple_while_leaf") {
    assert.deepEqual(outcomes, new Set(["negative symbol", "symbol", "negative type", "type", -1n, -(1n << 63n), 0n]));
    assert(counts.returns > 6000 && counts.faults > 2000);
  }
  if (name === "check_nonnegative_set") {
    assert.deepEqual(outcomes, new Set(["negative", "clear", "replace", "skip", "overflow", "append", "gap"]));
    assert(counts.returns > 6000 && counts.faults > 1000);
  }
  if (name === "check_logical_capture") {
    assert.deepEqual(outcomes, new Set(["inactive", "already seen", "retain", "compact", "first", "link",
                                       "empty", "one", "several"]));
    assert(counts.returns > 14000 && counts.faults > 500);
  }
  if (name === "check_push_function") {
    assert.deepEqual(outcomes, new Set(["append", "first", "later"]));
    assert(counts.returns > 2000 && counts.faults > 2000);
  }
  if (name === "coro_path_pop") {
    assert.equal(pathCases.size, 5);
    assert.equal(counts.returns, 20000);
  }
  if (name === "wchk_note_op_fn") {
    assert.deepEqual(notes, new Set(["inactive", "negative", "duplicate", "vacant", "end", "gap"]));
    assert(counts.faults > 100 && counts.returns > 18000);
  }
  if (name === "life_mark_cell_read") {
    assert.deepEqual(cellMarks, new Set(["zero", "grow", "in place"]));
  }
  if (name === "life_mark_root_read") {
    assert.deepEqual(rootMarks, new Set(["frame", "class_frame"]), "each frame must independently trigger growth");
    assert(counts.returns > 15000 && counts.faults > 2000, "exercise both valid and out-of-range root indices");
  }
  if (name === "opt_collect_dep_val" || name === "opt_collect_name_owner") {
    assert.equal(outcomes.size, name === "opt_collect_dep_val" ? 4 : 5, [...outcomes].join(", "));
    assert(counts.faults > 0);
  }
  if (name === "parse_defer_body") {
    assert.equal(counts.returns, 20000);
    assert.deepEqual(outcomes, new Set(["lazy", "nested", "eof", "end", "last", "next", "skipped"]));
  }
  if (name === "opt_collect_name") {
    assert.equal(outcomes.size, 7, [...outcomes].join(", "));
    assert(counts.faults > 0);
  }
  assert(counts.returns >= least && answers.size > (signature.results.length ? 1 : 0), `${name} returned only ${counts.returns} times`);
  if (name === "life_set_contents") {
    assert.deepEqual(contentsPaths, new Set(["observer", "unchanged", "push and resize", "push"]));
    assert(counts.returns > 6000 && counts.faults > 6000, "exercise both valid and out-of-range root indices");
  }
  console.log(name, "matched", counts);
}
