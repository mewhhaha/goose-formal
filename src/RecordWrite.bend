import Base
import ./Semantics.bend as S
import ./Memory.bend as M
import ./Records.bend as R
import ./Wasm.bend as W
import ./Store.bend as T
import ./Finite.bend as F
import ./Write.bend as D

# A typed store has the same width and representation as the old field.
type Change is Data:
  Flags{old: Bool, new: Bool}
  Bytes{old: Nat, new: Nat}
  Words{old: Nat, new: Nat}
  Reset{old: Nat}

def before(change: Change) -> W.Slot:
  match change:
    case Flags{b, c}:
      W.Flag{b}
    case Bytes{x, y}:
      W.Small{x}
    case Reset{x}:
      W.Long{x}
    case Words{x, y}:
      W.Long{x}

def after(change: Change) -> W.Slot:
  match change:
    case Flags{b, c}:
      W.Flag{c}
    case Bytes{x, y}:
      W.Small{y}
    case Reset{x}:
      W.Limit{True{}, 0n}
    case Words{x, y}:
      W.Long{y}

def wide(change: Change) -> Bool:
  match change:
    case Reset{x}:
      True{}
    case Words{x, y}:
      True{}
    case _:
      False{}

def encode(slot: W.Slot) -> List<&2, Nat>:
  match slot:
    case W.Limit{True{}, 0n}:
      [255n,255n,255n,255n,255n,255n,255n,255n]
    case W.Long{x}:
      D.digits(D.Eight{}, x)
    case W.Small{x}:
      [x]
    case W.Flag{b}:
      [Bool.pick(Nat, b, 1n, 0n)]
    case _:
      []

# Independently replace a range of bytes in linear memory. Do not
# append if the store would go past the last byte.
def fill(payload: List<&2, Nat>, memory: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  match payload memory:
    case Nil{} rest:
      Some{rest}
    case x <> xs Nil{}:
      None{}
    case x <> xs h <> t:
      T.keep(x, fill(xs, t))

def write(at: Nat, payload: List<&2, Nat>, memory: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  match at memory:
    case 0n xs:
      fill(payload, xs)
    case 1n+n Nil{}:
      None{}
    case 1n+n h <> t:
      T.keep(h, write(n, payload, t))

def at_field(+c: Change, tail: List<&2, Nat>) ->
  {write(0n, encode(after(c)), M.append(encode(before(c)), tail)) ==
    Some{M.append(encode(after(c)), tail)} : Maybe<&2, List<&2, Nat>>}:
  match c:
    case Flags{b, d}:
      {==}
    case Bytes{x, y}:
      {==}
    case Words{x, y}:
      {==}
    case Reset{x}:
      {==}

def offset(start: List<&2, Nat>, i: Nat, data: List<&2, Nat>, old: List<&2, Nat>, new: List<&2, Nat>,
           ok: {write(i, data, old) == Some{new} : Maybe<&2, List<&2, Nat>>}) ->
  {write(Nat.add(S.count(start), i), data, M.append(start, old)) ==
    Some{M.append(start, new)} : Maybe<&2, List<&2, Nat>>}:
  match start:
    case Nil{}:
      ok
    case h <> t:
      %offset(t, i, data, old, new, ok) :
        {T.keep(h, write(Nat.add(S.count(t), i), data, M.append(t, old))) ==
         T.keep(h, _) : Maybe<&2, List<&2, Nat>>}
      {==}

# The projected fields preceding the target need not be adjacent. Their
# offsets come from the record layout. All fields after it are arbitrary.
type Prefix is Data:
  Start{}
  Earlier{offset: Nat, key: Nat, value: W.Slot, rest: Prefix}

def Apart(prefix: Prefix, +at: Nat) -> Type:
  match prefix:
    case Start{}:
      Unit
    case Earlier{i, k, v, t}:
      {Nat.is_eq(i, at) == False{} : Bool} & Apart(t, at)

def cells(prefix: Prefix, at: Nat, key: Nat, value: W.Slot, tail: W.Slot) -> W.Slot:
  match prefix:
    case Start{}:
      W.Entry{at, key, value, tail}
    case Earlier{i, k, v, t}:
      W.Entry{i, k, v, cells(t, at, key, value, tail)}

def keep(i: Nat, k: Nat, v: W.Slot, p: Prefix, at: Nat, key: Nat, value: W.Slot, tail: W.Slot) ->
  {W.keep_field(i, k, v, cells(p, at, key, value, tail)) ==
    cells(Earlier{i,k,v,p}, at, key, value, tail) : W.Slot}:
  match p:
    case Start{}:
      {==}
    case Earlier{a,b,c,t}:
      {==}

def hit(+at: Nat, key: Nat, +c: Change, tail: W.Slot) ->
  {W.replace_field(before(c), after(c), wide(c), at, key, tail) ==
    W.Entry{at, key, after(c), tail} : W.Slot}:
  match c:
    case Flags{b, d}:
      {==}
    case Bytes{x, y}:
      {==}
    case Words{x, y}:
      {==}
    case Reset{x}:
      {==}

def select(+flag: Bool, x: W.Slot, y: W.Slot, eq: {flag == False{} : Bool}) ->
  {Bool.pick(W.Slot, flag, x, y) == y : W.Slot}:
  %Equal.sym(Bool, flag, False{}, eq) : {Bool.pick(W.Slot, _, x, y) == y : W.Slot}
  {==}

def replace(+p: Prefix, +at: Nat, +key: Nat, +c: Change, +tail: W.Slot, apart: Apart(p, at)) ->
  {W.overwrite(cells(p, at, key, before(c), tail), at, after(c), wide(c)) ==
   cells(p, at, key, after(c), tail) : W.Slot}:
  match p:
    case Start{}:
      %Equal.sym(Bool, Nat.is_eq(at,at), True{}, T.same(at)) :
        {Bool.pick(W.Slot, _, W.replace_field(before(c), after(c), wide(c), at, key, tail),
          W.keep_field(at, key, before(c), W.overwrite(tail, at, after(c), wide(c)))) ==
          W.Entry{at, key, after(c), tail} : W.Slot}
      hit(at, key, c, tail)
    case Earlier{+i,+k,+v,+t}:
      (miss, more) = apart
      +rest = cells(t, at, key, before(c), tail)
      +updated = W.overwrite(rest, at, after(c), wide(c))
      +yes = W.replace_field(v, after(c), wide(c), i, k, rest)
      %Equal.sym(W.Slot, Bool.pick(W.Slot, Nat.is_eq(i,at), yes, W.keep_field(i,k,v,updated)),
          W.keep_field(i,k,v,updated),
          select(Nat.is_eq(i,at), yes, W.keep_field(i,k,v,updated), miss)) :
        {_ == cells(Earlier{i,k,v,t}, at, key, after(c), tail) : W.Slot}
      %Equal.sym(W.Slot, updated, cells(t, at, key, after(c), tail),
        replace(t, at, key, c, tail, more)) :
        {W.keep_field(i,k,v,_) == cells(Earlier{i,k,v,t}, at, key, after(c), tail) : W.Slot}
      keep(i,k,v,t,at,key,after(c),tail)

def state(p: Prefix, at: Nat, k: Nat, v: W.Slot, t: W.Slot, sp: W.Slot, ls: W.Locals, s: W.Stack) ->
  {W.stored(cells(p,at,k,v,t), sp, ls, s) == W.Run{ls, s, W.Editing{sp, cells(p,at,k,v,t)}} : W.Flow}:
  match p:
    case Start{}:
      {==}
    case Earlier{i,j,b,rest}:
      {==}

def store(+c: Change, +base: Nat, +at: Nat, original: W.Slot, +ls: W.Locals, +s: W.Stack,
          +sp: W.Slot, +fields: W.Slot, m: Nat) ->
  {W.step(Bool.pick(W.Instr, wide(c), W.Store64{}, W.StoreByte{}),
          W.Push{after(c), W.Push{W.Mutable{base, at, original}, s}}, ls, W.Editing{sp, fields}, m) ==
   W.stored(W.overwrite(fields, at, after(c), wide(c)), sp, ls, s) : W.Flow}:
  match c:
    case Flags{b, d}:
      {==}
    case Bytes{x, y}:
      {==}
    case Words{x, y}:
      {==}
    case Reset{x}:
      {==}

def linear(+prefix: List<&2, Nat>, +pad: List<&2, Nat>, v: W.Slot,
           rest: List<&2, Nat>) -> List<&2, Nat>:
  M.append(prefix, M.append(pad, M.append(encode(v), rest)))

# A single typed store changes exactly one projected cell and the
# corresponding range in flat memory. In particular earlier stores
# through another alias cannot be undone by stale pointer contents.
law linear_store:
  for +c: Change
  for +prefix: List<&2, Nat>
  for +pad: List<&2, Nat>
  for +rest: List<&2, Nat>
  for +earlier: Prefix
  for +key: Nat
  for +tail: W.Slot
  for original: W.Slot
  for +ls: W.Locals
  for +s: W.Stack
  for +sp: W.Slot
  for m: Nat
  for apart: Apart(earlier, S.count(pad))
  {W.step(Bool.pick(W.Instr, wide(c), W.Store64{}, W.StoreByte{}),
    W.Push{after(c), W.Push{W.Mutable{S.count(prefix), S.count(pad), original}, s}}, ls,
    W.Editing{sp, cells(earlier, S.count(pad), key, before(c), tail)}, m) ==
    W.Run{ls, s, W.Editing{sp, cells(earlier, S.count(pad), key, after(c), tail)}} : W.Flow} &
  {write(Nat.add(S.count(prefix), S.count(pad)), encode(after(c)), linear(prefix,pad,before(c),rest)) ==
   Some{linear(prefix,pad,after(c),rest)} : Maybe<&2, List<&2, Nat>>}

def map_store(+c: Change, +p: Prefix, +at: Nat, +k: Nat, +t: W.Slot, sp: W.Slot,
              ls: W.Locals, s: W.Stack, ok: Apart(p, at)) ->
  {W.stored(W.overwrite(cells(p,at,k,before(c),t), at, after(c), wide(c)), sp, ls, s) ==
   W.Run{ls, s, W.Editing{sp, cells(p,at,k,after(c),t)}} : W.Flow}:
  %Equal.sym(W.Slot, W.overwrite(cells(p,at,k,before(c),t), at, after(c), wide(c)),
    cells(p,at,k,after(c),t), replace(p,at,k,c,t,ok)) :
    {W.stored(_, sp, ls, s) == W.Run{ls, s, W.Editing{sp, cells(p,at,k,after(c),t)}} : W.Flow}
  state(p,at,k,after(c),t,sp,ls,s)

def padded(+pad: List<&2, Nat>, data: List<&2, Nat>, old: List<&2, Nat>, new: List<&2, Nat>,
           ok: {write(0n, data, old) == Some{new} : Maybe<&2, List<&2, Nat>>}) ->
  {write(S.count(pad), data, M.append(pad, old)) ==
    Some{M.append(pad, new)} : Maybe<&2, List<&2, Nat>>}:
  %Equal.sym(Nat, S.count(pad), Nat.add(S.count(pad), 0n), F.zero(S.count(pad))) :
    {write(_, data, M.append(pad, old)) == Some{M.append(pad, new)} : Maybe<&2, List<&2, Nat>>}
  offset(pad, 0n, data, old, new, ok)

def linear_store(c, prefix, pad, rest, earlier, key, tail, original, ls, s, sp, m, apart):
  +c = c
  +prefix = prefix
  +pad = pad
  +rest = rest
  +earlier = earlier
  +key = key
  +tail = tail
  +ls = ls
  +s = s
  +sp = sp
  +at = S.count(pad)
  +a = cells(earlier,at,key,before(c),tail)
  +b = cells(earlier,at,key,after(c),tail)
  +v = encode(after(c))
  +old = M.append(encode(before(c)), rest)
  +new = M.append(v, rest)
  (Equal.trans(W.Flow, W.step(Bool.pick(W.Instr, wide(c), W.Store64{}, W.StoreByte{}),
    W.Push{after(c), W.Push{W.Mutable{S.count(prefix), at, original}, s}}, ls,
    W.Editing{sp, a}, m), W.stored(W.overwrite(a, at, after(c), wide(c)), sp, ls, s),
    W.Run{ls, s, W.Editing{sp, b}},
    store(c, S.count(prefix), at, original, ls, s, sp, a, m),
    map_store(c, earlier, at, key, tail, sp, ls, s, apart)),
   offset(prefix, at, v, M.append(pad, old), M.append(pad, new),
     padded(pad, v, old, new, at_field(c,rest))))

def alias(+width: W.Width, base: Nat, at: Nat, initial: W.Slot, +fields: W.Slot, sp: W.Slot,
          ls: W.Locals, s: W.Stack, m: Nat) ->
  {W.step(R.instruction(width), W.Push{W.Mutable{base, at, initial}, s},
     ls, W.Editing{sp, fields}, m) ==
   W.step(R.instruction(width), W.Push{W.Record{base, at, fields}, s},
     ls, W.Editing{sp, fields}, m) : W.Flow}:
  match width:
    case W.Boolean{}:
      {==}
    case W.Byte{}:
      {==}
    case W.Halfword{}:
      {==}
    case W.Unsigned16{}:
      {==}
    case W.Dword{}:
      {==}
    case W.Word{}:
      {==}

# Even a pointer made before a call reads the current memory.
law current_load:
  for +width: W.Width
  for +prefix: List<&2, Nat>
  for +pad: List<&2, Nat>
  for +tail: List<&2, Nat>
  for initial: W.Slot
  for +fields: W.Slot
  for +sp: W.Slot
  for +s: W.Stack
  for +ls: W.Locals
  for m: Nat
  for stored: {W.field(fields, S.count(pad)) == R.read(width, tail) : W.Slot}
  {W.step(R.instruction(width), W.Push{W.Mutable{S.count(prefix), S.count(pad), initial}, s},
          ls, W.Editing{sp, fields}, m) ==
    W.read_field(R.read(width, R.absolute(prefix,pad,tail)), width,
                 ls, s, W.Editing{sp, fields}) : W.Flow}

def current_load(width, prefix, pad, tail, initial, fields, sp, s, ls, m, stored):
  +width = width
  +prefix = prefix
  +pad = pad
  +fields = fields
  +sp = sp
  +s = s
  +ls = ls
  +m = m
  +state : W.State = W.Editing{sp, fields}
  +base = S.count(prefix)
  +at = S.count(pad)
  Equal.trans(W.Flow,
    W.step(R.instruction(width), W.Push{W.Mutable{base, at, initial}, s}, ls, state, m),
    W.step(R.instruction(width), W.Push{W.Record{base, at, fields}, s}, ls, state, m),
    W.read_field(R.read(width, R.absolute(prefix,pad,tail)), width, ls, s, state),
    alias(width, base, at, initial, fields, sp, ls, s, m),
    R.linear_load(width, prefix, pad, tail, fields, s, ls, state, m, stored))
