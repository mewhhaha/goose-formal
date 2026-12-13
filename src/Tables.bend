import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Memory.bend as M
import ./Wasm.bend as W
import ./Records.bend as R

def below(i: Nat, n: Nat, ok: A.Truth(Nat.is_lt(i,n))) -> Z.Below(i,n):
  match i n:
    case 0n 0n:
      match ok:
    case 1n+j 0n:
      match ok:
    case 0n 1n+m:
      Unit{}
    case 1n+j 1n+m:
      below(j,m,ok)

# Map the logical index test to an arithmetic bound even if the
# compiler used earlier branches to eliminate a runtime check.
law row_bound:
  for +xs: List<&2, List<&2, Nat>>
  for +i: Nat
  for key: Nat
  for v: S.Atom
  for success: {S.column(S.Table{xs}, S.Pair{S.Word{i}, S.Word{key}}) == S.Good{v} : S.Value}
  Z.Below(i,S.rows(xs))

def row_bound(xs, i, key, v, success):
  +xs = xs
  +i = i
  below(i, S.rows(xs), A.passed(Nat.is_lt(i, S.rows(xs)), S.word(S.cell(S.row_at(xs,i),key)), v, success))

def extra(i: Nat, n: Nat, rest: Nat, p: Z.Below(i,n)) -> Z.Below(i,Nat.add(n,rest)):
  match i n:
    case _ 0n:
      match p:
    case 0n 1n+y:
      Unit{}
    case 1n+x 1n+y:
      extra(x,y,rest,p)

def shift(width: Nat, i: Nat, n: Nat, p: Z.Below(i,n)) ->
  Z.Below(Nat.add(width,i), Nat.add(width,n)):
  match width:
    case 0n:
      p
    case 1n+w:
      shift(w,i,n,p)

def position(i: Nat, n: Nat, +stride: Nat, +byte: Nat, valid: Z.Below(i,n), field: Z.Below(byte,stride)) ->
  Z.Below(Nat.add(Nat.mul(i,stride),byte), Nat.mul(n,stride)):
  match i n:
    case _ 0n:
      match valid:
    case 0n 1n+y:
      extra(byte,stride,Nat.mul(y,stride),field)
    case 1n+x 1n+y:
      +x = x
      +y = y
      %Equal.sym(Nat, Nat.add(Nat.add(stride,Nat.mul(x,stride)),byte),
        Nat.add(stride,Nat.add(Nat.mul(x,stride),byte)), B.associate(stride,Nat.mul(x,stride),byte)) :
        Z.Below(_, Nat.mul(1n+y,stride))
      shift(stride, Nat.add(Nat.mul(x,stride),byte), Nat.mul(y,stride),
        position(x,y,stride,byte,valid,field))

# Instantiate limit with 2^32 and byte with any byte of the field,
# including its last one. The total allocation may end at 2^32.
law row_address:
  for +base: Nat
  for +i: Nat
  for n: Nat
  for +stride: Nat
  for +byte: Nat
  for limit: Nat
  for valid: Z.Below(i,n)
  for field: Z.Below(byte,stride)
  for fits: Z.Below(Nat.add(base,Nat.mul(n,stride)),1n+limit)
  Z.Below(Nat.add(Nat.add(base,Nat.mul(i,stride)),byte),limit)

def row_address(base, i, n, stride, byte, limit, valid, field, fits):
  +base = base
  +i = i
  +n = n
  +stride = stride
  +byte = byte
  %Equal.sym(Nat, Nat.add(Nat.add(base,Nat.mul(i,stride)),byte),
    Nat.add(base,Nat.add(Nat.mul(i,stride),byte)), B.associate(base,Nat.mul(i,stride),byte)) :
    Z.Below(_,limit)
  M.no_address_wrap(base,Nat.add(Nat.mul(i,stride),byte),Nat.mul(n,stride),limit,
    position(i,n,stride,byte,valid,field),fits)

# Associate each logical column with a concrete load. A prefix of other
# fields may come before it, and the rest of the layout is arbitrary.
type Prefix is Data:
  Start{}
  Earlier{offset: Nat, key: Nat, wide: Bool, rest: Prefix}

def Apart(prefix: Prefix, +at: Nat) -> Type:
  match prefix:
    case Start{}:
      Unit
    case Earlier{i, k, w, t}:
      {Nat.is_eq(i,at) == False{} : Bool} & Apart(t,at)

def columns(prefix: Prefix, at: Nat, key: Nat, wide: Bool, tail: W.Slot) -> W.Slot:
  match prefix:
    case Start{}:
      W.Column{at, key, wide, tail}
    case Earlier{i, k, w, t}:
      W.Column{i, k, w, columns(t, at, key, wide, tail)}

def value(wide: Bool, +n: Nat) -> W.Slot:
  Bool.pick(W.Slot, wide, W.Long{n}, W.Small{n})

def equal(+n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      equal(m)

def lookup(prefix: Prefix, +at: Nat, key: Nat, +wide: Bool, tail: W.Slot,
           +row: List<&2, Nat>, apart: Apart(prefix,at)) ->
  {W.field(W.project(columns(prefix,at,key,wide,tail), row), at) ==
    value(wide,S.cell(row,key)) : W.Slot}:
  match prefix:
    case Start{}:
      %Equal.sym(Bool, Nat.is_eq(at,at), True{}, equal(at)) :
        {Bool.pick(W.Slot, _, value(wide,S.cell(row,key)), W.field(W.project(tail,row),at)) ==
          value(wide,S.cell(row,key)) : W.Slot}
      {==}
    case Earlier{i,k,w,t}:
      (miss, more) = apart
      %Equal.sym(Bool, Nat.is_eq(i,at), False{}, miss) :
        {Bool.pick(W.Slot, _, value(w,S.cell(row,k)),
           W.field(W.project(columns(t,at,key,wide,tail),row), at)) ==
         value(wide,S.cell(row,key)) : W.Slot}
      lookup(t,at,key,wide,tail,row,more)

def width(wide: Bool) -> R.Width:
  match wide:
    case True{}:
      R.Word{}
    case False{}:
      R.Byte{}

# The representation premise concerns the bytes of a single declared
# column. The conclusion concerns the actual Wasm load in linear memory.
law column_load:
  for +earlier: Prefix
  for +row: List<&2, Nat>
  for +key: Nat
  for +wide: Bool
  for +columns_after: W.Slot
  for +prefix: List<&2, Nat>
  for +pad: List<&2, Nat>
  for +bytes: List<&2, Nat>
  for s: W.Stack
  for ls: W.Locals
  for state: W.State
  for m: Nat
  for apart: Apart(earlier,S.count(pad))
  for encoded: {value(wide,S.cell(row,key)) == R.read(width(wide),bytes) : W.Slot}
  {W.step(R.instruction(width(wide)),
    W.Push{W.Record{S.count(prefix), S.count(pad),
      W.project(columns(earlier,S.count(pad),key,wide,columns_after),row)},s},ls,state,m) ==
   W.load_field(R.read(width(wide),R.absolute(prefix,pad,bytes)), R.wide(width(wide)),
      ls,s,state) : W.Flow}

def column_load(earlier, row, key, wide, columns_after, prefix, pad, bytes, s, ls, state, m, apart, encoded):
  +earlier = earlier
  +row = row
  +key = key
  +wide = wide
  +columns_after = columns_after
  +pad = pad
  +bytes = bytes
  +at = S.count(pad)
  +fields = W.project(columns(earlier,at,key,wide,columns_after),row)
  R.linear_load(width(wide), prefix, pad, bytes, fields, s, ls, state, m,
    Equal.trans(W.Slot, W.field(fields,at), value(wide,S.cell(row,key)), R.read(width(wide),bytes),
      lookup(earlier,at,key,wide,columns_after,row,apart), encoded))

# Collect explicit unsigned checks separately in the main body and
# the helpers it calls. Inlining can move or eliminate a check.
def count_checks(code: W.Code, +calls: Bool) -> Nat:
  match code:
    case W.End{}:
      0n
    case W.Step{W.Ge64{}, rest}:
      Nat.add(Bool.pick(Nat,calls,0n,1n),count_checks(rest,calls))
    case W.Step{_, rest}:
      count_checks(rest,calls)
    case W.Call{_, _, body, rest}:
      Nat.add(Bool.pick(Nat,calls,count_checks(body,False{}),0n),count_checks(rest,calls))
    case W.Block{body, rest}:
      Nat.add(count_checks(body,calls),count_checks(rest,calls))
    case W.Loop{body, rest}:
      Nat.add(count_checks(body,calls),count_checks(rest,calls))
    case W.If32{yes, no, rest}:
      Nat.add(count_checks(yes,calls),Nat.add(count_checks(no,calls),count_checks(rest,calls)))
    case W.If64{yes, no, rest}:
      Nat.add(count_checks(yes,calls),Nat.add(count_checks(no,calls),count_checks(rest,calls)))
    case W.IfVoid{yes, rest}:
      Nat.add(count_checks(yes,calls),count_checks(rest,calls))

def checks(code: W.Code) -> Nat:
  count_checks(code,False{})

def helper_checks(code: W.Code) -> Nat:
  count_checks(code,True{})
