import Base
import ./Semantics.bend as S
import ./Bounds.bend as B
import ./Signed.bend as Z

def fits(len: Nat, at: Nat, size: Nat) -> Bool:
  Nat.is_le(Nat.add(at, size), len)

# Preserve the identity of the entire backing list, even on failure.
def answer(data: List<&2, Nat>, at: Nat, size: Nat, +ok: Bool) -> S.Atom:
  S.Pair{S.View{Bool.pick(Nat, ok, at, 0n), Bool.pick(Nat, ok, size, 0n), data}, S.Bit{ok}}

def expected(+data: List<&2, Nat>, +at: Nat, +size: Nat) -> S.Atom:
  answer(data, at, size, fits(S.count(data), at, size))

# range_ok compares the offset before subtracting it as a u64.
# If at > len, short-circuiting discards the wrapped difference.
def guard(+len: Nat, +at: Nat, size: Nat) -> S.Value:
  S.binary(S.And{}, S.Exact{}, S.bit(Nat.is_le(at, len)),
    S.binary(S.Le{}, S.Exact{}, S.word(size),
      S.binary(S.WrapSub{64n}, S.Exact{}, S.word(len), S.word(at))))

def range(len: Nat, at: Nat, size: Nat) ->
  {guard(len, at, size) == S.bit(fits(len, at, size)) : S.Value}:
  match len at:
    case 0n 0n:
      {==}
    case 0n 1n+i:
      {==}
    case 1n+l 0n:
      {==}
    case 1n+l 1n+i:
      range(l, i, size)

def cancel(at: Nat, size: Nat) -> {Nat.sub(Nat.add(at, size), at) == size : Nat}:
  match at size:
    case 0n 0n:
      {==}
    case 0n 1n+s:
      {==}
    case 1n+i n:
      cancel(i, n)

def ordered(at: Nat, size: Nat) -> {Nat.is_le(at, Nat.add(at, size)) == True{} : Bool}:
  match at size:
    case 0n 0n:
      {==}
    case 0n 1n+s:
      {==}
    case 1n+i n:
      ordered(i, n)

def empty(len: Nat) -> {Nat.is_le(0n, len) == True{} : Bool}:
  match len:
    case 0n:
      {==}
    case 1n+n:
      {==}

def select(+data: List<&2, Nat>, at: Nat, length: Nat, flag: S.Value,
           zero_ok: Bool, end_ok: Bool, start_ok: Bool) -> S.Value:
  S.choose(S.invert(flag),
    S.apply(~S.pair, S.within(zero_ok, S.Good{S.View{0n, 0n, data}}), S.bit(False{})),
    S.apply(~S.pair, S.within(end_ok, S.within(start_ok, S.Good{S.View{at, length, data}})), S.bit(True{})))

def paths(+data: List<&2, Nat>, +at: Nat, +size: Nat) -> S.Value:
  +len = S.count(data)
  select(data, at, Nat.sub(Nat.add(at, size), at), guard(len, at, size), Nat.is_le(0n, len),
    fits(len, at, size), Nat.is_le(at, Nat.add(at, size)))

def pick(data: List<&2, Nat>, at: Nat, size: Nat, ok: Bool) ->
  {select(data, at, size, S.bit(ok), True{}, ok, True{}) == S.Good{answer(data, at, size, ok)} : S.Value}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def read(+data: List<&2, Nat>, +at: Nat, +size: Nat) ->
  {paths(data, at, size) == S.Good{expected(data, at, size)} : S.Value}:
  +len = S.count(data)
  +ok = fits(len, at, size)
  +goal : S.Value = S.Good{expected(data, at, size)}
  %Equal.sym(Nat, Nat.sub(Nat.add(at, size), at), size, cancel(at, size)) :
    {select(data, at, _, guard(len, at, size), Nat.is_le(0n, len), ok, Nat.is_le(at, Nat.add(at, size))) == goal : S.Value}
  %Equal.sym(S.Value, guard(len, at, size), S.bit(ok), range(len, at, size)) :
    {select(data, at, size, _, Nat.is_le(0n, len), ok, Nat.is_le(at, Nat.add(at, size))) == goal : S.Value}
  %Equal.sym(Bool, Nat.is_le(0n, len), True{}, empty(len)) :
    {select(data, at, size, S.bit(ok), _, ok, Nat.is_le(at, Nat.add(at, size))) == goal : S.Value}
  %Equal.sym(Bool, Nat.is_le(at, Nat.add(at, size)), True{}, ordered(at, size)) :
    {select(data, at, size, S.bit(ok), True{}, ok, _) == goal : S.Value}
  pick(data, at, size, ok)

# Any sum used as a successful endpoint is in signed range. The
# addend lemmas in Bounds also bound both operands individually.
law endpoint_bound:
  for offset: Nat
  for +len: Nat
  for xs: List<&2, Nat>
  for +lo: Nat
  for +a: Nat
  for +b: Nat
  for sign: Nat
  for answer: S.Atom
  for valid: Z.Below(len, sign)
  for success: {S.subview(S.View{offset, len, xs}, S.Pair{S.Word{lo}, S.Word{Nat.add(a, b)}}) == S.Good{answer} : S.Value}
  Z.Below(Nat.add(a, b), sign)

def endpoint_bound(offset, len, xs, lo, a, b, sign, answer, valid, success):
  +hi = Nat.add(a, b)
  v = S.within(Nat.is_le(lo, hi), S.Good{S.View{Nat.add(offset, lo), Nat.sub(hi, lo), xs}})
  B.le_below(hi, len, sign, B.passed(Nat.is_le(hi, len), v, answer, success), valid)

def in_range(i: Nat, size: Nat, valid: Z.Below(i, size)) ->
  {Nat.is_lt(i, size) == True{} : Bool} & Z.Below(i, size):
  match i size:
    case 0n 0n:
      match valid:
    case 1n+j 0n:
      match valid:
    case 0n 1n+n:
      ({==}, valid)
    case 1n+j 1n+n:
      in_range(j, n, valid)

# An interior byte exists in the original list. Follow the offset, then
# the byte index, consuming the size only in the second part.
def locate(data: List<&2, Nat>, at: Nat, size: Nat, i: Nat,
           valid: B.Truth(fits(S.count(data), at, size)), inside: Z.Below(i, size)) ->
  (&byte:Nat -> {S.fetch(data, Nat.add(at, i)) == S.word(byte) : S.Value}):
  match data at size i:
    case _ _ 0n 0n:
      match inside:
    case _ _ 0n 1n+j:
      match inside:
    case Nil{} 0n 1n+n _:
      match valid:
    case Nil{} 1n+a 1n+n _:
      match valid:
    case h <> t 1n+a 1n+n j:
      locate(t, a, 1n+n, j, valid, inside)
    case h <> t 0n 1n+n 0n:
      (h, {==})
    case h <> t 0n 1n+n 1n+j:
      locate(t, 0n, n, j, valid, inside)

def accepted(data: List<&2, Nat>, at: Nat, size: Nat, ok: Bool, valid: B.Truth(ok)) ->
  {answer(data, at, size, ok) == S.Pair{S.View{at, size, data}, S.Bit{True{}}} : S.Atom} & B.Truth(ok):
  match ok:
    case False{}:
      match valid:
    case True{}:
      ({==}, valid)

# A field reader may return fewer bytes than it consumes. The entire
# field must fit before the cursor moves, even for an empty prefix.
def consumed(+data: List<&2, Nat>, +pos: Nat, width: Nat, n: Nat, +ok: Bool) -> S.Atom:
  next = Bool.pick(Nat, ok, Nat.add(pos, width), pos)
  S.Pair{answer(data, pos, n, ok), S.Pair{S.View{0n, S.count(data), data}, S.Word{next}}}

def consume(+cell: S.Value, size: S.Value, +out: S.Value) -> S.Value:
  +ok = S.second(out)
  +next = S.choose(ok, S.apply(~S.advance, cell, size), cell)
  S.seq(out, S.seq(S.first(out), S.seq(ok, S.seq(next,
    S.apply(~S.pair, S.apply(~S.pair, S.first(out), ok), next)))))

def commit(data: List<&2, Nat>, pos: Nat, size: Nat, +next: S.Value) -> S.Value:
  S.seq(next, S.apply(~S.pair, S.Good{answer(data, pos, size, True{})}, next))

def finish(+data: List<&2, Nat>, +pos: Nat, +size: Nat, +n: Nat, ok: Bool,
           valid: {ok == fits(S.count(data), pos, size) : Bool}) ->
  {consume(S.cursor(data, pos), S.word(size), S.Good{answer(data, pos, n, ok)}) ==
    S.Good{consumed(data, pos, size, n, ok)} : S.Value}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +goal : S.Value = S.Good{consumed(data, pos, size, n, True{})}
      %B.swap(pos, size) :
        {commit(data, pos, n, S.within(Nat.is_le(_, S.count(data)), S.cursor(data, _))) == goal : S.Value}
      %valid :
        {commit(data, pos, n, S.within(_, S.cursor(data, Nat.add(pos, size)))) == goal : S.Value}
      {==}
