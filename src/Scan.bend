import Base
import ./Semantics.bend as S
import ./Bounds.bend as B
import ./Slices.bend as V
import ./Signed.bend as Z

# Independent specification. Discard the prefix preceding the field
# and count consecutive nonzero bytes, stopping at its declared width.
def skip(at: Nat, data: List<&2, Nat>) -> List<&2, Nat>:
  match at data:
    case 0n xs:
      xs
    case 1n+i Nil{}:
      []
    case 1n+i h <> t:
      skip(i, t)

def prefix(width: Nat, bytes: List<&2, Nat>) -> Nat:
  match width bytes:
    case 0n _:
      0n
    case 1n+n Nil{}:
      0n
    case 1n+n Con{0n, t}:
      0n
    case 1n+n Con{1n+h, t}:
      1n+prefix(n, t)

def length(data: List<&2, Nat>, at: Nat, width: Nat) -> Nat:
  prefix(width, skip(at, data))

def expected(+data: List<&2, Nat>, +at: Nat, +width: Nat) -> S.Atom:
  V.answer(data, at, length(data, at, width), V.fits(S.count(data), at, width))

def bounded(width: Nat, bytes: List<&2, Nat>) ->
  {Nat.is_le(prefix(width, bytes), width) == True{} : Bool}:
  match width bytes:
    case 0n _:
      {==}
    case 1n+n Nil{}:
      {==}
    case 1n+n Con{0n, t}:
      {==}
    case 1n+n Con{1n+h, t}:
      bounded(n, t)

def boundary(i: Nat) -> {Nat.is_lt(i, Nat.add(i, 0n)) == False{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      boundary(j)

def interior(i: Nat, n: Nat) -> {Nat.is_lt(i, Nat.add(i, 1n+n)) == True{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      interior(j, n)

def test(value: S.Value) -> S.Value:
  S.binary(S.Ne{}, S.Exact{}, value, S.word(0n))

# The guard is true only on an accessible byte. The continuation takes
# the bound on the smaller field as a premise, including at the last byte.
def step(data: List<&2, Nat>, position: Nat, +i: Nat, n: Nat, rest: S.Value,
         valid: B.Truth(V.fits(S.count(data), position, 1n+n)),
         ih: B.Truth(V.fits(S.count(data), 1n+position, n)) ->
           {rest == S.word(Nat.add(1n+i, length(data, 1n+position, n))) : S.Value}) ->
  {S.choose(test(S.fetch(data, position)), rest, S.word(i)) ==
    S.word(Nat.add(i, length(data, position, 1n+n))) : S.Value}:
  match data position:
    case Nil{} 0n:
      match valid:
    case Nil{} 1n+p:
      match valid:
    case Con{0n, t} 0n:
      %B.right_zero(i) : {S.word(_) == S.word(Nat.add(i, 0n)) : S.Value}
      {==}
    case Con{1n+h, t} 0n:
      +n = n
      +t = t
      %Equal.sym(Nat, Nat.add(i, 1n+prefix(n, t)), 1n+Nat.add(i, prefix(n, t)), B.right_succ(i, prefix(n, t))) :
        {rest == S.word(_) : S.Value}
      ih(valid)
    case h <> t 1n+p:
      step(t, p, i, n, rest, valid, ih)

def run(n: Nat, +width: Nat, data: List<&2, Nat>, at: Nat, i: Nat) -> S.Value:
  S.scan_steps(n, width, S.View{at, width, data}, S.Ne{}, 0n, i)

def guard(+ok: Bool, fetch: S.Value, rest: S.Value, i: Nat) -> S.Value:
  S.choose(S.choose(S.bit(ok), test(S.within(ok, fetch)), S.bit(False{})), rest, S.word(i))

# Invariant: i bytes have already been visited, n remain, and the
# absolute position is at + i. Each continuation consumes one byte.
def walk(n: Nat, +data: List<&2, Nat>, +at: Nat, +i: Nat,
         valid: B.Truth(V.fits(S.count(data), Nat.add(at, i), n))) ->
  {run(n, Nat.add(i, n), data, at, i) ==
    S.word(Nat.add(i, length(data, Nat.add(at, i), n))) : S.Value}:
  match n:
    case 0n:
      %Equal.sym(Bool, Nat.is_lt(i, Nat.add(i, 0n)), False{}, boundary(i)) :
        {guard(_, S.fetch(data, Nat.add(at, i)), S.Fault{}, i) == S.word(Nat.add(i, 0n)) : S.Value}
      %B.right_zero(i) : {S.word(_) == S.word(Nat.add(i, 0n)) : S.Value}
      {==}
    case 1n+w:
      +w = w
      +end = Nat.add(i, 1n+w)
      +pos = Nat.add(at, i)
      +result = S.word(Nat.add(i, length(data, pos, 1n+w)))
      %Equal.sym(Bool, Nat.is_lt(i, end), True{}, interior(i, w)) :
        {guard(_, S.fetch(data, pos), run(w, end, data, at, 1n+i), i) == result : S.Value}
      %Equal.sym(Nat, end, Nat.add(1n+i, w), B.right_succ(i, w)) :
        {S.choose(test(S.fetch(data, pos)), run(w, _, data, at, 1n+i), S.word(i)) == result : S.Value}
      step(data, pos, i, w, run(w, Nat.add(1n+i, w), data, at, 1n+i), valid,
        %B.right_succ(at, i) :
          (B.Truth(V.fits(S.count(data), _, w)) ->
            {run(w, Nat.add(1n+i, w), data, at, 1n+i) == S.word(Nat.add(1n+i, length(data, _, w))) : S.Value})
        next => walk(w, data, at, 1n+i, next))

def scanned(+data: List<&2, Nat>, +at: Nat, +width: Nat, valid: B.Truth(V.fits(S.count(data), at, width))) ->
  {run(width, width, data, at, 0n) == S.word(length(data, at, width)) : S.Value}:
  %B.right_zero(at) : {run(width, width, data, at, 0n) == S.word(length(data, _, width)) : S.Value}
  walk(width, data, at, 0n,
    %Equal.sym(Nat, Nat.add(at, 0n), at, B.right_zero(at)) : B.Truth(V.fits(S.count(data), _, width))
    valid)

def trim(field: S.Value, counter: S.Value) -> S.Value:
  S.bind(counter, +n => S.apply(~S.pair,
    S.apply(~S.subview, field, S.apply(~S.pair, S.word(0n), n)), S.bit(True{})))

def output(data: List<&2, Nat>, at: Nat, n: Nat, len_ok: Bool, lo_ok: Bool) -> S.Value:
  S.apply(~S.pair, S.within(len_ok, S.within(lo_ok, S.Good{S.View{at, n, data}})), S.bit(True{}))

def subtract_zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      {==}

def view(+data: List<&2, Nat>, +at: Nat, +width: Nat, +n: Nat, fits: {Nat.is_le(n, width) == True{} : Bool}) ->
  {trim(S.Good{S.View{at, width, data}}, S.word(n)) == S.Good{V.answer(data, at, n, True{})} : S.Value}:
  +goal : S.Value = S.Good{V.answer(data, at, n, True{})}
  %Equal.sym(Bool, Nat.is_le(n, width), True{}, fits) :
    {output(data, Nat.add(at, 0n), Nat.sub(n, 0n), _, Nat.is_le(0n, n)) == goal : S.Value}
  %Equal.sym(Bool, Nat.is_le(0n, n), True{}, V.empty(n)) :
    {output(data, Nat.add(at, 0n), Nat.sub(n, 0n), True{}, _) == goal : S.Value}
  %Equal.sym(Nat, Nat.add(at, 0n), at, B.right_zero(at)) :
    {output(data, _, Nat.sub(n, 0n), True{}, True{}) == goal : S.Value}
  %Equal.sym(Nat, Nat.sub(n, 0n), n, subtract_zero(n)) :
    {output(data, at, _, True{}, True{}) == goal : S.Value}
  {==}

def paths(+out: S.Value) -> S.Value:
  +field = S.first(out)
  +ok = S.second(out)
  S.seq(out, S.seq(field, S.seq(ok, S.choose(S.invert(ok), S.apply(~S.pair, field, S.bit(False{})),
    trim(field, S.scan(S.Ne{}, 0n, S.length(field), field))))))

def select(+data: List<&2, Nat>, +at: Nat, +width: Nat, ok: Bool,
           valid: {ok == V.fits(S.count(data), at, width) : Bool}) ->
  {paths(S.Good{V.answer(data, at, width, ok)}) == S.Good{V.answer(data, at, length(data, at, width), ok)} : S.Value}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +n = length(data, at, width)
      %Equal.sym(S.Value, run(width, width, data, at, 0n), S.word(n),
        scanned(data, at, width, %valid : B.Truth(_) Unit{})) :
        {trim(S.Good{S.View{at, width, data}}, _) == S.Good{V.answer(data, at, n, True{})} : S.Value}
      view(data, at, width, n, bounded(width, skip(at, data)))

def read(+data: List<&2, Nat>, +at: Nat, +width: Nat) ->
  {paths(V.paths(data, at, width)) == S.Good{expected(data, at, width)} : S.Value}:
  %Equal.sym(S.Value, V.paths(data, at, width), S.Good{V.expected(data, at, width)}, V.read(data, at, width)) :
    {paths(_) == S.Good{expected(data, at, width)} : S.Value}
  select(data, at, width, V.fits(S.count(data), at, width), {==})

def Enabled(v: S.Value) -> Type:
  match v:
    case S.Good{S.Bit{True{}}}:
      Unit
    case _:
      Empty

def impossible(eq: {S.bit(False{}) == S.bit(True{}) : S.Value}) -> Empty:
  %Equal.sym(S.Value, S.bit(False{}), S.bit(True{}), eq) : Enabled(_)
  Unit{}

def enter(i: Nat, size: Nat, test_result: S.Value,
          taken: {S.choose(S.bit(Nat.is_lt(i, size)), test_result, S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  B.Truth(Nat.is_le(1n+i, size)):
  match i size:
    case 0n 0n:
      impossible(taken)
    case 1n+j 0n:
      impossible(taken)
    case 0n 1n+0n:
      Unit{}
    case 0n 1n+1n+n:
      Unit{}
    case 1n+j 1n+n:
      enter(j, n, test_result, taken)

# An enabled increment is safe in signed arithmetic, independently of
# the byte being tested and of the choice of comparison.
law increment_fits:
  for +i: Nat
  for +size: Nat
  for data: S.Atom
  for op: S.Op
  for byte: Nat
  for sign: Nat
  for valid: Z.Below(size, sign)
  for taken: {S.scan_test(size, data, op, byte, i) == S.bit(True{}) : S.Value}
  Z.Below(1n+i, sign)

def increment_fits(i, size, data, op, byte, sign, valid, taken):
  cmp = S.binary(op, S.Exact{}, S.index(data, S.Word{i}), S.word(byte))
  B.le_below(1n+i, size, sign, enter(i, size, cmp, taken), valid)
