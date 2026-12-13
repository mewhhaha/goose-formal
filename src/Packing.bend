import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Slices.bend as V
import ./Bounds.bend as B
import ./Signed.bend as Z
import ./Memory.bend as M

# Factor the range check from any later use of the packed slice. A
# caller may commit a cursor update, return the view or keep reading it.
def guarded(+len: Nat, +at: Nat, size: Nat, m: Nat, hit: S.Value, +miss: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_le(at, len)),
    S.choose(S.bit(Nat.is_le(size, S.difference(m, len, at))), hit, miss), miss)

def guard(len: Nat, at: Nat, size: Nat, m: Nat, hit: S.Value, miss: S.Value) ->
  {guarded(len, at, size, m, hit, miss) == S.choose(S.bit(V.fits(len, at, size)), hit, miss) : S.Value}:
  match len at:
    case 0n 0n:
      {==}
    case 0n 1n+i:
      {==}
    case 1n+l 0n:
      {==}
    case 1n+l 1n+i:
      guard(l, i, size, m, hit, miss)

def cancel(m: Nat, at: Nat, size: Nat) ->
  {S.difference(m, Nat.add(at, size), at) == size : Nat}:
  match at size:
    case 0n 0n:
      {==}
    case 0n 1n+s:
      {==}
    case 1n+i n:
      cancel(m, i, n)

def opposite(a: Nat, b: Nat) -> {Nat.is_gt(a, b) == Bool.not(Nat.is_le(a, b)) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      opposite(x, y)

def greater(a: Nat, b: Nat) -> {W.greater(a, b) == Bool.not(Nat.is_le(a, b)) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+x y:
      opposite(1n+x, y)

def ordered(+at: Nat, +size: Nat) ->
  {W.greater(at, Nat.add(at, size)) == False{} : Bool}:
  %Equal.sym(Bool, W.greater(at, Nat.add(at, size)), Bool.not(Nat.is_le(at, Nat.add(at, size))),
    greater(at, Nat.add(at, size))) :
    {_ == False{} : Bool}
  %Equal.sym(Bool, Nat.is_le(at, Nat.add(at, size)), True{}, V.ordered(at, size)) :
    {Bool.not(_) == False{} : Bool}
  {==}

# The three checks on the true path are the exact-add condition, the
# backend's pair of unsigned comparisons and the final packed extent.
def checked(sum_ok: Bool, reversed: Bool, large: Bool, packed_ok: Bool, hit: S.Value) -> S.Value:
  S.choose(S.bit(sum_ok),
    S.choose(S.bit(Bool.or(reversed, large)), S.Fault{},
      S.choose(S.bit(packed_ok), hit, S.Fault{})), S.Fault{})

def decide(ok: Bool, hit: S.Value, miss: S.Value) ->
  {S.choose(S.bit(ok), checked(ok, False{}, Bool.not(ok), ok, hit), miss) ==
    S.choose(S.bit(ok), hit, miss) : S.Value}:
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}

def paths(+len: Nat, +at: Nat, +size: Nat, m: Nat, n: Nat, hit: S.Value, miss: S.Value) -> S.Value:
  +end = Nat.add(at, size)
  guarded(len, at, size, m, checked(Nat.is_le(end, len), W.greater(at, end), W.greater(end, len),
    V.fits(len, at, n), hit), S.choose(S.bit(Nat.is_le(0n, len)), miss, S.Fault{}))

def select(+len: Nat, +at: Nat, +size: Nat, +m: Nat, +hit: S.Value, +miss: S.Value) ->
  {paths(len, at, size, m, size, hit, miss) == S.choose(S.bit(V.fits(len, at, size)), hit, miss) : S.Value}:
  +end = Nat.add(at, size)
  +ok = Nat.is_le(end, len)
  +yes = checked(ok, W.greater(at, end), W.greater(end, len), ok, hit)
  +no = S.choose(S.bit(Nat.is_le(0n, len)), miss, S.Fault{})
  +goal = S.choose(S.bit(ok), hit, miss)
  %Equal.sym(S.Value, guarded(len, at, size, m, yes, no), S.choose(S.bit(ok), yes, no), guard(len, at, size, m, yes, no)) :
    {_ == goal : S.Value}
  %Equal.sym(Bool, Nat.is_le(0n, len), True{}, V.empty(len)) :
    {S.choose(S.bit(ok), yes, S.choose(S.bit(_), miss, S.Fault{})) == goal : S.Value}
  %Equal.sym(Bool, W.greater(at, end), False{}, ordered(at, size)) :
    {S.choose(S.bit(ok), checked(ok, _, W.greater(end, len), ok, hit), miss) == goal : S.Value}
  %Equal.sym(Bool, W.greater(end, len), Bool.not(ok), greater(end, len)) :
    {S.choose(S.bit(ok), checked(ok, False{}, _, ok, hit), miss) == goal : S.Value}
  decide(ok, hit, miss)

def packed(+len: Nat, +at: Nat, +size: Nat, +m: Nat, hit: Nat -> S.Value, miss: S.Value) ->
  {paths(len, at, size, m, S.difference(m, Nat.add(at, size), at),
    hit(S.difference(m, Nat.add(at, size), at)), miss) ==
    S.choose(S.bit(V.fits(len, at, size)), hit(size), miss) : S.Value}:
  %Equal.sym(Nat, S.difference(m, Nat.add(at, size), at), size, cancel(m, at, size)) :
    {paths(len, at, size, m, _, hit(_), miss) == S.choose(S.bit(V.fits(len, at, size)), hit(size), miss) : S.Value}
  select(len, at, size, m, hit(size), miss)

# Execute the actual address and packing operations. The two words being
# packed are a displacement from the immutable base and a byte count.
def assemble(base: Nat, +data: List<&2, Nat>, at: Nat, n: Nat) -> S.Value:
  buffer : W.Slot = W.Packed{base, S.count(data), data}
  args : W.Locals = W.SetAt{2n, W.Long{n}, W.SetAt{1n, W.Long{at}, W.SetAt{0n, buffer, W.BaseLocals{}}}}
  code : W.Code =
    W.Step{W.Get{0n}, W.Step{W.Wrap64{}, W.Step{W.Get{1n}, W.Step{W.Wrap64{},
      W.Step{W.Add32{}, W.Step{W.Extend32{}, W.Step{W.Get{2n}, W.Step{W.Count64{},
        W.Step{W.Shl64{}, W.Step{W.Or64{}, W.Step{W.True32{}, W.End{}}}}}}}}}}}}
  W.run(code, args, 0n)

def passed(ok: Bool, output: S.Value, v: S.Atom,
           success: {S.choose(S.bit(ok), output, S.Fault{}) == S.Good{v} : S.Value}) -> B.Truth(ok):
  match ok:
    case True{}:
      Unit{}
    case False{}:
      M.failure(v, success)

def prefix(base: Nat, +at: Nat, +n: Nat, len: Nat, +limit: Nat,
           valid: Z.Below(Nat.add(base, len), limit), inside: B.Truth(V.fits(len, at, n))) ->
  Z.Below(Nat.add(base, at), limit):
  match base limit:
    case 0n k:
      +k = k
      B.first_addend(at, n, k, B.le_below(Nat.add(at, n), len, k, inside, valid))
    case 1n+b 0n:
      match valid:
    case 1n+b 1n+k:
      prefix(b, at, n, len, k, valid, inside)

# At limit = 2^32, neither the low half (base + at) nor the high
# half (n) loses bits. Requiring a representable one-past pointer also
# handles a successful zero-length read at the end of the buffer.
law pointer_fits:
  for base: Nat
  for +data: List<&2, Nat>
  for +at: Nat
  for +n: Nat
  for limit: Nat
  for v: S.Atom
  for valid: Z.Below(Nat.add(base, S.count(data)), limit)
  for success: {assemble(base, data, at, n) == S.Good{v} : S.Value}
  Z.Below(Nat.add(base, at), limit)

def pointer_fits(base, data, at, n, limit, v, valid, success):
  result : S.Value = S.Good{S.Pair{S.View{at, n, data}, S.Bit{True{}}}}
  prefix(base, at, n, S.count(data), limit, valid,
    passed(V.fits(S.count(data), at, n), result, v, success))

law length_fits:
  for base: Nat
  for +data: List<&2, Nat>
  for +at: Nat
  for +n: Nat
  for +limit: Nat
  for v: S.Atom
  for valid: Z.Below(Nat.add(base, S.count(data)), limit)
  for success: {assemble(base, data, at, n) == S.Good{v} : S.Value}
  Z.Below(n, limit)

def length_fits(base, data, at, n, limit, v, valid, success):
  result : S.Value = S.Good{S.Pair{S.View{at, n, data}, S.Bit{True{}}}}
  yes = passed(V.fits(S.count(data), at, n), result, v, success)
  bound = B.second_addend(base, S.count(data), limit, valid)
  B.second_addend(at, n, limit, B.le_below(Nat.add(at, n), S.count(data), limit, yes, bound))
