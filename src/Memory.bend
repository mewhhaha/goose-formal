import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

def append(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      ys
    case h <> t:
      h <> append(t, ys)

# The machine carries the originating slice through wrap_i64 and add.
# Compare the actual Load8 step with indexing the entire memory at
# count(prefix) + i, restricted to the borrowed subrange.
def address_code() -> W.Code:
  W.Step{W.Get{0n}, W.Step{W.Wrap64{},
    W.Step{W.Get{1n}, W.Step{W.Wrap64{},
      W.Step{W.Add32{}, W.Step{W.Load8{}, W.End{}}}}}}}

def load(base: Nat, +xs: List<&2, Nat>, i: Nat) -> S.Value:
  slice : W.Slot = W.Packed{base, S.count(xs), xs}
  W.run(address_code(), W.SetAt{1n, W.Long{i}, W.SetAt{0n, slice, W.BaseLocals{}}}, 0n)

def linear(+prefix: List<&2, Nat>, +xs: List<&2, Nat>, suffix: List<&2, Nat>, i: Nat) -> S.Value:
  S.index(S.View{S.count(prefix), S.count(xs), append(prefix, append(xs, suffix))}, S.Word{i})

def at_start(xs: List<&2, Nat>, suffix: List<&2, Nat>, i: Nat) ->
  {load(0n, xs, i) == linear([], xs, suffix, i) : S.Value}:
  match xs i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+n:
      {==}
    case h <> t 0n:
      {==}
    case h <> t 1n+n:
      at_start(t, suffix, n)

law absolute_load:
  for prefix: List<&2, Nat>
  for xs: List<&2, Nat>
  for suffix: List<&2, Nat>
  for i: Nat
  {load(S.count(prefix), xs, i) == linear(prefix, xs, suffix, i) : S.Value}

def absolute_load(prefix, xs, suffix, i):
  match prefix:
    case Nil{}:
      at_start(xs, suffix, i)
    case h <> t:
      absolute_load(t, xs, suffix, i)

def below_zero(n: Nat, p: Z.Below(n, 0n)) -> Empty:
  match n:
    case 0n:
      match p:
    case 1n+y:
      match p:

def inside(i: Nat, size: Nat, limit: Nat,
           valid: Z.Below(i, size), fits: Z.Below(size, 1n+limit)) -> Z.Below(i, limit):
  match i size limit:
    case _ 0n _:
      match valid:
    case _ 1n+n 0n:
      below_zero(n, fits)
    case 0n 1n+n 1n+k:
      Unit{}
    case 1n+j 1n+n 1n+k:
      inside(j, n, k, valid, fits)

# For Wasm32 take limit = 2^32. Even if the slice ends exactly at
# that limit, no address of a byte in the slice wraps at i32.add.
law no_address_wrap:
  for base: Nat
  for i: Nat
  for size: Nat
  for limit: Nat
  for valid: Z.Below(i, size)
  for fits: Z.Below(Nat.add(base, size), 1n+limit)
  Z.Below(Nat.add(base, i), limit)

def no_address_wrap(base, i, size, limit, valid, fits):
  match base limit:
    case 0n l:
      inside(i, size, l, valid, fits)
    case 1n+b 0n:
      below_zero(Nat.add(b, size), fits)
    case 1n+b 1n+l:
      no_address_wrap(b, i, size, l, valid, fits)

def Defined(v: S.Value) -> Type:
  match v:
    case S.Fault{}:
      Empty
    case S.Good{a}:
      Unit

def failure(v: S.Atom, eq: {S.Fault{} == S.Good{v} : S.Value}) -> Empty:
  %Equal.sym(S.Value, S.Fault{}, S.Good{v}, eq) : Defined(_)
  Unit{}

law load_in_bounds:
  for base: Nat
  for xs: List<&2, Nat>
  for i: Nat
  for v: S.Atom
  for ok: {load(base, xs, i) == S.Good{v} : S.Value}
  Z.Below(i, S.count(xs))

def load_in_bounds(base, xs, i, v, ok):
  match xs i:
    case Nil{} 0n:
      failure(v, ok)
    case Nil{} 1n+n:
      failure(v, ok)
    case h <> t 0n:
      Unit{}
    case h <> t 1n+n:
      load_in_bounds(base, t, n, v, ok)

law effective_address:
  for +base: Nat
  for +xs: List<&2, Nat>
  for +i: Nat
  for limit: Nat
  for v: S.Atom
  for fits: Z.Below(Nat.add(base, S.count(xs)), 1n+limit)
  for ok: {load(base, xs, i) == S.Good{v} : S.Value}
  Z.Below(Nat.add(base, i), limit)

def effective_address(base, xs, i, limit, v, fits, ok):
  no_address_wrap(base, i, S.count(xs), limit, load_in_bounds(base, xs, i, v, ok), fits)
