import Base
import ./Semantics.bend as S
import ./Refine.bend as R
import ./Signed.bend as Z

def Truth(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def passed(ok: Bool, value: S.Value, answer: S.Atom,
           success: {S.within(ok, value) == S.Good{answer} : S.Value}) -> Truth(ok):
  match ok:
    case True{}:
      Unit{}
    case False{}:
      %Equal.sym(S.Value, S.Fault{}, S.Good{answer}, success) : R.Defined(_)
      Unit{}

def le_below(n: Nat, size: Nat, sign: Nat,
             in_bounds: Truth(Nat.is_le(n, size)), valid: Z.Below(size, sign)) -> Z.Below(n, sign):
  match n size sign:
    case _ 0n 0n:
      match valid:
    case _ 1n+y 0n:
      match valid:
    case 0n _ 1n+w:
      Unit{}
    case 1n+x 0n 1n+w:
      match in_bounds:
    case 1n+x 1n+y 1n+w:
      le_below(x, y, w, in_bounds, valid)

def weaken(n: Nat, k: Nat, h: Z.Below(n, k)) -> Z.Below(n, 1n+k):
  match n k:
    case 0n _:
      Unit{}
    case 1n+p 0n:
      match h:
    case 1n+p 1n+w:
      weaken(p, w, h)

# Both addends fit whenever the sum fits. For i64 bit patterns this
# rules out either input having a set sign bit on a successful update.
law first_addend:
  for a: Nat
  for b: Nat
  for sign: Nat
  for small: Z.Below(Nat.add(a, b), sign)
  Z.Below(a, sign)

def first_addend(a, b, sign, small):
  match a b sign:
    case 0n 0n 0n:
      match small:
    case 0n 1n+y 0n:
      match small:
    case 0n _ 1n+w:
      Unit{}
    case 1n+x y 0n:
      match small:
    case 1n+x y 1n+w:
      first_addend(x, y, w, small)

law second_addend:
  for a: Nat
  for +b: Nat
  for +sign: Nat
  for small: Z.Below(Nat.add(a, b), sign)
  Z.Below(b, sign)

def second_addend(a, b, sign, small):
  match a sign:
    case 0n s:
      small
    case 1n+x 0n:
      match small:
    case 1n+x 1n+w:
      weaken(b, w, second_addend(x, b, w, small))

law advance_bound:
  for offset: Nat
  for +size: Nat
  for xs: List<&2, Nat>
  for +pos: Nat
  for +amount: Nat
  for sign: Nat
  for v: S.Atom
  for legal: Z.Below(size, sign)
  for success: {S.advance(S.Pair{S.View{offset, size, xs}, S.Word{pos}}, S.Word{amount}) == S.Good{v} : S.Value}
  Z.Below(Nat.add(amount, pos), sign)

def advance_bound(offset, size, xs, pos, amount, sign, v, legal, success):
  +sum = Nat.add(amount, pos)
  next : S.Value = S.Good{S.Pair{S.View{offset, size, xs}, S.Word{sum}}}
  le_below(sum, size, sign, passed(Nat.is_le(sum, size), next, v, success), legal)

def right_zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      %right_zero(i) : {1n+Nat.add(i, 0n) == 1n+_ : Nat}
      {==}

def right_succ(a: Nat, b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+i:
      %right_succ(i, b) : {1n+Nat.add(i, 1n+b) == 1n+_ : Nat}
      {==}

def swap(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, right_zero(b))
    case 1n+i:
      +i = i
      %Equal.sym(Nat, Nat.add(b, 1n+i), 1n+Nat.add(b, i), right_succ(b, i)) :
        {Nat.add(1n+i, b) == _ : Nat}
      %swap(i, b) : {1n+Nat.add(i, b) == 1n+_ : Nat}
      {==}
