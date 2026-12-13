import Base
import ./Safety.bend as Safety
import ./Signed.bend as Z
import ./LAWS.bend as Laws
import ./Model.bend as Model

# Removing one byte from both the length and the offset preserves the
# remaining space. With a zero offset the subtraction is the identity.
def Laws.range_exact(len, at, size):
  match len at:
    case 0n 0n:
      {==}
    case 0n 1n+a:
      {==}
    case 1n+n 0n:
      {==}
    case 1n+n 1n+a:
      Laws.range_exact(n, a, size)

# Once the sign bit is set, the offset alone exceeds the length.
def negative_offset(
  len: Nat, w: Nat, low: Nat, size: Nat, valid: Z.Below(len, w)
) -> {Model.run(len, Nat.add(w, low), size) == Some{False{}} : Maybe<&2, Bool>}:
  match len w:
    case _ 0n:
      match valid:
    case 0n 1n+b:
      {==}
    case 1n+n 1n+b:
      negative_offset(n, b, low, size, valid)

def shorten(n: Nat, w: Nat, valid: Z.Below(1n+n, w)) -> Z.Below(n, w):
  match n w:
    case _ 0n:
      match valid:
    case 0n 1n+b:
      Unit{}
    case 1n+p 1n+b:
      shorten(p, b, valid)

def above(
  len: Nat, w: Nat, low: Nat, valid: Z.Below(len, w)
) -> {Some{Nat.is_le(Nat.add(w, low), len)} == Some{False{}} : Maybe<&2, Bool>}:
  match len w:
    case _ 0n:
      match valid:
    case 0n 1n+b:
      {==}
    case 1n+n 1n+b:
      above(n, b, low, valid)

# With a positive offset, remove one byte and preserve the sign weight.
# At offset zero, reduce the length and the sign weight together.
def negative_size(
  +len: Nat, +w: Nat, at: Nat, low: Nat, valid: Z.Below(len, w)
) -> {Model.run(len, at, Nat.add(w, low)) == Some{False{}} : Maybe<&2, Bool>}:
  match len w at:
    case _ 0n _:
      match valid:
    case 0n 1n+b 0n:
      {==}
    case 0n 1n+b 1n+a:
      {==}
    case 1n+n 1n+b 0n:
      above(n, b, low, valid)
    case 1n+n 1n+b 1n+a:
      negative_size(n, 1n+b, a, low, shorten(n, 1n+b, valid))

def Laws.signed_range(len, weight, at, size, valid):
  match at size:
    case Z.Nonnegative{a} Z.Nonnegative{s}:
      Laws.range_exact(len, a, s)
    case Z.Nonnegative{a} Z.Negative{s}:
      negative_size(len, weight, a, s, valid)
    case Z.Negative{a} s:
      negative_offset(len, weight, a, Z.unsigned(weight, s), valid)

def Safety.total(len, at, size):
  (Nat.is_le(Nat.add(at, size), len), Laws.range_exact(len, at, size))
