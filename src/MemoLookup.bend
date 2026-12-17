import Base
import ./Bits.bend as B
import ./ByteClass.bend as D
import ./Memo.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z

# Predicate zero uses the low validity bit and the bit above it.
def stored(hit: Bool, value: Bool) -> S.Value:
  Bool.pick(S.Value,hit,S.word(Bool.pick(Nat,value,1n,0n)),S.boundary(True{},0n))

def unchanged(+negative: Bool,+old: Nat) ->
  {B.fill(negative,64n,0n,old) == old : Nat}:
  match negative:
    case True{}: {==}
    case False{}: {==}

def flags(+valid: Bool,+value: Bool) ->
  {M.decode(S.word(B.push(valid,B.push(value,0n)))) == stored(valid,value) : S.Value}:
  match valid value:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def cached(+miss: Bool, +old: Nat) ->
  {M.decode(S.word(Bool.pick(Nat,miss,0n,M.extract(old,0n)))) ==
   stored(Bool.and(Bool.not(miss),B.odd(old)),D.saved(old)) : S.Value}:
  match miss:
    case True{}: {==}
    case False{}:
      %Equal.sym(Nat,S.signed_shift(old,0n),old,unchanged(Z.high(63n,old),old)) :
        {M.decode(S.word(B.masked(64n,_,3n))) == stored(B.odd(old),D.saved(old)) : S.Value}
      flags(B.odd(old),D.saved(old))

def read(+old: Nat, +tag: Nat) ->
  {M.decode(M.read(S.word(old),S.word(tag),S.word(0n))) == stored(D.hit(old,tag),D.saved(old)) : S.Value}:
  +miss = Nat.is_ne(S.signed_shift(old,16n),tag)
  %Equal.sym(S.Value,M.read(S.word(old),S.word(tag),S.word(0n)),S.word(M.pair(old,tag,0n)),
    M.select(miss,M.extract(old,0n))) :
    {M.decode(_) == stored(D.hit(old,tag),D.saved(old)) : S.Value}
  cached(miss,old)
