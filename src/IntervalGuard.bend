import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D

# The entry condition of the search, once its set is read.
def flat(+e: Bool, +a: Bool, +c: Bool, +f: Bool) ->
  {S.binary(S.Or{},S.Exact{},S.bit(e),S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(a),S.bit(c)),S.bit(f))) ==
   S.bit(Bool.or(e,Bool.and(Bool.and(a,c),f))) : S.Value}:
  match e a c:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}

def joined(+b: Bool, +a: Nat, +c: Nat, +n: Nat) ->
  {S.choose(S.bit(b),S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.widen32(S.within(b,S.word(c))),S.word(0n)),
     S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.invert(S.binary(S.SignedLt32{},S.Exact{},S.within(b,S.word(a)),S.word(0n))),
       S.invert(S.binary(S.SignedLt32{},S.Exact{},S.within(b,S.word(c)),S.word(0n)))),
       S.binary(S.Le{},S.Exact{},S.apply(~S.endpoint,S.widen32(S.within(b,S.word(a))),S.widen32(S.within(b,S.word(c)))),S.word(n)))),S.bit(False{})) ==
   S.bit(Bool.and(b,Bool.or(Nat.is_eq(D.wide(c),0n),Bool.and(Bool.and(Bool.not(Cmp.is_lt(Z.compare32(a,0n))),Bool.not(Cmp.is_lt(Z.compare32(c,0n)))),
     Nat.is_le(Nat.add(D.wide(a),D.wide(c)),n))))) : S.Value}:
  match b:
    case False{}: {==}
    case True{}: flat(Nat.is_eq(D.wide(c),0n),Bool.not(Cmp.is_lt(Z.compare32(a,0n))),Bool.not(Cmp.is_lt(Z.compare32(c,0n))),Nat.is_le(Nat.add(D.wide(a),D.wide(c)),n))
