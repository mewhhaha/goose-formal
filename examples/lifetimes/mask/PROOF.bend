import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Narrowing.bend as N
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def selected(+zero: Bool, +all: Bool, +ordinary: Bool, +present: Bool) ->
  {S.predicate(S.choose(S.bit(zero),S.bit(False{}),
    S.choose(S.bit(all),S.bit(True{}),S.choose(S.bit(ordinary),S.bit(present),S.bit(False{}))))) ==
   Some{L.member(zero,all,ordinary,present)} : Maybe<&2,Bool>}:
  match zero all ordinary:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def safe(+small: Bool, +index: Nat, ok: T.Active(S.bit(small))) ->
  {S.within(small,S.word(index)) == S.word(index) : S.Value}:
  match small:
    case True{}:
      {==}
    case False{}:
      match ok:

def test(+mask: Nat, index: S.Value) -> S.Value:
  S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},
    S.apply(~S.shr_signed,S.word(mask),index),S.word(1n)),S.word(0n))

def L.membership(mask,index,ok):
  +mask = mask
  +index = index
  +zero = Nat.is_eq(mask,0n)
  +all = S.negative_equal(0n,mask)
  +ordinary = Cmp.is_lt(Z.compare(index,62n))
  small = Nat.is_lt(index,64n)
  valid = T.yes(G.eval(Requires.entry(),C.inputs(mask,index),S.Exact{}),ok)
  %Equal.sym(S.Value,S.apply(~S.narrow,S.word(6n),S.checked_signed(S.Exact{},6n,S.word(index))),
    S.word(index),Equal.trans(S.Value,S.apply(~S.narrow,S.word(6n),S.checked_signed(S.Exact{},6n,S.word(index))),
      S.within(Nat.is_lt(index,64n),S.word(index)),S.word(index),N.count(6n,index),safe(small,index,valid))) :
    {S.predicate(S.choose(S.bit(zero),S.bit(False{}),S.choose(S.bit(all),S.bit(True{}),
      S.choose(S.bit(ordinary),test(mask,_),S.bit(False{}))))) == Some{L.contains(mask,index)} : Maybe<&2,Bool>}
  selected(zero,all,ordinary,Nat.is_ne(B.masked(64n,S.signed_shift(mask,index),1n),0n))

def Safety.total(mask,index,ok):
  +mask = mask
  +index = index
  (L.contains(mask,index),L.membership(mask,index,ok))

def Safety.satisfiable():
  (0n,(0n,{==}))
