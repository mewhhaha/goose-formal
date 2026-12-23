import Base
import ./LAWS.bend as L
import ./PROOF.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

def loaded(xs: List<&2,Nat>, i: Nat) -> {W.byte(xs,i) == L.byte(xs,i) : Nat}:
  match xs i:
    case Nil{} 0n: {==}
    case Nil{} 1n+j: {==}
    case x <> rest 0n: {==}
    case x <> rest 1n+j: loaded(rest,j)

def guarded(low: Bool, below: Bool, order: Cmp, b: Nat) -> S.Value:
  S.choose(S.bit(low),S.bit(True{}),S.choose(S.bit(below),
    S.choose(S.bit(Cmp.is_lt(order)),S.bit(Nat.is_ne(b,0n)),S.Fault{}),S.bit(False{})))

# The bounds check calls the fault handler outside the array.
def agrees(+low: Bool, +below: Bool, +order: Cmp, +b: Nat, +m: Nat) ->
  {guarded(low,below,order,b) ==
   S.choose(S.bit(low),S.bit(True{}),S.choose(S.bit(below),
     S.binary(S.Ne{},S.Modulo{m},S.within(Cmp.is_lt(order),S.word(b)),S.word(0n)),S.bit(False{}))) : S.Value}:
  match low below order:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} LT{}: {==}
    case False{} True{} EQ{}: {==}
    case False{} True{} GT{}: {==}

def Target.execution(xs,i,record,data,m):
  +xs = xs
  +i = i
  +m = m
  +n = S.count(xs)
  +low = Cmp.is_le(Z.compare(i,0n))
  +below = Cmp.is_lt(Z.compare(i,n))
  +order = Nat.cmp(i,n)
  %Equal.sym(Nat,W.byte(xs,i),L.byte(xs,i),loaded(xs,i)) :
    {guarded(low,below,order,_) == S.choose(S.bit(low),S.bit(True{}),S.choose(S.bit(below),
      S.binary(S.Ne{},S.Modulo{m},S.within(Cmp.is_lt(order),S.fetch(xs,i)),S.word(0n)),S.bit(False{}))) : S.Value}
  %Equal.sym(S.Value,S.within(Nat.is_lt(i,n),S.fetch(xs,i)),S.within(Nat.is_lt(i,n),S.word(L.byte(xs,i))),P.fetched(xs,i)) :
    {guarded(low,below,order,L.byte(xs,i)) == S.choose(S.bit(low),S.bit(True{}),S.choose(S.bit(below),
      S.binary(S.Ne{},S.Modulo{m},_,S.word(0n)),S.bit(False{}))) : S.Value}
  agrees(low,below,order,L.byte(xs,i),m)
