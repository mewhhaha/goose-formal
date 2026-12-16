import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Target.bend as Target

def read(+xs: List<&2,Nat>, +i: Nat) ->
  {S.choose(S.bit(Nat.is_ge(i,S.count(xs))),S.Fault{},
     S.choose(S.bit(Nat.is_lt(i,S.count(xs))),S.word(W.byte(xs,i)),S.Fault{})) ==
   S.within(Nat.is_lt(i,S.count(xs)),S.fetch(xs,i)) : S.Value}:
  match xs i:
    case Nil{} 0n: {==}
    case Nil{} 1n+j: {==}
    case h <> t 0n: {==}
    case h <> t 1n+j: read(t,j)

def branch(+xs: List<&2,Nat>, +i: Nat, +order: Cmp) ->
  {S.choose(S.bit(Cmp.is_lt(order)),S.choose(S.bit(Nat.is_ge(i,S.count(xs))),S.Fault{},
    S.choose(S.bit(Nat.is_lt(i,S.count(xs))),S.word(W.byte(xs,i)),S.Fault{})),S.word(0n)) ==
   S.choose(S.bit(Cmp.is_ge(order)),S.word(0n),S.within(Nat.is_lt(i,S.count(xs)),S.fetch(xs,i))) : S.Value}:
  match order:
    case LT{}: read(xs,i)
    case EQ{}: {==}
    case GT{}: {==}

def Target.execution(xs,at,end,off,rec,lex,ptr,h,m):
  +i = S.sum(64n,at,S.bits64(off))
  branch(xs,i,Z.compare(i,end))
