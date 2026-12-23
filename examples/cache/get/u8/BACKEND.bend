import Base
import ./ByteCursor.bend as B
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

def out(+x: Nat, +at: Nat, +ok: Bool) -> S.Value:
  S.Good{S.Pair{S.Pair{S.Word{x},S.Bit{ok}},S.Word{at}}}

# The first comparison is signed, as in the source. The index check
# compares the same word without a sign, before the byte load.
def machine(+v: Nat, +x: Nat, +end: Cmp, +order: Cmp) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(end)),Q.load(1n,order,out(x,S.sum(64n,v,1n),True{})),out(0n,v,False{}))

def source(+v: Nat, +end: Cmp, +read: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(end)),out(0n,v,False{}),
    S.bind(read,+x => S.apply(~S.pair,S.apply(~S.pair,x,S.bit(True{})),S.word(S.sum(64n,v,1n)))))

def agree(+v: Nat, +x: Nat, +end: Cmp, +order: Cmp) ->
  {machine(v,x,end,order) == source(v,end,S.choose(S.bit(Cmp.is_lt(order)),S.word(x),S.Fault{})) : S.Value}:
  match end order:
    case LT{} LT{}: {==}
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

def Target.execution(xs,pos,ptr,record,m):
  +xs = xs
  +v = S.bits64(pos)
  +n = S.count(xs)
  +x = W.byte(xs,v)
  +end = Z.compare(v,n)
  %Equal.sym(S.Value,B.loaded(xs,v),S.choose(S.bit(Nat.is_lt(v,n)),S.word(x),S.Fault{}),B.fetched(xs,v)) :
    {machine(v,x,end,Nat.cmp(v,n)) == source(v,end,_) : S.Value}
  agree(v,x,end,Nat.cmp(v,n))
