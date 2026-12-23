import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./UnwrapCalls.bend as H
import ./Capture.bend as C
import ./Requires.bend as R
import ./ArrayPath.bend as A
import ./ArrayPathSafety.bend as P

# The entry condition of opt_array_path_into in its own proof.
def condition(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {G.eval(R.entry(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}) == P.pathed(xs,ys,zs,fs,P.walked(xs,S.word(i))) : S.Value}:
  {==}

def total(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat,
          ok: P.Holds(G.eval(R.entry(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}))) -> P.Total(A.result(xs,ys,zs,fs,b,c,i)):
  P.total(xs,ys,zs,fs,b,c,i,Equal.trans(S.Value,P.pathed(xs,ys,zs,fs,P.walked(xs,S.word(i))),G.eval(R.entry(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}),S.bit(True{}),
    Equal.sym(S.Value,G.eval(R.entry(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}),P.pathed(xs,ys,zs,fs,P.walked(xs,S.word(i))),condition(xs,ys,zs,fs,a,b,c,i)),ok))

# A negative node satisfies the condition even with empty tables.
def stopped(+i: Nat, sign: {Z.compare(i,0n) == LT{} : Cmp}) -> {P.walked(Nil{},S.word(i)) == S.word(i) : S.Value}:
  %Equal.sym(Cmp,Z.compare(i,0n),LT{},sign) :
    {Bool.pick(S.Value,Cmp.is_lt(_),S.word(i),S.within(Nat.is_lt(i,0n),Bool.pick(S.Value,S.follows(H.gate(),i,S.row_at(Nil{},i)),S.Fault{},S.word(i)))) == S.word(i) : S.Value}
  {==}

def lower(sign: Cmp, rest: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),S.bit(True{}),rest)

def absent(+i: Nat, +sign: {Z.compare(i,0n) == LT{} : Cmp}) -> P.Holds(G.eval(R.entry(),C.inputs(Nil{},Nil{},Nil{},Nil{},0n,0n,False{},i),S.Exact{})):
  +t = S.word(i)
  +rest = S.choose(P.kinded(Nil{},t,17n),P.naming(Nil{},Nil{},Nil{},Nil{},0n,False{},P.col(Nil{},t,11n)),P.climbing(Nil{},Nil{},Nil{},P.col(Nil{},t,2n),P.col(Nil{},t,11n),P.col(Nil{},t,7n)))
  Equal.trans(S.Value,G.eval(R.entry(),C.inputs(Nil{},Nil{},Nil{},Nil{},0n,0n,False{},i),S.Exact{}),P.pathed(Nil{},Nil{},Nil{},Nil{},P.walked(Nil{},t)),S.bit(True{}),
    condition(Nil{},Nil{},Nil{},Nil{},0n,0n,False{},i),
    %Equal.sym(S.Value,P.walked(Nil{},t),t,stopped(i,sign)) : P.Holds(P.pathed(Nil{},Nil{},Nil{},Nil{},_))
    %Equal.sym(Cmp,Z.compare(i,0n),LT{},sign) : P.Holds(lower(_,rest))
    {==})

def satisfiable() -> (&i: Nat -> P.Holds(G.eval(R.entry(),C.inputs(Nil{},Nil{},Nil{},Nil{},0n,0n,False{},i),S.Exact{}))):
  +j = Z.weight(31n)
  (D.wide(j),absent(D.wide(j),D.negative(j,D.high(31n))))
