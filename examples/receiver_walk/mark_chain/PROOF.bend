import Base
import ./Capture.bend as C
import ./Edges.bend as B
import ./Goose.bend as G
import ./LAWS.bend as L
import ./MarkChain.bend as K
import ./MarkChainSource.bend as P
import ./Model.bend as Model
import ./Refine.bend as R
import ./Requires.bend as E
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.run(xs,ys,i) == G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  P.translation(xs,ys,i)

def L.effect(xs,ys,i):
  +xs = xs
  +ys = ys
  +i = i
  P.effect(xs,ys,i)

def L.revisit(xs,ys,k,w):
  +rows : List<&2,List<&2,Nat>> = [0n,0n] <> xs
  +types : List<&2,List<&2,Nat>> = [k,w] <> ys
  +done : S.Value = S.Good{K.answer(False{},rows,[k,1n] <> ys)}
  Equal.trans(S.Value,Model.run(rows,types,0n),K.result(rows,types,0n),done,P.effect(rows,types,0n),
    K.seen_twice(Nat.is_eq(w,1n),done))

def Safety.total(xs,ys,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  R.value_result(Model.run(xs,ys,i),
    %Equal.sym(S.Value,Model.run(xs,ys,i),K.result(xs,ys,i),P.effect(xs,ys,i)) : R.Defined(_)
    K.safe(xs,ys,i,ok))

# The entry condition holds for a chain of two unmarked rows whose
# last link is negative.
def chained(+x: Nat, sign: {Z.high(63n,x) == True{} : Bool}) ->
  (&xs:List<&2,List<&2,Nat>> -> (&ys:List<&2,List<&2,Nat>> -> (&i:Nat ->
    {G.eval(E.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}))):
  ([[3n,1n],[5n,x]],([[7n,0n],[9n,4n]],(0n,
    %Equal.sym(Bool,Z.high(63n,x),True{},sign) :
      {S.bit(Bool.or(Cmp.is_lt(Z.order(_,False{},x,0n)),Bool.and(Nat.is_lt(x,2n),
        Bool.and(Bool.not(S.seen([1n,0n],x)),False{})))) == S.bit(True{}) : S.Value}
    {==})))

def Safety.satisfiable():
  chained(Z.weight(63n),B.min_sign(63n))
