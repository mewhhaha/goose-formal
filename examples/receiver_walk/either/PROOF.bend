import Base
import ./Capture.bend as C
import ./Edges.bend as B
import ./Goose.bend as G
import ./LAWS.bend as L
import ./MarkTail.bend as K
import ./MarkTwice.bend as W
import ./Model.bend as Model
import ./Requires.bend as E
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {Model.run(xs,ys,i,j) == G.eval(C.tree(),C.inputs(xs,ys,i,j),S.Exact{}) : S.Value}:
  +result = K.value(xs,W.result(xs,ys,i,j))
  +goose = G.eval(C.tree(),C.inputs(xs,ys,i,j),S.Exact{})
  Equal.trans(S.Value,Model.run(xs,ys,i,j),result,goose,W.effect(xs,ys,i,j),Equal.sym(S.Value,goose,result,W.unchecked(S.Exact{},xs,ys,i,j)))

def L.effect(xs,ys,i,j):
  W.effect(xs,ys,i,j)

def L.second(x,sign,xs):
  +x = x
  +xs = xs
  +ys : List<&2,List<&2,Nat>> = [[x,0n],[0n,1n]]
  +done : S.Value = S.Good{S.Pair{S.Bit{True{}},K.owner(xs,[[x,2n],[0n,1n]])}}
  Equal.trans(S.Value,Model.run(xs,ys,1n,0n),K.value(xs,W.result(xs,ys,1n,0n)),done,W.effect(xs,ys,1n,0n),
    %Equal.sym(Bool,Z.high(63n,x),True{},sign) :
      {K.value(xs,K.round(True{},True{},K.Found{False{},ys},Cmp.is_lt(Z.order(_,False{},x,0n)),K.cached(True{},ys,0n),
        Nat.is_lt(x,S.rows(xs)),Cmp.is_lt(Z.compare(K.cell(xs,x,1n),0n)),K.Found{True{},ys},K.search(2n,xs,ys,K.cell(xs,x,1n)),0n)) == done : S.Value}
    {==})

def Safety.total(xs,ys,i,j,ok):
  +xs = xs
  +ys = ys
  +i = i
  +j = j
  %Equal.sym(S.Value,Model.run(xs,ys,i,j),K.value(xs,W.result(xs,ys,i,j)),W.effect(xs,ys,i,j)) :
    (&answer:S.Atom -> {_ == S.Good{answer} : S.Value})
  K.defined(W.result(xs,ys,i,j),xs,
    W.facts(K.Ok(W.result(xs,ys,i,j)),S.descending(ys,0n,0n,False{}),S.descending(xs,0n,1n,False{}),Nat.is_le(S.rows(ys),S.rows(xs)),
      Nat.is_lt(i,S.rows(ys)),Nat.is_lt(j,S.rows(ys)),ok,a => b => c => d => e => W.total(xs,ys,i,j,a,b,c,d,e)))

# One row with no tail in either table, asked about twice.
def alone(+x: Nat, sign: {Z.high(63n,x) == True{} : Bool}) ->
  (&xs:List<&2,List<&2,Nat>> -> (&ys:List<&2,List<&2,Nat>> -> (&i:Nat -> (&j:Nat ->
    {G.eval(E.entry(),C.inputs(xs,ys,i,j),S.Exact{}) == S.bit(True{}) : S.Value})))):
  ([[3n,x]],([[x,0n]],(0n,(0n,
    %Equal.sym(Bool,Z.high(63n,x),True{},sign) :
      {W.entry(Bool.and(Bool.or(Cmp.is_lt(Z.order(_,False{},x,0n)),Nat.is_lt(x,0n)),True{}),
        Bool.and(Bool.or(Cmp.is_lt(Z.order(_,False{},x,0n)),Nat.is_lt(x,0n)),True{}),True{},True{},True{}) == S.bit(True{}) : S.Value}
    {==}))))

def Safety.satisfiable():
  alone(Z.weight(63n),B.min_sign(63n))
