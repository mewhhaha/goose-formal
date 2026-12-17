import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Requires.bend as R
import ./Cursor32.bend as D
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./ClassPath.bend as H
import ./ClassSearch.bend as P

def translation(+zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.run(zs,xs,ys,i) == S.predicate(G.eval(C.tree(),C.inputs(zs,xs,ys,i),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(zs,xs,ys,i),S.Exact{}),P.start(zs,xs,ys,i),P.source(zs,xs,ys,i,S.Exact{})) :
    {Model.run(zs,xs,ys,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def L.search(zs,xs,ys,i):
  +zs = zs
  +xs = xs
  +ys = ys
  +i = i
  %P.agreement(zs,xs,ys,i) : {Model.run(zs,xs,ys,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def Safety.total(zs,xs,ys,i,allowed):
  P.total(zs,xs,ys,i,allowed)

def witness(+j: Nat, sign: {Z.high(31n,j) == True{} : Bool}) ->
  (&zs:List<&2,List<&2,Nat>> -> &xs:List<&2,List<&2,Nat>> -> &ys:List<&2,List<&2,Nat>> -> &i:Nat ->
    {G.eval(R.entry(),C.inputs(zs,xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}):
  (Nil{},[[j]],Nil{},0n,H.empty(j,D.negative(j,sign)))

def Safety.satisfiable():
  witness(Z.weight(31n),D.high(31n))
