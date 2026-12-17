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
import ./AltSearch.bend as P

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.run(xs,ys,i) == S.predicate(G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}),P.start(xs,ys,i),P.source(xs,ys,i,S.Exact{})) :
    {Model.run(xs,ys,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def L.search(xs,ys,i):
  +xs = xs
  +ys = ys
  +i = i
  %P.agreement(xs,ys,i) : {Model.run(xs,ys,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,ys,i,allowed):
  P.total(xs,ys,i,allowed)

def witness(+j: Nat, sign: {Z.high(31n,j) == True{} : Bool}) ->
  (&xs:List<&2,List<&2,Nat>> -> &ys:List<&2,List<&2,Nat>> -> &i:Nat ->
    {G.eval(R.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}):
  ([[j]],Nil{},0n,D.empty(j,4n,D.negative(j,sign)))

def Safety.satisfiable():
  witness(Z.weight(31n),D.high(31n))
