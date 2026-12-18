import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Requires.bend as R
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./GuardedPath.bend as H
import ./ScalarImportSource.bend as N

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,ys,i) == S.predicate(G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}),N.entry(xs,ys,i),N.source(xs,ys,i,S.Exact{})) :
    {M.run(xs,ys,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def L.imports(xs,ys,i):
  +xs = xs
  +ys = ys
  +i = i
  %N.agreement(xs,ys,i) : {M.run(xs,ys,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,ys,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  %Equal.sym(S.Value,N.entry(xs,ys,i),L.result(xs,ys,i),N.agreement(xs,ys,i)) : H.Total(False{},_)
  N.total(Nat.is_lt(i,S.rows(xs)),xs,ys,D.value(xs,i,4n),ok)

def witness(+j: Nat, ok: {Z.compare(D.wide(j),0n) == LT{} : Cmp}) ->
  {N.valid(2n,[[0n,0n,0n,0n,j]],[],j) == True{} : Bool}:
  +xs : List<&2,List<&2,Nat>> = [[0n,0n,0n,0n,j]]
  +i = D.wide(j)
  %Equal.sym(Cmp,Z.compare(i,0n),LT{},ok) :
    {Bool.or(Cmp.is_lt(_),Bool.and(Nat.is_lt(i,1n),N.valid(1n,xs,[i],D.value(xs,i,6n)))) == True{} : Bool}
  {==}

def example(+j: Nat, sign: {Z.high(31n,j) == True{} : Bool}) ->
  (&xs:List<&2,List<&2,Nat>> -> &ys:List<&2,List<&2,Nat>> -> &i:Nat ->
    {G.eval(R.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}):
  +xs : List<&2,List<&2,Nat>> = [[0n,0n,0n,0n,j]]
  (xs,[],0n,%Equal.sym(Bool,N.valid(2n,xs,[],j),True{},witness(j,D.negative(j,sign))) :
    {S.bit(_) == S.bit(True{}) : S.Value} {==})

def Safety.satisfiable():
  example(Z.weight(31n),D.high(31n))
