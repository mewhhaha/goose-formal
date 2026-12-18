import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./ImageCallFrame.bend as A
import ./ImageTypeFrame.bend as F
import ./ImageCallStages.bend as H
import ./ImageTypeExpr.bend as E
import ./ImageTypeDispatch.bend as U
import ./SizePlan.bend as P
import ./ImageTypeRule.bend as X
import ./ImageTypeSource.bend as Y
import ./ImageTypeFields.bend as T
import ./ImageTypeCache.bend as K
import ./ImageRule.bend as I
import ./ImageCheck.bend as J
import ./CheckedImage.bend as B
import ./SizeCheckQuery.bend as W
import ./CheckedSize.bend as L
import ./SizeClass.bend as D
import ./SizeGraph.bend as M
import ./ImageGraph.bend as O
import ./Semantics.bend as S
import ./Refine.bend as R

import ./ImageCallGraph.bend as Graph
import ./LayoutSource.bend as Layout

def size(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
         +ok: {M.allowed(xs,ys,i) == True{} : Bool}) ->
  {A.size(S.Exact{},xs,ys,i,env,W.tree(1n+S.rows(ys),1n+S.rows(xs))) == D.result(S.Exact{},xs,ys,i) : S.Value}:
  +e = A.base(S.Exact{},xs,ys,i,env)
  +a = W.tree(1n+S.rows(ys),1n+S.rows(xs))
  %Equal.sym(Bool,M.allowed(xs,ys,i),True{},ok) :
    {S.choose(S.bit(_),G.execute(a,P.environment(xs,ys,i,e),S.Exact{}),S.Fault{}) == D.result(S.Exact{},xs,ys,i) : S.Value}
  L.size(xs,ys,i,e,ok)

# Initializers use modular arithmetic to determine traversal bounds.
# When exact classification succeeds, they read the very same rows.
def stable(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+a: G.Expr,
           ok: {M.allowed(xs,ys,i) == True{} : Bool},
           done: {G.execute(a,P.environment(xs,ys,i,A.base(S.Modulo{0n},xs,ys,i,env)),S.Exact{}) ==
             D.result(S.Exact{},xs,ys,i) : S.Value}) ->
  R.Refines(D.result(S.Exact{},xs,ys,i),A.size(S.Modulo{0n},xs,ys,i,env,a)):
  +m : S.Policy = S.Modulo{0n}
  +e = P.environment(xs,ys,i,A.base(m,xs,ys,i,env))
  %Equal.sym(Bool,M.allowed(xs,ys,i),True{},ok) :
    R.Refines(D.result(S.Exact{},xs,ys,i),S.choose(S.bit(_),G.execute(a,e,m),S.Fault{}))
  %done : R.Refines(_,G.execute(a,e,m))
  R.execute_simulation(a,e,0n)

def same(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+code: G.Expr,
         +ok: {M.allowed(xs,ys,i) == True{} : Bool},
         done: {G.execute(code,P.environment(xs,ys,i,A.base(S.Modulo{0n},xs,ys,i,env)),S.Exact{}) ==
           D.result(S.Exact{},xs,ys,i) : S.Value},
         a: {X.outside(i,ys) == False{} : Bool},b: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  R.Refines(U.goal(S.Exact{},xs,ys,i),H.budget(xs,ys,i,env,code)):
  +test = T.test(U.key(ys,i))
  +no = K.pair(xs,ys,Some{False{}})
  +v = D.result(S.Exact{},xs,ys,i)
  +w = A.size(S.Modulo{0n},xs,ys,i,env,code)
  %Equal.sym(S.Value,E.kind(ys,i),S.word(U.key(ys,i)),U.kind(ys,i,a,b)) :
    R.Refines(U.goal(S.Exact{},xs,ys,i),E.gate(P.input(xs,ys),_,w))
  R.choose(test,test,Y.grade(v),Y.grade(w),no,no,R.refl(test),
    Y.preserve(v,w,stable(xs,ys,i,env,code,ok,done)),R.refl(no))

def reached(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
            +zs: List<&2,List<&2,Nat>>,+size: {M.allowed(xs,ys,i) == True{} : Bool},
            a: {X.outside(i,ys) == False{} : Bool},b: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
            ok: {U.goal(S.Exact{},xs,ys,i) == K.pair(xs,zs,Some{True{}}) : S.Value}) ->
  {H.budget(xs,ys,i,env,W.tree(1n+S.rows(ys),1n+S.rows(xs))) == K.pair(xs,zs,Some{True{}}) : S.Value}:
  +code = W.tree(1n+S.rows(ys),1n+S.rows(xs))
  +scope = H.budget(xs,ys,i,env,code)
  +v = K.pair(xs,zs,Some{True{}})
  Equal.sym(S.Value,v,scope,(%ok : R.Refines(_,scope)
    same(xs,ys,i,env,code,size,L.size(xs,ys,i,A.base(S.Modulo{0n},xs,ys,i,env),size),a,b)))

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
            +ok: {O.allowed(xs,ys,i) == True{} : Bool}) ->
  {G.execute(J.marked(J.code(1n+S.rows(ys),1n+S.rows(xs))),Layout.frame(xs,ys,i,env),S.Exact{}) ==
    I.value(I.result(xs,ys,i)) : S.Value}:
  +e = Layout.frame(xs,ys,i,env)
  +a = J.code(1n+S.rows(ys),1n+S.rows(xs))
  %Equal.sym(Bool,O.allowed(xs,ys,i),True{},ok) :
    {S.choose(S.bit(_),G.execute(a,e,S.Exact{}),S.Fault{}) == I.value(I.result(xs,ys,i)) : S.Value}
  B.image(xs,ys,i,env,ok)

def search(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
           +size: {M.allowed(xs,ys,i) == True{} : Bool},good: {O.allowed(xs,ys,i) == True{} : Bool}) ->
  U.Search(S.Exact{},xs,ys,i,F.search(S.Exact{},i,A.base(S.Exact{},xs,ys,i,env),
    J.marked(H.width(H.budget(xs,ys,i,env,W.tree(1n+S.rows(ys),1n+S.rows(xs))))))):
  a => b => +zs => +ok =>
    +v = K.pair(xs,zs,Some{True{}})
    +base = A.base(S.Exact{},xs,ys,i,env)
    +r = P.input(xs,zs)
    %Equal.sym(S.Value,H.budget(xs,ys,i,env,W.tree(1n+S.rows(ys),1n+S.rows(xs))),v,reached(xs,ys,i,env,zs,size,a,b,ok)) :
      {F.search(S.Exact{},i,base,J.marked(H.width(_)),v,r) == I.value(I.result(xs,zs,i)) : S.Value}
    checked(xs,zs,i,G.Bind{N.type_owner(),r,G.Bind{N.type_pair(),v,base}},Graph.enabled(xs,ys,i,zs,size,good,ok))
