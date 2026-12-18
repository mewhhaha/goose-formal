import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./ImageCallFrame.bend as A
import ./ImageTypeFrame.bend as F
import ./ImageCallStages.bend as H
import ./ImageCallCapture.bend as C
import ./ImageTypeExpr.bend as E
import ./ImageTypeDispatch.bend as U
import ./SizePlan.bend as P
import ./ImageTypeRule.bend as X
import ./ImageTypeSource.bend as Y
import ./ImageTypeTotal.bend as V
import ./ImageTypeCache.bend as K
import ./ImageCheck.bend as J
import ./SizeCheckQuery.bend as W
import ./SizeTotal.bend as Q
import ./SizeClass.bend as D
import ./SizeGraph.bend as M
import ./ImageGraph.bend as O
import ./Semantics.bend as S

import ./ImageCallDispatch.bend as Check
import ./ImageCallSearch.bend as Child
import ./SizeBounds.bend as Bounds

def tail(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,size: S.Value,search: E.Search()) -> S.Value:
  A.select(i,P.input(xs,ys),A.read(S.Exact{},ys,i),E.kind(ys,i),E.array(ys,i),size,search)

def branch(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+size: S.Value,search: E.Search(),
           first: @layout: {M.allowed(xs,ys,i) == True{} : Bool} -> {size == D.result(S.Exact{},xs,ys,i) : S.Value},
           next: @layout: {M.allowed(xs,ys,i) == True{} : Bool} -> @image: {O.allowed(xs,ys,i) == True{} : Bool} ->
             U.Search(S.Exact{},xs,ys,i,search),
           b: Bool,
          +out: {X.outside(i,ys) == b : Bool},ok: {V.allowed(xs,ys,i) == True{} : Bool}) ->
  {S.choose(S.bit(b),K.pair(xs,ys,Some{False{}}),tail(xs,ys,i,size,search)) == X.result(S.Exact{},xs,ys,i) : S.Value}:
  match b:
    case True{}:
      %Equal.sym(X.Reply,X.run(S.Exact{},xs,ys,i),X.Flagged{False{},ys},V.skip(S.Exact{},xs,ys,i,out)) :
        {K.pair(xs,ys,Some{False{}}) == X.value(xs,_) : S.Value}
      {==}
    case False{}:
      +p : S.Policy = S.Exact{}
      +target = X.result(p,xs,ys,i)
      +both = V.valid(xs,ys,i,out,ok)
      +layout = Q.left(M.allowed(xs,ys,i),O.allowed(xs,ys,i),both)
      +image = Q.right(M.allowed(xs,ys,i),O.allowed(xs,ys,i),both)
      +ready = V.ready(xs,ys,i,out,layout)
      +s = V.fields(xs,ys)
      %Equal.sym(S.Value,size,D.result(p,xs,ys,i),first(layout)) :
        {tail(xs,ys,i,_,search) == target : S.Value}
      Check.dispatch(xs,ys,i,search,out,
        Bounds.inside(s,xs,ys,i,ready),Bounds.narrow(s,xs,ys,i,ready),next(layout,image))

def normal(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+size: S.Value,search: E.Search(),
           first: @layout: {M.allowed(xs,ys,i) == True{} : Bool} -> {size == D.result(S.Exact{},xs,ys,i) : S.Value},
           next: @layout: {M.allowed(xs,ys,i) == True{} : Bool} -> @image: {O.allowed(xs,ys,i) == True{} : Bool} ->
             U.Search(S.Exact{},xs,ys,i,search),
           ok: {V.allowed(xs,ys,i) == True{} : Bool}) ->
  {A.run(xs,ys,i,size,search) == X.result(S.Exact{},xs,ys,i) : S.Value}:
  +target = X.result(S.Exact{},xs,ys,i)
  %Equal.sym(S.Value,E.guard(i,ys),S.bit(X.outside(i,ys)),K.guard(i,ys)) :
    {S.choose(_,K.pair(xs,ys,Some{False{}}),tail(xs,ys,i,size,search)) == target : S.Value}
  branch(xs,ys,i,size,search,first,next,X.outside(i,ys),{==},ok)

def cases(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
          ok: {V.allowed(xs,ys,i) == True{} : Bool}) ->
  {A.run(xs,ys,i,A.size(S.Exact{},xs,ys,i,env,W.tree(1n+S.rows(ys),1n+S.rows(xs))),
      F.search(S.Exact{},i,A.base(S.Exact{},xs,ys,i,env),J.marked(H.width(H.budget(xs,ys,i,env,W.tree(1n+S.rows(ys),1n+S.rows(xs))))))) == X.result(S.Exact{},xs,ys,i) : S.Value}:
  +p : S.Policy = S.Exact{}
  +a = W.tree(1n+S.rows(ys),1n+S.rows(xs))
  +scope = H.budget(xs,ys,i,env,a)
  +base = A.base(p,xs,ys,i,env)
  +size = A.size(p,xs,ys,i,env,a)
  normal(xs,ys,i,size,F.search(p,i,base,J.marked(H.width(scope))),
    a => Child.size(xs,ys,i,env,a),a => b => Child.search(xs,ys,i,env,a,b),ok)

def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
          ok: {V.allowed(xs,ys,i) == True{} : Bool}) ->
  {G.eval(A.program(),F.input(xs,ys,i,env),S.Exact{}) == X.result(S.Exact{},xs,ys,i) : S.Value}:
  Equal.trans(S.Value,G.eval(A.program(),F.input(xs,ys,i,env),S.Exact{}),
    A.run(xs,ys,i,A.size(S.Exact{},xs,ys,i,env,W.tree(1n+S.rows(ys),1n+S.rows(xs))),
      F.search(S.Exact{},i,A.base(S.Exact{},xs,ys,i,env),J.marked(H.width(H.budget(xs,ys,i,env,W.tree(1n+S.rows(ys),1n+S.rows(xs))))))),X.result(S.Exact{},xs,ys,i),
    C.source(xs,ys,i,env),cases(xs,ys,i,env,ok))

def calls(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
          ok: {V.allowed(xs,ys,i) == True{} : Bool}) ->
  {G.eval(A.program(),F.input(xs,ys,i,env),S.Exact{}) ==
    G.eval(N.classify(),F.input(xs,ys,i,env),S.Exact{}) : S.Value}:
  +p : S.Policy = S.Exact{}
  +goal = X.result(p,xs,ys,i)
  +e = F.input(xs,ys,i,env)
  Equal.trans(S.Value,G.eval(A.program(),e,p),goal,G.eval(N.classify(),e,p),exact(xs,ys,i,env,ok),
    Equal.sym(S.Value,G.eval(N.classify(),e,p),goal,Y.source(p,xs,ys,i,env)))
