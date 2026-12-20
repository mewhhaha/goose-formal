import Base
import ./ImageTypeStages.bend as H
import ./QueryAgreement.bend as Q
import ./ImageTypeFrame.bend as A
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S
import ./ImageTypeRule.bend as X
import ./ImageTypeExpr.bend as E
import ./ImageTypeCache.bend as K
import ./ImageRule.bend as I
import ./SizeClass.bend as D
import ./SizePlan.bend as P
import ./ImageTypeFields.bend as F
import ./ImageTypeDispatch.bend as U
import ./Refine.bend as R
import ./SizePolicy.bend as V
import ./ImageTypeCapture.bend as T
import ./LayoutSource.bend as L
import ./ImageMeaning.bend as Y

def grade(v: S.Value) -> S.Value:
  S.chain(v,+x => S.bind(S.second(x),+r => E.pair(E.eq(S.first(x),1n),r)))

def preserve(+a: S.Value,+b: S.Value,ok: R.Refines(a,b)) ->
  R.Refines(grade(a),grade(b)):
  match a:
    case S.Fault{}: Unit{}
    case S.Good{t}:
      %ok : R.Refines(grade(S.Good{t}),grade(_))
      R.refl(grade(S.Good{t}))

def extent(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  R.Refines(U.goal(p,xs,ys,i),U.goal(S.Modulo{0n},xs,ys,i)):
  +test = F.test(U.key(ys,i))
  +no = K.pair(xs,ys,Some{False{}})
  +a = D.result(p,xs,ys,i)
  +b = D.result(S.Modulo{0n},xs,ys,i)
  R.choose(test,test,grade(a),grade(b),no,no,R.refl(test),preserve(a,b,V.stable(p,xs,ys,i)),R.refl(no))

# The sizing evaluation may complete an initializer that faults under
# checked arithmetic. If the field search is reached, both runs have
# produced exactly the same receiver and hence both traversal bounds.
def value(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+code: G.Expr,
            done: {G.execute(code,P.environment(xs,ys,i,A.base(S.Modulo{0n},xs,ys,i,env)),S.Modulo{0n}) ==
              D.result(S.Modulo{0n},xs,ys,i) : S.Value},
            +zs: List<&2,List<&2,Nat>>,a: {X.outside(i,ys) == False{} : Bool},
            b: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
            ok: {U.goal(p,xs,ys,i) == K.pair(xs,zs,Some{True{}}) : S.Value}) ->
  {H.budget(xs,ys,i,env,code) == K.pair(xs,zs,Some{True{}}) : S.Value}:
  +m : S.Policy = S.Modulo{0n}
  +r = P.input(xs,ys)
  +k = S.word(U.key(ys,i))
  +size = D.result(m,xs,ys,i)
  +v = K.pair(xs,zs,Some{True{}})
  %Equal.sym(S.Value,E.kind(ys,i),k,U.kind(ys,i,a,b)) :
    {E.gate(r,_,A.child(m,xs,ys,i,env,code)) == v : S.Value}
  %Equal.sym(S.Value,A.child(m,xs,ys,i,env,code),size,done) :
    {E.gate(r,k,_) == v : S.Value}
  Equal.sym(S.Value,v,U.goal(m,xs,ys,i),
    (%ok : R.Refines(_,U.goal(m,xs,ys,i)) extent(p,xs,ys,i)))

def reached(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
            +zs: List<&2,List<&2,Nat>>,a: {X.outside(i,ys) == False{} : Bool},
            b: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
            ok: {U.goal(p,xs,ys,i) == K.pair(xs,zs,Some{True{}}) : S.Value}) ->
  {H.budget(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))) == K.pair(xs,zs,Some{True{}}) : S.Value}:
  value(p,xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs)),
    L.size(1n+S.rows(ys),1n+S.rows(xs),S.Modulo{0n},xs,ys,i,A.base(S.Modulo{0n},xs,ys,i,env)),zs,a,b,ok)

def search(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  U.Search(p,xs,ys,i,A.search(p,i,A.base(p,xs,ys,i,env),H.width(H.budget(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs)))))):
  a => b => +zs => ok =>
    +v = K.pair(xs,zs,Some{True{}})
    +base = A.base(p,xs,ys,i,env)
    +r = P.input(xs,zs)
    %Equal.sym(S.Value,H.budget(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))),v,reached(p,xs,ys,i,env,zs,a,b,ok)) :
      {A.search(p,i,base,H.width(_),v,r) == I.value(I.result(xs,zs,i)) : S.Value}
    L.image(1n+S.rows(zs),1n+S.rows(xs),p,xs,zs,i,
      G.Bind{N.type_owner(),r,G.Bind{N.type_pair(),v,base}})

def normal(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {E.run(p,xs,ys,i,A.child(p,xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))),
      A.search(p,i,A.base(p,xs,ys,i,env),H.width(H.budget(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs)))))) == X.result(p,xs,ys,i) : S.Value}:
  +target = X.result(p,xs,ys,i)
  +base = A.base(p,xs,ys,i,env)
  +scope = H.budget(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs)))
  %Equal.sym(S.Value,A.child(p,xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))),D.result(p,xs,ys,i),
    L.size(1n+S.rows(ys),1n+S.rows(xs),p,xs,ys,i,base)) :
    {E.run(p,xs,ys,i,_,A.search(p,i,base,H.width(scope))) == target : S.Value}
  U.dispatch(p,xs,ys,i,A.search(p,i,base,H.width(scope)),search(p,xs,ys,i,env))

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.eval(N.classify(),A.input(xs,ys,i,env),p) == X.result(p,xs,ys,i) : S.Value}:
  Equal.trans(S.Value,G.eval(N.classify(),A.input(xs,ys,i,env),p),
    E.run(p,xs,ys,i,A.child(p,xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))),
      A.search(p,i,A.base(p,xs,ys,i,env),H.width(H.budget(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs)))))),X.result(p,xs,ys,i),
    T.source(p,xs,ys,i,env),normal(p,xs,ys,i,env))

# A nested call receives an already evaluated word. The outer entry
# alone applies bits64 to the public Nat parameter.
def raw_model(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+v: S.Value,
              body: {v == E.run(S.Exact{},xs,ys,j,E.child(xs,ys,j),E.lower(j)) : S.Value}) ->
  {v == X.result(S.Exact{},xs,ys,j) : S.Value}:
  +p : S.Policy = S.Exact{}
  +target = X.result(p,xs,ys,j)
  %Equal.sym(S.Value,v,E.run(p,xs,ys,j,E.child(xs,ys,j),E.lower(j)),body) :
    {_ == target : S.Value}
  %Equal.sym(S.Value,E.child(xs,ys,j),D.result(p,xs,ys,j),
    L.classifies(1n+S.rows(ys),1n+S.rows(xs),xs,ys,j)) :
    {E.run(p,xs,ys,j,_,E.lower(j)) == target : S.Value}
  U.dispatch(p,xs,ys,j,E.lower(j),a => b => +zs => ok =>
    Y.induction(I.plan(xs,zs),xs,zs,D.At{j}))

def model(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.model(xs,ys,i) == X.result(S.Exact{},xs,ys,S.bits64(i)) : S.Value}:
  raw_model(xs,ys,S.bits64(i),N.model(xs,ys,i),E.model(xs,ys,i))

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {N.model(xs,ys,i) == G.eval(N.classify(),A.input(xs,ys,S.bits64(i),env),S.Exact{}) : S.Value}:
  +p : S.Policy = S.Exact{}
  +j = S.bits64(i)
  +target = X.result(p,xs,ys,j)
  +v = G.eval(N.classify(),A.input(xs,ys,j,env),p)
  Equal.trans(S.Value,N.model(xs,ys,i),target,v,model(xs,ys,i),Equal.sym(S.Value,v,target,source(p,xs,ys,j,env)))
