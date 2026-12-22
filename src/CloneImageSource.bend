import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./ImageAgreement.bend as Y
import ./ImageRule.bend as I
import ./ImageTypeCache.bend as K
import ./ImageTypeDispatch.bend as U
import ./ImageTypeExpr.bend as E
import ./ImageTypeFields.bend as F
import ./ImageTypeFrame.bend as A
import ./ImageTypeRule.bend as X
import ./LayoutSource.bend as L
import ./QueryAgreement.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./SizePlan.bend as P

# The caller resolves both nested programs before its own recursion.
# A successful size-class call preserves the number of types even when
# it modifies several rows. The next search therefore has its full rank.
def Count(n: Nat,v: S.Value) -> Type:
  match v:
    case S.Fault{}: Unit
    case S.Good{a}: {S.visits(S.member(S.second(S.Good{a}),5n)) == 1n+n : Nat}

def extent(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+st: Bool,+en: Bool,+r: D.Reply,
           held: H.Held(H.Count{},S.rows(ys),r)) ->
  Count(S.rows(ys),S.choose(E.either(S.bit(st),S.bit(en)),S.chain(D.value(xs,r),+v =>
    S.bind(S.second(v),+next => E.pair(E.eq(S.first(v),1n),next))),K.pair(xs,ys,Some{False{}}))):
  match st en r:
    case False{} False{} _: {==}
    case True{} _ D.Failed{}: Unit{}
    case False{} True{} D.Failed{}: Unit{}
    case True{} _ D.Sized{c,+zs}:
      %held : {1n+S.rows(zs) == 1n+_ : Nat}
      {==}
    case False{} True{} D.Sized{c,+zs}:
      %held : {1n+S.rows(zs) == 1n+_ : Nat}
      {==}

def reached(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +zs: List<&2,List<&2,Nat>>,ok: {U.goal(p,xs,ys,i) == K.pair(xs,zs,Some{True{}}) : S.Value}) ->
  {1n+S.rows(zs) == 1n+S.rows(ys) : Nat}:
  +k = U.key(ys,i)
  %ok : Count(S.rows(ys),_)
  extent(xs,ys,Nat.is_eq(k,8n),Nat.is_eq(k,9n),X.classify(xs,ys,i,p),
    H.frame(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),H.Count{},p,xs,ys,D.At{i},D.Class0{},{==}))

def search(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  U.Search(p,xs,ys,i,A.search(p,i,A.base(p,xs,ys,i,env),Y.emitted(1n+S.rows(ys),1n+S.rows(xs)))):
  a => b => +zs => ok =>
    +v = K.pair(xs,zs,Some{True{}})
    +r = P.input(xs,zs)
    +base = A.base(p,xs,ys,i,env)
    %reached(p,xs,ys,i,zs,ok) :
      {A.search(p,i,base,Y.emitted(_,1n+S.rows(xs)),v,r) == I.value(I.result(xs,zs,i)) : S.Value}
    L.image(1n+S.rows(zs),1n+S.rows(xs),p,xs,zs,i,G.Bind{N.type_owner(),r,G.Bind{N.type_pair(),v,base}})

def classify(+depth: Nat,+links: Nat) -> G.Expr:
  A.caller(G.Expanded{Q.tree(depth,links)},G.Expanded{Y.emitted(depth,links)})

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.execute(classify(1n+S.rows(ys),1n+S.rows(xs)),A.input(xs,ys,i,env),p) == X.result(p,xs,ys,i) : S.Value}:
  +base = A.base(p,xs,ys,i,env)
  +a = Q.tree(1n+S.rows(ys),1n+S.rows(xs))
  +b = Y.emitted(1n+S.rows(ys),1n+S.rows(xs))
  +goal = X.result(p,xs,ys,i)
  %Equal.sym(S.Value,G.execute(classify(1n+S.rows(ys),1n+S.rows(xs)),A.input(xs,ys,i,env),p),
    E.run(p,xs,ys,i,A.child(p,xs,ys,i,env,a),A.search(p,i,base,b)),
    A.execute(p,xs,ys,i,env,G.Expanded{a},G.Expanded{b})) : {_ == goal : S.Value}
  %Equal.sym(S.Value,A.child(p,xs,ys,i,env,a),D.result(p,xs,ys,i),
    L.size(1n+S.rows(ys),1n+S.rows(xs),p,xs,ys,i,base)) :
    {E.run(p,xs,ys,i,_,A.search(p,i,base,b)) == goal : S.Value}
  U.dispatch(p,xs,ys,i,A.search(p,i,base,b),search(p,xs,ys,i,env))
