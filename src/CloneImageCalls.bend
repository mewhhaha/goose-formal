import Base
import ./BINDINGS.bend as N
import ./Contracts.bend as K
import ./Goose.bend as G
import ./ImageCallFrame.bend as A
import ./ImageCallGraph.bend as Graph
import ./ImageCallSearch.bend as Child
import ./ImageCalls.bend as Calls
import ./ImageCheck.bend as J
import ./ImageGraph.bend as O
import ./ImageRule.bend as I
import ./ImageTypeCache.bend as B
import ./ImageTypeDispatch.bend as U
import ./ImageTypeExpr.bend as E
import ./ImageTypeFrame.bend as F
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as V
import ./CloneGraph.bend as H
import ./CloneImageSource.bend as Link
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeCheckQuery.bend as W
import ./SizeDecision.bend as D
import ./SizeGraph.bend as M
import ./SizePlan.bend as P

# The outer query expands the two nested trees before entering its own
# recursion. They keep every guard, at the callee's argument slots.
def checked(depth: Nat,links: Nat) -> G.Expr:
  G.resolve(K.guard(Q.rules(),N.type_index(),K.enforce(N.classify(),Q.rules())),depth,links)

def gate(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  E.either(E.guard(i,ys),S.binary(S.And{},S.Exact{},S.bit(M.allowed(xs,ys,i)),S.bit(O.allowed(xs,ys,i))))

def both(+a: Bool,+b: Bool) ->
  {S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def guard(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {gate(xs,ys,i) == S.bit(V.allowed(xs,ys,i)) : S.Value}:
  +a = M.allowed(xs,ys,i)
  +b = O.allowed(xs,ys,i)
  +goal = S.bit(V.allowed(xs,ys,i))
  %Equal.sym(S.Value,E.guard(i,ys),S.bit(X.outside(i,ys)),B.guard(i,ys)) :
    {E.either(_,S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b))) == goal : S.Value}
  %Equal.sym(S.Value,S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)),S.bit(Bool.and(a,b)),both(a,b)) :
    {E.either(S.bit(X.outside(i,ys)),_) == goal : S.Value}
  D.either(X.outside(i,ys),Bool.and(a,b))

def allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            negative: {X.outside(i,ys) == False{} : Bool},safe: {H.call(xs,ys,i) == True{} : Bool}) ->
  {V.allowed(xs,ys,i) == True{} : Bool}:
  %Equal.sym(Bool,X.outside(i,ys),False{},negative) :
    {Bool.or(_,H.call(xs,ys,i)) == True{} : Bool}
  safe

def search(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
           size: {M.allowed(xs,ys,i) == True{} : Bool},image: {O.allowed(xs,ys,i) == True{} : Bool}) ->
  U.Search(S.Exact{},xs,ys,i,F.search(S.Exact{},i,A.base(S.Exact{},xs,ys,i,env),
    J.marked(J.code(1n+S.rows(ys),1n+S.rows(xs))))):
  a => b => +zs => +ok =>
    +v = B.pair(xs,zs,Some{True{}})
    +r = P.input(xs,zs)
    +base = A.base(S.Exact{},xs,ys,i,env)
    %Link.reached(S.Exact{},xs,ys,i,zs,ok) :
      {F.search(S.Exact{},i,base,J.marked(J.code(_,1n+S.rows(xs))),v,r) == I.value(I.result(xs,zs,i)) : S.Value}
    Child.checked(xs,zs,i,G.Bind{N.type_owner(),r,G.Bind{N.type_pair(),v,base}},Graph.enabled(xs,ys,i,zs,size,image,ok))

def program(a: G.Expr,b: G.Expr) -> G.Expr:
  A.caller(G.Expanded{a},G.Expanded{b})

def frame(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+a: G.Expr,+b: G.Expr) ->
  {G.execute(program(a,b),F.input(xs,ys,i,env),S.Exact{}) ==
   A.run(xs,ys,i,A.size(S.Exact{},xs,ys,i,env,a),F.search(S.Exact{},i,A.base(S.Exact{},xs,ys,i,env),J.marked(b))) : S.Value}:
  A.execute(xs,ys,i,env,G.Expanded{a},G.Expanded{b})

def normal(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
           ok: {V.allowed(xs,ys,i) == True{} : Bool}) ->
  {A.run(xs,ys,i,A.size(S.Exact{},xs,ys,i,env,W.tree(1n+S.rows(ys),1n+S.rows(xs))),
     F.search(S.Exact{},i,A.base(S.Exact{},xs,ys,i,env),J.marked(J.code(1n+S.rows(ys),1n+S.rows(xs))))) ==
   X.result(S.Exact{},xs,ys,i) : S.Value}:
  +p : S.Policy = S.Exact{}
  +a = W.tree(1n+S.rows(ys),1n+S.rows(xs))
  +b = J.code(1n+S.rows(ys),1n+S.rows(xs))
  +base = A.base(p,xs,ys,i,env)
  +v = A.size(p,xs,ys,i,env,a)
  Calls.normal(xs,ys,i,v,F.search(p,i,base,J.marked(b)),
    good => Child.size(xs,ys,i,env,good),layout => image => search(xs,ys,i,env,layout,image),ok)

def run(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
        ok: {V.allowed(xs,ys,i) == True{} : Bool}) ->
  {G.execute(program(W.tree(1n+S.rows(ys),1n+S.rows(xs)),J.code(1n+S.rows(ys),1n+S.rows(xs))),
     F.input(xs,ys,i,env),S.Exact{}) == X.result(S.Exact{},xs,ys,i) : S.Value}:
  +p : S.Policy = S.Exact{}
  +a = W.tree(1n+S.rows(ys),1n+S.rows(xs))
  +b = J.code(1n+S.rows(ys),1n+S.rows(xs))
  +base = A.base(p,xs,ys,i,env)
  +v = A.size(p,xs,ys,i,env,a)
  Equal.trans(S.Value,G.execute(program(a,b),F.input(xs,ys,i,env),p),
    A.run(xs,ys,i,v,F.search(p,i,base,J.marked(b))),X.result(p,xs,ys,i),
    frame(xs,ys,i,env,a,b),normal(xs,ys,i,env,ok))

def resolved(+d: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.execute(checked(d,n),F.input(xs,ys,i,env),S.Exact{}) ==
   S.choose(gate(xs,ys,i),G.execute(program(W.tree(d,n),J.code(d,n)),F.input(xs,ys,i,env),S.Exact{}),S.Fault{}) : S.Value}:
  {==}

def pass(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+body: S.Value,
         ok: {V.allowed(xs,ys,i) == True{} : Bool}) ->
  {S.choose(gate(xs,ys,i),body,S.Fault{}) == body : S.Value}:
  %Equal.sym(S.Value,gate(xs,ys,i),S.bit(V.allowed(xs,ys,i)),guard(xs,ys,i)) :
    {S.choose(_,body,S.Fault{}) == body : S.Value}
  %Equal.sym(Bool,V.allowed(xs,ys,i),True{},ok) : {S.choose(S.bit(_),body,S.Fault{}) == body : S.Value}
  {==}

def guarded(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
            +ok: {V.allowed(xs,ys,i) == True{} : Bool}) ->
  {G.execute(checked(1n+S.rows(ys),1n+S.rows(xs)),F.input(xs,ys,i,env),S.Exact{}) ==
   X.result(S.Exact{},xs,ys,i) : S.Value}:
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +e = F.input(xs,ys,i,env)
  +p : S.Policy = S.Exact{}
  +body = G.execute(program(W.tree(d,n),J.code(d,n)),e,p)
  +guarded = S.choose(gate(xs,ys,i),body,S.Fault{})
  +goal = X.result(p,xs,ys,i)
  Equal.trans(S.Value,G.execute(checked(d,n),e,p),guarded,goal,resolved(d,n,xs,ys,i,env),
    Equal.trans(S.Value,guarded,body,goal,pass(xs,ys,i,body,ok),run(xs,ys,i,env,ok)))

def source(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
           negative: {X.outside(i,ys) == False{} : Bool},safe: {H.call(xs,ys,i) == True{} : Bool}) ->
  {G.execute(checked(1n+S.rows(ys),1n+S.rows(xs)),F.input(xs,ys,i,env),S.Exact{}) ==
   X.result(S.Exact{},xs,ys,i) : S.Value}:
  guarded(xs,ys,i,env,allowed(xs,ys,i,negative,safe))
