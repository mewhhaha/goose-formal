import Base
import ./BINDINGS.bend as N
import ./Capture.bend as T
import ./CheckedSize.bend as C
import ./CloneImageCalls.bend as Y
import ./CloneImageSource.bend as J
import ./Goose.bend as G
import ./ImageTypeFrame.bend as I
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as V
import ./PrefixCache.bend as K
import ./PrefixGraph.bend as H
import ./QueryAgreement.bend as Q
import ./Semantics.bend as S
import ./SharedSize.bend as B
import ./SizeCheckQuery.bend as W
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizePlan.bend as P

# The root of the recursion expands the nested queries once, with the
# extents of its own tables. No query changes the number of rows, so
# those extents fit every later call.
def sizing(+check: Bool,depth: Nat,links: Nat) -> G.Expr:
  G.resolve(K.guard(check,N.size_index(),N.size()),depth,links)

def imaging(+check: Bool,depth: Nat,links: Nat) -> G.Expr:
  G.resolve(K.guard(check,N.type_index(),N.classify()),depth,links)

def allow(+a: Bool,+v: S.Value,ok: {a == True{} : Bool}) -> {S.choose(S.bit(a),v,S.Fault{}) == v : S.Value}:
  %Equal.sym(Bool,a,True{},ok) : {S.choose(S.bit(_),v,S.Fault{}) == v : S.Value}
  {==}

def unchecked(+d: Nat,+n: Nat,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+env: G.Env) ->
  {G.execute(sizing(False{},d,n),P.environment(xs,ys,k,env),p) == G.execute(Q.tree(d,n),P.environment(xs,ys,k,env),p) : S.Value}:
  {==}

def guarded(+d: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+env: G.Env) ->
  {G.execute(sizing(True{},d,n),P.environment(xs,ys,k,env),S.Exact{}) ==
   S.choose(S.bit(A.allowed(xs,ys,k)),G.execute(W.tree(d,n),P.environment(xs,ys,k,env),S.Exact{}),S.Fault{}) : S.Value}:
  {==}

def size(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+env: G.Env,
         ok: H.Holds(check,A.allowed(xs,ys,k))) ->
  {G.execute(sizing(check,1n+S.rows(ys),1n+S.rows(xs)),P.environment(xs,ys,k,env),K.policy(check,p)) ==
   D.value(xs,X.classify(xs,ys,k,K.policy(check,p))) : S.Value}:
  match check:
    case False{}:
      +d : Nat = 1n+S.rows(ys)
      +n : Nat = 1n+S.rows(xs)
      +e = P.environment(xs,ys,k,env)
      Equal.trans(S.Value,G.execute(sizing(False{},d,n),e,p),G.execute(Q.tree(d,n),e,p),D.value(xs,X.classify(xs,ys,k,p)),
        unchecked(d,n,p,xs,ys,k,env),B.size(d,n,p,xs,ys,k,env))
    case True{}:
      +ok = ok
      +d : Nat = 1n+S.rows(ys)
      +n : Nat = 1n+S.rows(xs)
      +e = P.environment(xs,ys,k,env)
      +v = G.execute(W.tree(d,n),e,S.Exact{})
      +w = S.choose(S.bit(A.allowed(xs,ys,k)),v,S.Fault{})
      +goal = D.value(xs,X.classify(xs,ys,k,S.Exact{}))
      Equal.trans(S.Value,G.execute(sizing(True{},d,n),e,S.Exact{}),w,goal,guarded(d,n,xs,ys,k,env),
        Equal.trans(S.Value,w,v,goal,allow(A.allowed(xs,ys,k),v,ok),C.size(xs,ys,k,env,ok)))

def shape(+d: Nat,+n: Nat) -> {imaging(False{},d,n) == J.classify(d,n) : G.Expr}:
  {==}

def strict(+d: Nat,+n: Nat) -> {imaging(True{},d,n) == Y.checked(d,n) : G.Expr}:
  {==}

def image(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+env: G.Env,
          ok: H.Holds(check,V.allowed(xs,ys,k))) ->
  {G.execute(imaging(check,1n+S.rows(ys),1n+S.rows(xs)),I.input(xs,ys,k,env),K.policy(check,p)) ==
   X.value(xs,X.run(K.policy(check,p),xs,ys,k)) : S.Value}:
  match check:
    case False{}:
      +d : Nat = 1n+S.rows(ys)
      +n : Nat = 1n+S.rows(xs)
      %Equal.sym(G.Expr,imaging(False{},d,n),J.classify(d,n),shape(d,n)) :
        {G.execute(_,I.input(xs,ys,k,env),p) == X.value(xs,X.run(p,xs,ys,k)) : S.Value}
      J.source(p,xs,ys,k,env)
    case True{}:
      +d : Nat = 1n+S.rows(ys)
      +n : Nat = 1n+S.rows(xs)
      %Equal.sym(G.Expr,imaging(True{},d,n),Y.checked(d,n),strict(d,n)) :
        {G.execute(_,I.input(xs,ys,k,env),S.Exact{}) == X.value(xs,X.run(S.Exact{},xs,ys,k)) : S.Value}
      Y.guarded(xs,ys,k,env,ok)
