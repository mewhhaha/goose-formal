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

def wrap(tree: G.Expr) -> G.Expr:
  G.Block{G.Expanded{tree}}

def bare(+tree: G.Expr,+env: G.Env,+p: S.Policy,+goal: S.Value,done: {G.execute(tree,env,p) == goal : S.Value}) ->
  {G.execute(wrap(tree),env,p) == goal : S.Value}:
  done

def plain(+d: Nat,+n: Nat) -> {sizing(False{},d,n) == wrap(Q.tree(d,n)) : G.Expr}:
  {==}

def guarded(+d: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+env: G.Env) ->
  {G.execute(sizing(True{},d,n),P.environment(xs,ys,k,env),S.Exact{}) ==
   S.choose(S.bit(A.allowed(xs,ys,k)),G.execute(W.tree(d,n),P.environment(xs,ys,k,env),S.Exact{}),S.Fault{}) : S.Value}:
  {==}

# Settle the policy while the code is still opaque. Otherwise the kernel
# would run the whole query to compare two spellings of one policy.
def sized(+code: G.Expr,+env: G.Env,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,
          done: {G.execute(code,env,S.Exact{}) == D.value(xs,X.classify(xs,ys,k,S.Exact{})) : S.Value}) ->
  {G.execute(code,env,K.policy(True{},p)) == D.value(xs,X.classify(xs,ys,k,K.policy(True{},p))) : S.Value}:
  done

def imaged(+code: G.Expr,+env: G.Env,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,
           done: {G.execute(code,env,S.Exact{}) == X.value(xs,X.run(S.Exact{},xs,ys,k)) : S.Value}) ->
  {G.execute(code,env,K.policy(True{},p)) == X.value(xs,X.run(K.policy(True{},p),xs,ys,k)) : S.Value}:
  done

def swap(+code: G.Expr,+tree: G.Expr,+env: G.Env,+p: S.Policy,+goal: S.Value,same: {code == tree : G.Expr},
         done: {G.execute(tree,env,p) == goal : S.Value}) -> {G.execute(code,env,p) == goal : S.Value}:
  %Equal.sym(G.Expr,code,tree,same) : {G.execute(_,env,p) == goal : S.Value}
  done

def follow(+code: G.Expr,+tree: G.Expr,+env: G.Env,+a: Bool,+goal: S.Value,
           same: {G.execute(code,env,S.Exact{}) == S.choose(S.bit(a),G.execute(tree,env,S.Exact{}),S.Fault{}) : S.Value},
           ok: {a == True{} : Bool},done: {G.execute(tree,env,S.Exact{}) == goal : S.Value}) ->
  {G.execute(code,env,S.Exact{}) == goal : S.Value}:
  +v = G.execute(tree,env,S.Exact{})
  %Equal.sym(S.Value,G.execute(code,env,S.Exact{}),S.choose(S.bit(a),v,S.Fault{}),same) : {_ == goal : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(a),v,S.Fault{}),v,allow(a,v,ok)) : {_ == goal : S.Value}
  done

def size(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+env: G.Env,
         ok: H.Holds(check,A.allowed(xs,ys,k))) ->
  {G.execute(sizing(check,1n+S.rows(ys),1n+S.rows(xs)),P.environment(xs,ys,k,env),K.policy(check,p)) ==
   D.value(xs,X.classify(xs,ys,k,K.policy(check,p))) : S.Value}:
  match check:
    case False{}:
      swap(sizing(False{},1n+S.rows(ys),1n+S.rows(xs)),wrap(Q.tree(1n+S.rows(ys),1n+S.rows(xs))),P.environment(xs,ys,k,env),
        K.policy(False{},p),D.value(xs,X.classify(xs,ys,k,K.policy(False{},p))),plain(1n+S.rows(ys),1n+S.rows(xs)),
        bare(Q.tree(1n+S.rows(ys),1n+S.rows(xs)),P.environment(xs,ys,k,env),K.policy(False{},p),
          D.value(xs,X.classify(xs,ys,k,K.policy(False{},p))),B.size(1n+S.rows(ys),1n+S.rows(xs),K.policy(False{},p),xs,ys,k,env)))
    case True{}:
      +ok = ok
      sized(sizing(True{},1n+S.rows(ys),1n+S.rows(xs)),P.environment(xs,ys,k,env),p,xs,ys,k,
        follow(sizing(True{},1n+S.rows(ys),1n+S.rows(xs)),W.tree(1n+S.rows(ys),1n+S.rows(xs)),P.environment(xs,ys,k,env),
          A.allowed(xs,ys,k),D.value(xs,X.classify(xs,ys,k,S.Exact{})),
          guarded(1n+S.rows(ys),1n+S.rows(xs),xs,ys,k,env),ok,C.size(xs,ys,k,env,ok)))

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
      swap(imaging(False{},1n+S.rows(ys),1n+S.rows(xs)),J.classify(1n+S.rows(ys),1n+S.rows(xs)),I.input(xs,ys,k,env),
        K.policy(False{},p),X.value(xs,X.run(K.policy(False{},p),xs,ys,k)),shape(1n+S.rows(ys),1n+S.rows(xs)),
        J.source(K.policy(False{},p),xs,ys,k,env))
    case True{}:
      imaged(imaging(True{},1n+S.rows(ys),1n+S.rows(xs)),I.input(xs,ys,k,env),p,xs,ys,k,
        swap(imaging(True{},1n+S.rows(ys),1n+S.rows(xs)),Y.checked(1n+S.rows(ys),1n+S.rows(xs)),I.input(xs,ys,k,env),
          S.Exact{},X.value(xs,X.run(S.Exact{},xs,ys,k)),strict(1n+S.rows(ys),1n+S.rows(xs)),Y.guarded(xs,ys,k,env,ok)))
