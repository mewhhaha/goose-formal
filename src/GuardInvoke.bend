import Base
import ./BINDINGS.bend as N
import ./CheckedSize.bend as J
import ./Goose.bend as G
import ./GuardCache.bend as H
import ./GuardCaller.bend as C
import ./GuardEntry.bend as E
import ./GuardFrame.bend as A
import ./GuardRule.bend as R
import ./SharedSize.bend as L
import ./GuardStart.bend as B
import ./GuardWalk.bend as W
import ./ImageTypeTotal.bend as I
import ./QueryAgreement.bend as Z
import ./Semantics.bend as S
import ./SizeBounds.bend as F
import ./SizeCheckQuery.bend as Y
import ./SizeClass.bend as D
import ./SizeGraph.bend as M
import ./SizePlan.bend as P

def Ready(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env) -> Type:
  C.Ready(check,p,xs,ys,i,A.size(check,p,xs,ys,i,outer,A.child(check,1n+S.rows(ys),1n+S.rows(xs))))

# The code and its answer stay opaque while the loop gets its other name.
def renamed(+p: S.Policy,+from: G.Expr,+to: G.Expr,+a: G.Env,+b: G.Env,+r: Maybe<&2,Bool>,
            code: {from == to : G.Expr},same: {a == b : G.Env},ran: {G.execute(from,a,p) == W.value(r) : S.Value}) ->
  {G.execute(to,b,p) == C.value(r) : S.Value}:
  %code : {G.execute(_,b,p) == C.value(r) : S.Value}
  %same : {G.execute(from,_,p) == C.value(r) : S.Value}
  ran

def coded(+n: Nat) -> {W.code(n) == A.fields(n) : G.Expr}:
  {==}

def scoped(+env: G.Env,+j: Nat) -> {W.scope(env,j,False{},False{}) == G.Bind{N.slot(36n),B.state(j),env} : G.Env}:
  {==}

def walk(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat) -> B.Walk(p,xs,i):
  +ys => +j => +env => owner => key =>
    renamed(p,W.code(1n+S.rows(xs)),A.fields(1n+S.rows(xs)),W.scope(env,j,False{},False{}),G.Bind{N.slot(36n),B.state(j),env},
      R.walk(1n+S.rows(xs),xs,ys,i,S.link(True{},j),False{},False{}),coded(1n+S.rows(xs)),scoped(env,j),
      W.walk(1n+S.rows(xs),p,xs,ys,i,j,False{},False{},env,owner,key))

def dispatch(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,
             ready: Ready(check,p,xs,ys,i,outer)) ->
  {G.execute(A.program(check,xs,ys),A.input(xs,ys,i,outer),H.policy(check,p)) ==
   R.result(H.policy(check,p),xs,ys,i) : S.Value}:
  +q = H.policy(check,p)
  +code = A.child(check,1n+S.rows(ys),1n+S.rows(xs))
  +tree = A.fields(1n+S.rows(xs))
  +size = A.size(check,p,xs,ys,i,outer,code)
  Equal.trans(S.Value,G.execute(A.frame(check,code,tree),A.input(xs,ys,i,outer),q),
    C.run(check,p,xs,ys,i,size,A.start(tree,q,A.base(check,p,xs,ys,i,outer))),R.result(q,xs,ys,i),A.split(check,p,xs,ys,i,outer,code,tree),
    C.dispatch(check,p,xs,ys,i,size,A.start(tree,q,A.base(check,p,xs,ys,i,outer)),ready,B.start(check,p,q,xs,ys,i,outer,walk(q,xs,i))))

def evaluate(+expr: G.Expr,+env: G.Env,+code: G.Expr,+p: S.Policy,+out: S.Value,
             prepared: {G.prepare(expr,env) == code : G.Expr},
             done: {G.execute(code,env,p) == out : S.Value}) ->
  {G.eval(expr,env,p) == out : S.Value}:
  %Equal.sym(G.Expr,G.prepare(expr,env),code,prepared) : {G.execute(_,env,p) == out : S.Value}
  done

def run(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,
        ready: Ready(check,p,xs,ys,i,outer)) ->
  {G.eval(A.root(check),A.input(xs,ys,i,outer),H.policy(check,p)) ==
   R.result(H.policy(check,p),xs,ys,i) : S.Value}:
  +q = H.policy(check,p)
  evaluate(A.root(check),A.input(xs,ys,i,outer),A.program(check,xs,ys),q,R.result(q,xs,ys,i),
    A.prepared(check,xs,ys,i,outer),dispatch(check,p,xs,ys,i,outer,ready))

def specialize(+template: G.Expr,+actual: G.Expr,+scope: G.Env,+args: G.Env,+mode: S.Policy,+p: S.Policy,
               +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
               body: {template == actual : G.Expr},env: {scope == args : G.Env},policy: {mode == p : S.Policy},
               ok: {G.eval(template,scope,mode) == R.result(mode,xs,ys,i) : S.Value}) ->
  {G.eval(actual,args,p) == R.result(p,xs,ys,i) : S.Value}:
  %body : {G.eval(_,args,p) == R.result(p,xs,ys,i) : S.Value}
  %env : {G.eval(template,_,p) == R.result(p,xs,ys,i) : S.Value}
  %policy : {G.eval(template,scope,_) == R.result(_,xs,ys,i) : S.Value}
  ok

# Compare the unexpanded guarded frame before specializing the recursive
# tree. This avoids normalizing an entire size query at the call site.
def frame(check: Bool,tree: G.Expr) -> G.Expr:
  match check:
    case False{}: G.Block{tree}
    case True{}: G.If{G.RankedLayout{N.size_owner(),5n,4n,N.size_id(),M.shape()},G.Block{tree},G.Abort{}}

def invoke(+check: Bool,+q: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +tree: G.Expr,+env: G.Env,
           ok: {Bool.pick(Bool,check,M.allowed(xs,ys,i),True{}) == True{} : Bool},
           done: {G.execute(tree,P.environment(xs,ys,i,env),q) == D.result(q,xs,ys,i) : S.Value}) ->
  {G.execute(frame(check,tree),P.environment(xs,ys,i,env),q) == D.result(q,xs,ys,i) : S.Value}:
  match check:
    case False{}: done
    case True{}:
      %Equal.sym(Bool,M.allowed(xs,ys,i),True{},ok) :
        {S.choose(S.bit(_),G.execute(tree,P.environment(xs,ys,i,env),q),S.Fault{}) == D.result(q,xs,ys,i) : S.Value}
      done

def child(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,
          +tree: G.Expr,+code: G.Expr,+q: S.Policy,
          body: {frame(check,tree) == code : G.Expr},mode: {q == H.policy(check,p) : S.Policy},
          ok: {Bool.pick(Bool,check,M.allowed(xs,ys,i),True{}) == True{} : Bool},
          done: {G.execute(tree,P.environment(xs,ys,i,A.base(check,p,xs,ys,i,outer)),q) == D.result(q,xs,ys,i) : S.Value}) ->
  {A.size(check,p,xs,ys,i,outer,code) == D.result(H.policy(check,p),xs,ys,i) : S.Value}:
  +env = P.environment(xs,ys,i,A.base(check,p,xs,ys,i,outer))
  %body : {A.size(check,p,xs,ys,i,outer,_) == D.result(H.policy(check,p),xs,ys,i) : S.Value}
  %mode : {G.execute(frame(check,tree),env,_) == D.result(_,xs,ys,i) : S.Value}
  invoke(check,q,xs,ys,i,tree,A.base(check,p,xs,ys,i,outer),ok,done)

def normal(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env) ->
  Ready(False{},p,xs,ys,i,outer):
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  out => ({==},{==},child(False{},p,xs,ys,i,outer,Z.tree(d,n),A.child(False{},d,n),p,{==},{==},{==},
    L.size(d,n,p,xs,ys,i,A.base(False{},p,xs,ys,i,outer))))

def ready(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,allowed: E.Raw(xs,ys,i)) ->
  Ready(True{},S.Exact{},xs,ys,i,outer):
  out =>
    +out = out
    +ok = E.raw_layout(xs,ys,i,allowed,out)
    +good = I.ready(xs,ys,i,out,ok)
    +s = I.fields(xs,ys)
    +d : Nat = 1n+S.rows(ys)
    +n : Nat = 1n+S.rows(xs)
    +p : S.Policy = S.Exact{}
    (F.inside(s,xs,ys,i,good),F.narrow(s,xs,ys,i,good),
      child(True{},p,xs,ys,i,outer,Y.tree(d,n),A.child(True{},d,n),p,{==},{==},ok,
        J.size(xs,ys,i,A.base(True{},p,xs,ys,i,outer),ok)))

# Keep the expanded body opaque while specializing the policy. Otherwise
# the kernel must reduce the entire recursive query to compare policies.
def policy(+mode: S.Policy,+p: S.Policy,+code: G.Expr,+env: G.Env,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           same: {mode == p : S.Policy},ok: {G.execute(code,env,mode) == R.result(mode,xs,ys,i) : S.Value}) ->
  {G.execute(code,env,p) == R.result(p,xs,ys,i) : S.Value}:
  %same : {G.execute(code,env,_) == R.result(_,xs,ys,i) : S.Value}
  ok

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env) ->
  {G.execute(A.program(False{},xs,ys),A.input(xs,ys,i,outer),p) == R.result(p,xs,ys,i) : S.Value}:
  policy(H.policy(False{},p),p,A.program(False{},xs,ys),A.input(xs,ys,i,outer),xs,ys,i,{==},
    dispatch(False{},p,xs,ys,i,outer,normal(p,xs,ys,i,outer)))

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,
            allowed: E.Raw(xs,ys,i)) ->
  {G.execute(A.program(True{},xs,ys),A.input(xs,ys,i,outer),S.Exact{}) == R.result(S.Exact{},xs,ys,i) : S.Value}:
  +p : S.Policy = S.Exact{}
  policy(H.policy(True{},p),p,A.program(True{},xs,ys),A.input(xs,ys,i,outer),xs,ys,i,{==},
    dispatch(True{},p,xs,ys,i,outer,ready(xs,ys,i,outer,allowed)))
