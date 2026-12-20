import Base
import ./Capture.bend as T
import ./CheckedSize.bend as J
import ./Contracts.bend as K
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
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeBounds.bend as F
import ./SizeCheckQuery.bend as Y
import ./SizeClass.bend as D
import ./SizeGraph.bend as M
import ./SizePlan.bend as P

def Ready(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Type:
  C.Ready(check,p,xs,ys,i,A.size(check,p,xs,ys,i,A.child(check,1n+S.rows(ys),1n+S.rows(xs))))

def walk(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat) -> B.Walk(p,xs,i):
  +ys => +j => +env => owner => key =>
    W.walk(1n+S.rows(xs),p,xs,ys,i,j,False{},False{},env,owner,key)

def dispatch(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             ready: Ready(check,p,xs,ys,i)) ->
  {G.execute(A.program(check,xs,ys),A.input(xs,ys,i),H.policy(check,p)) ==
   R.result(H.policy(check,p),xs,ys,i) : S.Value}:
  +q = H.policy(check,p)
  +code = A.child(check,1n+S.rows(ys),1n+S.rows(xs))
  +tree = A.fields(1n+S.rows(xs))
  +size = A.size(check,p,xs,ys,i,code)
  Equal.trans(S.Value,G.execute(A.frame(check,code,tree),A.input(xs,ys,i),q),
    C.run(check,p,xs,ys,i,size,A.start(tree,q,A.base(check,p,xs,ys,i))),R.result(q,xs,ys,i),A.split(check,p,xs,ys,i,code,tree),
    C.dispatch(check,p,xs,ys,i,size,A.start(tree,q,A.base(check,p,xs,ys,i)),ready,B.start(check,p,q,xs,ys,i,walk(q,xs,i))))

def evaluate(+expr: G.Expr,+env: G.Env,+code: G.Expr,+p: S.Policy,+out: S.Value,
             prepared: {G.prepare(expr,env) == code : G.Expr},
             done: {G.execute(code,env,p) == out : S.Value}) ->
  {G.eval(expr,env,p) == out : S.Value}:
  %Equal.sym(G.Expr,G.prepare(expr,env),code,prepared) : {G.execute(_,env,p) == out : S.Value}
  done

def run(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
        ready: Ready(check,p,xs,ys,i)) ->
  {G.eval(A.root(check),A.input(xs,ys,i),H.policy(check,p)) ==
   R.result(H.policy(check,p),xs,ys,i) : S.Value}:
  +q = H.policy(check,p)
  evaluate(A.root(check),A.input(xs,ys,i),A.program(check,xs,ys),q,R.result(q,xs,ys,i),
    A.prepared(check,xs,ys,i),dispatch(check,p,xs,ys,i,ready))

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
    case True{}: G.If{G.RankedLayout{7n,5n,4n,8n,M.shape()},G.Block{tree},G.Abort{}}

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

def child(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +tree: G.Expr,+code: G.Expr,+q: S.Policy,
          body: {frame(check,tree) == code : G.Expr},mode: {q == H.policy(check,p) : S.Policy},
          ok: {Bool.pick(Bool,check,M.allowed(xs,ys,i),True{}) == True{} : Bool},
          done: {G.execute(tree,P.environment(xs,ys,i,A.base(check,p,xs,ys,i)),q) == D.result(q,xs,ys,i) : S.Value}) ->
  {A.size(check,p,xs,ys,i,code) == D.result(H.policy(check,p),xs,ys,i) : S.Value}:
  +env = P.environment(xs,ys,i,A.base(check,p,xs,ys,i))
  %body : {A.size(check,p,xs,ys,i,_) == D.result(H.policy(check,p),xs,ys,i) : S.Value}
  %mode : {G.execute(frame(check,tree),env,_) == D.result(_,xs,ys,i) : S.Value}
  invoke(check,q,xs,ys,i,tree,A.base(check,p,xs,ys,i),ok,done)

def normal(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  Ready(False{},p,xs,ys,i):
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  out => ({==},{==},child(False{},p,xs,ys,i,Z.tree(d,n),A.child(False{},d,n),p,{==},{==},{==},
    L.size(d,n,p,xs,ys,i,A.base(False{},p,xs,ys,i))))

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {G.eval(T.tree(),T.inputs(xs,ys,id),p) == R.result(p,xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  specialize(A.root(False{}),T.tree(),A.input(xs,ys,i),T.inputs(xs,ys,id),H.policy(False{},p),p,
    xs,ys,i,{==},{==},{==},run(False{},p,xs,ys,i,normal(p,xs,ys,i)))

def ready(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,allowed: E.Allowed(xs,ys,id)) ->
  Ready(True{},S.Exact{},xs,ys,S.bits64(id)):
  out =>
    +i = S.bits64(id)
    +out = out
    +ok = E.layout(xs,ys,id,allowed,out)
    +good = I.ready(xs,ys,i,out,ok)
    +s = I.fields(xs,ys)
    +d : Nat = 1n+S.rows(ys)
    +n : Nat = 1n+S.rows(xs)
    +p : S.Policy = S.Exact{}
    (F.inside(s,xs,ys,i,good),F.narrow(s,xs,ys,i,good),
      child(True{},p,xs,ys,i,Y.tree(d,n),A.child(True{},d,n),p,{==},{==},ok,
        J.size(xs,ys,i,A.base(True{},p,xs,ys,i),ok)))

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,allowed: E.Allowed(xs,ys,id)) ->
  {G.eval(K.enforce(T.tree(),Q.rules()),T.inputs(xs,ys,id),S.Exact{}) ==
   R.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  +p : S.Policy = S.Exact{}
  specialize(A.root(True{}),K.enforce(T.tree(),Q.rules()),A.input(xs,ys,i),T.inputs(xs,ys,id),H.policy(True{},p),p,
    xs,ys,i,{==},{==},{==},run(True{},p,xs,ys,i,ready(xs,ys,id,allowed)))
