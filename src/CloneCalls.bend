import Base
import ./Goose.bend as G
import ./ImageTypeFrame.bend as I
import ./ImageTypeRule.bend as X
import ./CloneGraph.bend as H
import ./CloneImageCalls.bend as Y
import ./CloneImageSource.bend as J
import ./Semantics.bend as S

def policy(check: Bool,p: S.Policy) -> S.Policy:
  Bool.pick(S.Policy,check,S.Exact{},p)

def image(check: Bool,depth: Nat,links: Nat) -> G.Expr:
  match check:
    case False{}: J.classify(depth,links)
    case True{}: Y.checked(depth,links)

# Relate the program and policy before running either interpreter.
# This keeps conversion independent of the size of the nested bodies.
def adapt(+code: G.Expr,+p: S.Policy,+actual: G.Expr,+q: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
          program: {actual == code : G.Expr},policy: {q == p : S.Policy},
          same: {G.execute(actual,I.input(xs,ys,i,env),q) == X.result(q,xs,ys,i) : S.Value}) ->
  {G.execute(code,I.input(xs,ys,i,env),p) == X.result(p,xs,ys,i) : S.Value}:
  %program : {G.execute(_,I.input(xs,ys,i,env),p) == X.result(p,xs,ys,i) : S.Value}
  %policy : {G.execute(actual,I.input(xs,ys,i,env),_) == X.result(_,xs,ys,i) : S.Value}
  same

def searched(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
             +ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
             out: {X.outside(i,ys) == False{} : Bool},ok: {Bool.pick(Bool,check,H.call(xs,ys,i),True{}) == True{} : Bool}) ->
  {G.execute(image(check,1n+S.rows(ys),1n+S.rows(xs)),I.input(xs,ys,i,env),policy(check,p)) ==
   X.result(policy(check,p),xs,ys,i) : S.Value}:
  match check:
    case False{}:
      +d : Nat = 1n+S.rows(ys)
      +n : Nat = 1n+S.rows(xs)
      adapt(image(False{},d,n),policy(False{},p),J.classify(d,n),p,xs,ys,i,env,{==},{==},J.source(p,xs,ys,i,env))
    case True{}:
      +out = out
      +d : Nat = 1n+S.rows(ys)
      +n : Nat = 1n+S.rows(xs)
      adapt(image(True{},d,n),policy(True{},p),Y.checked(d,n),S.Exact{},xs,ys,i,env,{==},{==},
        Y.source(xs,ys,i,env,out,ok))
