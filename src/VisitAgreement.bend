import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C

# Locate the tail loop after declarations and early returns. The
# concrete proofs check these suggested decompositions against C.tree().
def find(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{x}: find(x)
    case G.Let{_,_,rest}: find(rest)
    case G.If{_,_,rest}: find(rest)
    case G.Ranked{_,_,_,x}: x
    case _: G.Abort{}

def body() -> G.Expr:
  find(C.tree())

def loop(n: Nat, links: Nat) -> G.Expr:
  G.descend(n,links,body())

# A loop can have a back edge in either arm. A return has no
# continuation. Follow just the let bindings that reach the edge.
def advances(t: G.Expr) -> Bool:
  match t:
    case G.Recur{}: True{}
    case G.Let{_,_,rest}: advances(rest)
    case G.If{_,yes,no}: Bool.or(advances(yes),advances(no))
    case _: False{}

def frame(t: G.Expr, +env: G.Env, +last: Bool) -> G.Env:
  match t:
    case G.Block{x}: frame(x,env,last)
    case G.Let{slot,rhs,rest}:
      frame(rest,G.Bind{slot,G.execute(rhs,env,S.Exact{}),env},last)
    case G.If{_,+yes,+no}:
      Bool.pick(G.Env,Bool.and(advances(yes),Bool.not(Bool.and(last,advances(no)))),
        frame(yes,env,last),frame(no,env,last))
    case _: env

def start(env: G.Env) -> G.Env:
  frame(C.tree(),env,False{})

def back(env: G.Env) -> G.Env:
  frame(body(),env,False{})

# Name 64 stands for the result of the next visit. The one-step
# equality must still reduce for the original code under both policies.
def round(env: G.Env, more: S.Value) -> S.Value:
  G.execute(G.plug(body(),0n,G.Name{64n}),G.Bind{64n,more,env},S.Exact{})

def prefix(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{x}: G.Block{prefix(x)}
    case G.Let{slot,rhs,rest}: G.Let{slot,rhs,prefix(rest)}
    case G.If{test,yes,no}: G.If{test,yes,prefix(no)}
    case G.Ranked{_,_,_,_}: G.Name{64n}
    case other: other

def before(env: G.Env, more: S.Value) -> S.Value:
  G.execute(prefix(C.tree()),G.Bind{64n,more,env},S.Exact{})

# A continue can skip a binding that is live at the other back
# edge. Give the two inductive results separate names, even when
# the next cursor has the same value.
def other(env: G.Env) -> G.Env:
  frame(body(),env,True{})

def split(t: G.Expr) -> G.Expr:
  match t:
    case G.Let{slot,rhs,rest}: G.Let{slot,rhs,split(rest)}
    case G.If{+test,+yes,+no}:
      Bool.pick(G.Expr,Bool.and(advances(yes),advances(no)),
        G.If{test,G.plug(yes,0n,G.Name{64n}),G.plug(no,0n,G.Name{65n})},
        G.If{test,split(yes),split(no)})
    case other: other

def forks(env: G.Env, first: S.Value, last: S.Value) -> S.Value:
  G.execute(split(body()),G.Bind{64n,first,G.Bind{65n,last,env}},S.Exact{})
