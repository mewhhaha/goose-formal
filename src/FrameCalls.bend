import Base
import ./BINDINGS.bend as BND
import ./FrameCode.bend as F
import ./Goose.bend as G
import ./Semantics.bend as S
import ./TailRule.bend as U

# The six nested calls of the body. Each source call runs in a fresh frame
# on top of the caller's environment, after its arguments are evaluated.
def frame(+check: U.Mode,types: Nat,nodes: Nat,k: Nat,e: G.Expr,owner: Nat,id: Nat,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  S.seq(r,S.seq(i,G.execute(F.callee(check,types,nodes,k,e),G.Bind{id,i,G.Bind{owner,r,env}},U.policy(check))))

def image(m: F.Mode,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  match m:
    case F.Model{}: BND.frame_model_image(r,i)
    case F.Source{c,n,l}: frame(c,n,l,BND.call(1n),BND.frame_image(),BND.at(3n),BND.at(4n),env,r,i)

def run(m: F.Mode,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  match m:
    case F.Model{}: BND.frame_model_run(r,i)
    case F.Source{c,n,l}: frame(c,n,l,BND.call(9n),BND.frame_run(),BND.at(42n),BND.at(43n),env,r,i)

def root(m: F.Mode,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  match m:
    case F.Model{}: BND.frame_model_root(r,i)
    case F.Source{c,n,l}: frame(c,n,l,BND.call(5n),BND.frame_root(),BND.at(23n),BND.at(24n),env,r,i)

def tail(m: F.Mode,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  match m:
    case F.Model{}: BND.frame_model_tail(r,i)
    case F.Source{c,n,l}: frame(c,n,l,BND.call(12n),BND.frame_tail(),BND.at(67n),BND.at(68n),env,r,i)

def region(m: F.Mode,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  match m:
    case F.Model{}: BND.frame_model_width(r,i)
    case F.Source{c,n,l}: frame(c,n,l,BND.call(15n),BND.frame_width(),BND.at(102n),BND.at(103n),env,r,i)

def prepare(m: F.Mode,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  match m:
    case F.Model{}: BND.frame_model_prepare(r,i)
    case F.Source{c,n,l}: frame(c,n,l,BND.call(7n),BND.frame_prepare(),BND.at(31n),BND.at(32n),env,r,i)
