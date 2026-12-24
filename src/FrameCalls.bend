import Base
import ./Capture.bend as C
import ./FrameCode.bend as F
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./TailRule.bend as U

# The six nested calls of the body. Each source call runs in a fresh frame
# on top of the caller's environment, after its arguments are evaluated.
def frame(+check: U.Mode,types: Nat,nodes: Nat,k: Nat,e: G.Expr,owner: Nat,id: Nat,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  S.seq(r,S.seq(i,G.execute(F.callee(check,types,nodes,k,e),G.Bind{id,i,G.Bind{owner,r,env}},U.policy(check))))

def image(m: F.Mode,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  match m:
    case F.Model{}: M.callee0(r,i)
    case F.Source{c,n,l}: frame(c,n,l,1n,C.body1(),3n,4n,env,r,i)

def run(m: F.Mode,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  match m:
    case F.Model{}: M.callee1(r,i)
    case F.Source{c,n,l}: frame(c,n,l,9n,C.body9(),42n,43n,env,r,i)

def root(m: F.Mode,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  match m:
    case F.Model{}: M.callee2(r,i)
    case F.Source{c,n,l}: frame(c,n,l,5n,C.body5(),23n,24n,env,r,i)

def tail(m: F.Mode,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  match m:
    case F.Model{}: M.callee3(r,i)
    case F.Source{c,n,l}: frame(c,n,l,12n,C.body12(),67n,68n,env,r,i)

def region(m: F.Mode,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  match m:
    case F.Model{}: M.callee4(r,i)
    case F.Source{c,n,l}: frame(c,n,l,15n,C.body15(),102n,103n,env,r,i)

def prepare(m: F.Mode,env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  match m:
    case F.Model{}: M.callee5(r,i)
    case F.Source{c,n,l}: frame(c,n,l,7n,C.body7(),31n,32n,env,r,i)
