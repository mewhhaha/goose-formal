import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C

# Extract the loop components from the checked tree. A leading
# rejection (negative key) runs outside the table walk.
def loop(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.If{test,early,G.Let{slot,seed,w}}}: w
    case G.Block{G.Let{slot,seed,w}}: w
    case _: G.Abort{}

def index(t: G.Expr) -> Nat:
  match t:
    case G.Walk{r,t,s,test,stop,found,step,finish}: s
    case _: 0n

def part(t: G.Expr, k: Nat) -> G.Expr:
  match t:
    case G.Walk{r,t,s,test,stop,found,step,finish}:
      match k:
        case 0n: test
        case 1n: stop
        case 2n: found
        case 3n: step
        case _: finish
    case _: G.Abort{}

def code(k: Nat) -> G.Expr:
  part(loop(C.tree()),k)

def push(v: S.Value, e: G.Env) -> G.Env:
  G.Bind{index(loop(C.tree())),v,e}

def eval(n: Nat, e: G.Env, v: S.Value, p: S.Policy) -> S.Value:
  term = G.walk(n,index(loop(C.tree())),code(0n),code(1n),code(2n),code(3n),code(4n))
  G.execute(term,push(v,e),p)

def strict(ok: Bool, +x: Nat, f: @+v:S.Value -> S.Value) ->
  {S.bind(S.checked(ok,x),f) == S.seq(S.checked(ok,x),f(S.word(x))) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

# The captured test and result may name the same immutable row.
# An unsuccessful read propagates before either branch can continue.
def share(+row: S.Value, +test: S.Value, +found: S.Value, rest: S.Value) ->
  {S.choose(S.seq(row,test),S.seq(row,found),rest) == S.seq(row,S.choose(test,found,rest)) : S.Value}:
  match row:
    case S.Fault{}: {==}
    case S.Good{a}: {==}

def binding(t: G.Expr) -> G.Expr:
  match t:
    case G.Let{slot,row,action}: row
    case _: G.Boolean{True{}}

def inner(t: G.Expr, +e: G.Env) -> S.Value:
  match t:
    case G.Let{slot,row,action}:
      G.execute(action,G.Bind{slot,G.execute(row,e,S.Exact{}),e},S.Exact{})
    case term: G.execute(term,e,S.Exact{})
