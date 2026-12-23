import Base
import ./Capture.bend as T
import ./Goose.bend as G
import ./Model.bend as Model
import ./Semantics.bend as S

# A cursor walk followed by more statements. The guard, link and
# continuation are taken from the captured tree. The continuation sees
# the cursor at the exit, on the visit whose test failed.
type Part is Data:
  Test{}
  Link{}
  Rest{}

def pick(p: Part, test: G.Expr, link: G.Expr, rest: G.Expr) -> G.Expr:
  match p:
    case Test{}: test
    case Link{}: link
    case Rest{}: rest

def find(e: G.Expr, p: Part) -> G.Expr:
  match e:
    case G.Block{x}: find(x,p)
    case G.If{_,_,no}: find(no,p)
    case G.Let{slot,init,G.Walk{r,t,s,guard,stop,found,load,finish}}: pick(p,guard,load,finish)
    case _: G.Abort{}

def part(p: Part) -> G.Expr:
  find(T.tree(),p)

def loop(n: Nat) -> G.Expr:
  G.walk(n,2n,part(Test{}),G.Boolean{False{}},G.Abort{},part(Link{}),part(Rest{}))

def at(p: Part, env: G.Env, v: S.Value) -> S.Value:
  G.execute(part(p),G.Bind{2n,v,env},S.Exact{})

def round(+env: G.Env, +v: S.Value, next: S.Value) -> S.Value:
  S.choose(at(Test{},env,v),S.seq(at(Link{},env,v),next),at(Rest{},env,v))

def one(+n: Nat, +env: G.Env, +v: S.Value, p: S.Policy) ->
  {G.execute(loop(1n+n),G.Bind{2n,v,env},p) ==
   round(env,v,G.execute(loop(n),G.Bind{2n,at(Link{},env,v),G.Bind{2n,v,env}},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def translate(n: Nat, +env: G.Env, +v: S.Value, +p: S.Policy) ->
  {G.execute(loop(n),G.Bind{2n,v,env},p) == Model.walk(n,G.lookup(env,0n),G.lookup(env,1n),v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %translate(k,G.Bind{2n,v,env},at(Link{},env,v),p) :
        {G.execute(loop(1n+k),G.Bind{2n,v,env},p) == round(env,v,_) : S.Value}
      one(k,env,v,p)
