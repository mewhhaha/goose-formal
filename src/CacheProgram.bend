import Base
import ./CacheSource.bend as A
import ./CacheRound.bend as C
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Bits.bend as B

def before(n: Nat, program: G.Expr, rest: G.Expr) -> G.Expr:
  match n program:
    case 0n _: rest
    case 1n+i G.Let{k,x,y}: G.Let{k,x,before(i,y,rest)}
    case _ _: G.Abort{}

def after(n: Nat, program: G.Expr) -> G.Expr:
  match n program:
    case 0n e: e
    case 1n+i G.Let{k,x,y}: after(i,y)
    case _ _: G.Abort{}

def body(block: G.Expr) -> G.Expr:
  match block:
    case G.Block{x}: x
    case _: G.Abort{}

def middle(+slot: Nat,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,env: G.Env) -> G.Env:
  +ab = S.sum(64n,a,b)
  +cd = S.sum(64n,c,d)
  +mb = B.exclusive(64n,C.rotate(b,13n,51n),ab)
  +ra = C.rotate(ab,32n,32n)
  G.Bind{slot,A.middle(a,b,c,d,e),
  G.Bind{slot,A.state(ra,mb,cd,d,e),
  G.Bind{slot,A.state(ra,mb,c,d,e),
  G.Bind{slot,A.state(ab,mb,c,d,e),
  G.Bind{slot,A.state(ab,b,c,d,e),env}}}}}

def apply(+code: G.Expr,+env: G.Env,+p: S.Policy,+split: G.Expr,+before: G.Env,+v: S.Value,
          quote: {G.Block{split} == G.prepare(code,env) : G.Expr},
          given: {before == env : G.Env}, proof: {G.execute(split,before,p) == v : S.Value}) ->
  {G.eval(code,env,p) == v : S.Value}:
  %quote : {G.execute(_,env,p) == v : S.Value}
  %given : {G.execute(split,_,p) == v : S.Value}
  proof

def executed(+code: G.Expr,+env: G.Env,+p: S.Policy,+split: G.Expr,+v: S.Value,
          quote: {G.Block{split} == code : G.Expr}, proof: {G.execute(split,env,p) == v : S.Value}) ->
  {G.execute(code,env,p) == v : S.Value}:
  %quote : {G.execute(_,env,p) == v : S.Value}
  proof

# These are ordinary instruction constructors. Equality with the
# independent capture checks the value snapshot, call and both stores.
def word(+s: Nat, value: Nat, +local: Nat, receiver: Nat, index: Nat, target: G.Expr) -> G.Expr:
  G.Block{G.Let{local,G.WrapU64{G.Name{value}},
    G.Let{s,G.Update{s,3n,G.Binary{S.BitXor{64n},G.Member{s,3n},G.Name{local}}},
    G.Let{s,G.Call{index,G.Let{receiver,G.Name{s},target}},
    G.Let{s,G.Update{s,0n,G.Binary{S.BitXor{64n},G.Member{s,0n},G.Name{local}}},
    G.Update{s,4n,G.Binary{S.WrapAdd{64n},G.Member{s,4n},G.Integer{1n}}}}}}}}
