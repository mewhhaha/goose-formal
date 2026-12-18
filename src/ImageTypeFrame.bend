import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S
import ./ImageTypeExpr.bend as X
import ./SizePlan.bend as P
import ./ImageAgreement.bend as Y

# Separate the two unrolled programs from the caller. Agreement with
# G.prepare is checked on the actual capture, including all slot names.
def plug(e: G.Expr,+size: G.Expr,+image: G.Expr) -> G.Expr:
  match e:
    case G.Ranked{owner,_,_,_}: Bool.pick(G.Expr,Nat.is_eq(owner,N.size_owner()),size,image)
    case G.Block{x}: G.Block{plug(x,size,image)}
    case G.Let{i,x,y}: G.Let{i,plug(x,size,image),plug(y,size,image)}
    case G.If{t,x,y}: G.If{t,plug(x,size,image),plug(y,size,image)}
    case G.Share{x}: G.Share{plug(x,size,image)}
    case G.Pair{x,y}: G.Pair{plug(x,size,image),y}
    case G.Binary{op,x,y}: G.Binary{op,x,plug(y,size,image)}
    case G.Call{i,x}: G.Call{i,plug(x,size,image)}
    case other: other

def caller(size: G.Expr,image: G.Expr) -> G.Expr:
  plug(N.classify(),size,image)

def input(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,env: G.Env) -> G.Env:
  G.Bind{N.type_id(),S.word(i),G.Bind{N.type_owner(),P.input(xs,ys),env}}

def base(p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,env: G.Env) -> G.Env:
  G.Bind{N.type_answer(),S.bit(False{}),G.Bind{N.type_kind(),X.kind(ys,i),
    G.Bind{N.type_hit(),X.read(p,ys,i),input(xs,ys,i,env)}}}

def child(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,env: G.Env,code: G.Expr) -> S.Value:
  G.execute(code,P.environment(xs,ys,i,base(p,xs,ys,i,env)),p)

def search(+p: S.Policy,+i: Nat,+env: G.Env,+code: G.Expr) -> X.Search():
  +v => +r => Y.upper(p,code,r,S.word(i),G.Bind{N.type_owner(),r,G.Bind{N.type_pair(),v,env}})

def execute(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+a: G.Expr,+b: G.Expr) ->
  {G.execute(caller(a,b),input(xs,ys,i,env),p) ==
    X.run(p,xs,ys,i,child(p,xs,ys,i,env,a),search(p,i,base(p,xs,ys,i,env),b)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}
