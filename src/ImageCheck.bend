import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Contracts.bend as K
import ./Requires.bend as T
import ./Semantics.bend as S
import ./ScheduleOrder.bend as O
import ./LayoutLift.bend as L
import ./SizeClass.bend as D
import ./ImageGraph.bend as H
import ./ImageRule.bend as I
import ./ImageAgreement.bend as P

# The guard is evaluated at the child's key with a fresh contract
# budget. Its successful arm keeps the smaller execution budget.
def marked(child: G.Expr) -> G.Expr:
  G.If{G.RankedImage{N.image_owner(),5n,4n,N.image_id(),H.shape(),H.arrays()},child,G.Abort{}}

def body() -> G.Expr:
  K.enforce(P.body(N.image()),T.rules())

def code(d: Nat,links: Nat) -> G.Expr:
  G.descend(d,links,body())

def region(+links: Nat,+child: G.Expr) ->
  {P.upper(S.Exact{},G.Block{G.plug(body(),links,child)}) ==
    P.extend(P.upper(S.Exact{},marked(child)),P.walk(S.Exact{},links,marked(child))) : P.Query()}:
  {==}

def Same(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
           +x: G.Expr,+y: G.Expr) -> Data:
  {P.upper(S.Exact{},x,P.owner(xs,ys),S.word(i),env) == P.upper(S.Exact{},y,P.owner(xs,ys),S.word(i),env) : S.Value}

def Calls(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+x: G.Expr,+y: G.Expr) -> Type:
  @+i: Nat -> @+env: G.Env -> @ok: {H.valid(s,xs,ys,D.At{i}) == True{} : Bool} ->
  Same(xs,ys,i,env,x,y)

def proven(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+x: G.Expr,+y: G.Expr,
           fit: {O.fits(s,I.plan(xs,ys)) == True{} : Bool},ih: Calls(s,xs,ys,x,y)) ->
  Calls(s,xs,ys,marked(x),y):
  +i => +env => +ok =>
    +yes = L.image(s,I.plan(xs,ys),xs,ys,D.At{i},fit,ok)
    +r = P.owner(xs,ys)
    %Equal.sym(Bool,H.allowed(xs,ys,i),True{},yes) :
      {S.choose(S.bit(_),P.upper(S.Exact{},x,r,S.word(i),env),S.Fault{}) ==
        P.upper(S.Exact{},y,r,S.word(i),env) : S.Value}
    ih(i,env,ok)

def Paths(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+x: G.Expr,+y: G.Expr) -> Type:
  @+at: D.Cursor -> @+env: G.Env -> @ok: {H.valid(s,xs,ys,at) == True{} : Bool} ->
  @r: {G.lookup(env,N.image_owner()) == P.owner(xs,ys) : S.Value} ->
  @k: {G.lookup(env,N.image_cursor()) == D.index(at) : S.Value} ->
  {P.walk(S.Exact{},n,x,env) == P.walk(S.Exact{},n,y,env) : S.Value}
