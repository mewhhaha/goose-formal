import Base
import ./FlatScanArm.bend as A
import ./FlatScanArmContract.bend as C
import ./FlatScanArmSelected.bend as P
import ./FlatScanEntry.bend as E
import ./FlatScanField.bend as B
import ./FlatScanRule.bend as Z
import ./FlatScanVisit.bend as V
import ./Goose.bend as G
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as K

def Shape(+x: G.Expr) -> Data:
  {x == A.body(A.image(x),A.fixed(x),A.width(x),A.frame(x)) : G.Expr}

# The selected calls see the current receiver and the field's type
# index. They may change the receiver before the next field.
def Supplied(s: Bool,+x: G.Expr,p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+k: Nat,r: Z.Calls) -> Type:
  @+env: G.Env -> @owner: {G.lookup(env,0n) == E.record(xs,ys) : S.Value} ->
  @key: {G.lookup(env,34n) == S.word(k) : S.Value} ->
  @inside: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool} ->
    C.Replies(s,A.image(x),A.fixed(x),A.width(x),A.frame(x),p,env,xs,ys,k,r)

def branch(+s: Bool,+x: G.Expr,+p: S.Policy,+e: G.Env,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,
           +id: Nat,+next: Nat,+k: Nat,+r: Z.Calls,shape: Shape(x),
           inside: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool},
           calls: Supplied(s,x,p,xs,ys,k,r)) ->
  {B.branch(s,x,p,e,E.record(xs,ys),j,b,S.word(id),S.word(next),S.word(k)) ==
   P.issued(s,xs,Z.decide(k,next,b,r)) : S.Value}:
  +u = E.record(xs,ys)
  +env = B.env(e,u,j,b,S.word(id),S.word(next),S.word(k))
  +im = A.image(x)
  +fx = A.fixed(x)
  +wd = A.width(x)
  +fr = A.frame(x)
  +out = P.issued(s,xs,Z.decide(k,next,b,r))
  +body = A.body(im,fx,wd,fr)
  %Equal.sym(G.Expr,x,body,shape) :
    {B.branch(s,_,p,e,u,j,b,S.word(id),S.word(next),S.word(k)) == out : S.Value}
  Equal.trans(S.Value,B.branch(s,body,p,e,u,j,b,S.word(id),S.word(next),S.word(k)),
    A.answer(s,next,b,A.failed(s,im,fx,wd,fr,p,env,u,k)),out,
    A.expand(s,im,fx,wd,fr,p,e,u,j,b,id,next,k),
    C.step(s,im,fx,wd,fr,p,env,xs,ys,k,next,b,r,calls(env,{==},{==},inside)))

# Within the loop body a finished action is always a break. Successful
# termination is handled separately by the loop guard.
def Broke(a: Z.Action) -> Type:
  match a:
    case Z.Finished{j,b,ok,zs}: {ok == False{} : Bool}
    case _: Unit

def compared(+j: Nat,+b: Bool,+ys: K.Rows(),+inside: Bool,+equal: Bool) ->
  Broke(Bool.pick(Z.Action,inside,
    Bool.pick(Z.Action,equal,Z.More{j,True{},ys},Z.Finished{j,b,False{},ys}),Z.Fault{})):
  match inside equal:
    case False{} _: Unit{}
    case True{} True{}: Unit{}
    case True{} False{}: {==}

def broke(+k: Nat,+j: Nat,+b: Bool,+r: Z.Calls) -> Broke(Z.decide(k,j,b,r)):
  match r:
    case Z.Failed{}: Unit{}
    case Z.Image{a}: Unit{}
    case Z.Unfixed{a,u}: {==}
    case Z.Region{a,u,w,t}: {==}
    case Z.Frame{a,u,t,w,+d}:
      +i = Z.element(d,k)
      compared(j,b,d,Nat.is_lt(i,S.rows(d)),Nat.is_eq(w,S.cell(S.row_at(d,i),7n)))

def index(xs: K.Rows(),j: Nat) -> Nat:
  D.wide(Z.row(xs,j),10n)

def Want(s: Bool,x: G.Expr,p: S.Policy,m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),j: Nat,r: Z.Route) -> Type:
  match r:
    case Z.Reference{}:
      +k = index(xs,j)
      Supplied(s,x,p,xs,ys,k,Z.calls(m,xs,ys,k))
    case _: Unit

def Issued(s: Bool,xs: K.Rows(),v: S.Value,+a: Z.Action) -> Type:
  {v == P.issued(s,xs,a) : S.Value} & Broke(a)

def read(+s: Bool,+x: G.Expr,+p: S.Policy,+e: G.Env,+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),
         +j: Nat,+b: Bool,+v: S.Value,+r: Z.Route,
         moved: V.Reached(s,xs,ys,V.next(xs,j),b,V.call(s,x,p,e,xs,ys,j,b,S.link(True{},j),Z.row(xs,j)),
                  V.live(ys,Z.row(xs,j)),v,r),
         shape: Shape(x),required: Want(s,x,p,m,xs,ys,j,r)) ->
  Issued(s,xs,v,Z.select(m,xs,ys,j,b,r)):
  match r:
    case Z.EndScan{}:
      Empty.absurd(Issued(s,xs,v,Z.select(m,xs,ys,j,b,Z.EndScan{})),moved)
    case Z.Invalid{}: (moved,Unit{})
    case Z.Skip{}: (moved,Unit{})
    case Z.Stop{}: (moved,{==})
    case Z.Reference{}:
      (visited,inside) = moved
      +k = index(xs,j)
      +next = V.next(xs,j)
      +id = S.link(True{},j)
      +calls = Z.calls(m,xs,ys,k)
      +a = Z.decide(k,next,b,calls)
      +call = V.call(s,x,p,e,xs,ys,j,b,id,Z.row(xs,j))
      (Equal.trans(S.Value,v,call,P.issued(s,xs,a),visited,branch(s,x,p,e,xs,ys,j,b,id,next,k,calls,shape,inside,required)),
       broke(k,next,b,calls))
