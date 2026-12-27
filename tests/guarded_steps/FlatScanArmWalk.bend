import Base
import ./FlatScanArmBridge.bend as B
import ./FlatScanArmSelected.bend as P
import ./FlatScanField.bend as A
import ./FlatScanFold.bend as F
import ./FlatScanRule.bend as Z
import ./FlatScanVisit.bend as V
import ./FlatScanWalk.bend as H
import ./Goose.bend as G
import ./Semantics.bend as S
import ./TailRule.bend as K

# A selected call must agree on the current rows. Require a later
# call only if the current field continues the loop. The induction
# parameter counts visits, including the final negative cursor.
def Ready(+s: Bool,n: Nat,+m: K.Mode,+x: G.Expr,+p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,b: Bool) -> Type:
  match n:
    case 0n: Unit
    case 1n++k:
      B.Want(s,x,p,m,xs,ys,j,Z.route(xs,ys,j)) &
      (@+zs: K.Rows() -> @+l: Nat -> @+a: Bool ->
       @more: {Z.step(m,xs,ys,j,b) == Z.More{l,a,zs} : Z.Action} ->
       Ready(s,k,m,x,p,xs,zs,l,a))

def Next(+s: Bool,+n: Nat,+m: K.Mode,+x: G.Expr,+p: S.Policy,+xs: K.Rows(),i: Nat) -> Type:
  @+ys: K.Rows() -> @+j: Nat -> @+b: Bool -> @+c: F.Context -> @ok: Ready(s,n,m,x,p,xs,ys,j,b) ->
  {F.actual(s,n,A.code(x),p,c,xs,ys,i,j,b) == F.value(s,xs,Z.walk(n,m,xs,ys,j,b)) : S.Value}

def Follow(s: Bool,n: Nat,m: K.Mode,x: G.Expr,p: S.Policy,xs: K.Rows(),r: Z.Action) -> Type:
  @+zs: K.Rows() -> @+l: Nat -> @+a: Bool -> @more: {r == Z.More{l,a,zs} : Z.Action} ->
    Ready(s,n,m,x,p,xs,zs,l,a)

def resume(+n: Nat,+m: K.Mode,+xs: K.Rows(),a: Z.Action) -> Z.Action:
  Z.resume(a,+zs => +l => +r => Z.walk(n,m,xs,zs,l,r))

def advance(+s: Bool,+n: Nat,+m: K.Mode,+x: G.Expr,+p: S.Policy,+e: G.Env,+xs: K.Rows(),+i: Nat,+r: Z.Action,
            broke: B.Broke(r),later: Follow(s,n,m,x,p,xs,r),tail: Next(s,n,m,x,p,xs,i)) ->
  {F.after(s,n,A.code(x),p,e,i,P.issued(s,xs,r)) == F.value(s,xs,resume(n,m,xs,r)) : S.Value}:
  match r:
    case Z.Fault{}: H.failed(s,n,A.code(x),p,e,i)
    case Z.Finished{+j,+b,+ok,+zs}:
      +v = F.reply(s,xs,zs,j,b,True{})
      %Equal.sym(Bool,ok,False{},broke) :
        {F.after(s,n,A.code(x),p,e,i,v) == F.answer(s,xs,zs,j,b,_) : S.Value}
      F.stop(s,n,A.code(x),p,e,xs,zs,i,j,b)
    case Z.More{+j,+b,+zs}:
      +v = F.reply(s,xs,zs,j,b,False{})
      +out = F.value(s,xs,Z.walk(n,m,xs,zs,j,b))
      +c : F.Context = F.Resumed{G.Bind{195n,v,e}}
      Equal.trans(S.Value,F.after(s,n,A.code(x),p,e,i,v),F.actual(s,n,A.code(x),p,c,xs,zs,i,j,b),out,
        F.again(s,n,A.code(x),p,e,xs,zs,i,j,b),tail(zs,j,b,c,later(zs,j,b,{==})))

def use(+s: Bool,+n: Nat,+m: K.Mode,+x: G.Expr,+p: S.Policy,+e: G.Env,+xs: K.Rows(),+i: Nat,+v: S.Value,+a: Z.Action,
        issued: B.Issued(s,xs,v,a),later: Follow(s,n,m,x,p,xs,a),tail: Next(s,n,m,x,p,xs,i)) ->
  {F.after(s,n,A.code(x),p,e,i,v) == F.value(s,xs,resume(n,m,xs,a)) : S.Value}:
  (same,broke) = issued
  +out = F.value(s,xs,resume(n,m,xs,a))
  %Equal.sym(S.Value,v,P.issued(s,xs,a),same) : {F.after(s,n,A.code(x),p,e,i,_) == out : S.Value}
  advance(s,n,m,x,p,e,xs,i,a,broke,later,tail)

def Check(+s: Bool,+n: Nat,+m: K.Mode,+x: G.Expr,+p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,b: Bool,+r: Z.Route) -> Type:
  B.Want(s,x,p,m,xs,ys,j,r) & Follow(s,n,m,x,p,xs,Z.select(m,xs,ys,j,b,r))

def step(+s: Bool,+n: Nat,+m: K.Mode,+x: G.Expr,+p: S.Policy,+e: G.Env,+xs: K.Rows(),+ys: K.Rows(),
         +i: Nat,+j: Nat,+b: Bool,+v: S.Value,+go: Bool,+r: Z.Route,
         moved: V.Reached(s,xs,ys,V.next(xs,j),b,V.call(s,x,p,e,xs,ys,j,b,S.link(True{},j),Z.row(xs,j)),
                  V.live(ys,Z.row(xs,j)),v,r),
         shape: B.Shape(x),ok: Check(s,n,m,x,p,xs,ys,j,b,Bool.pick(Z.Route,go,r,Z.EndScan{})),
         tail: Next(s,n,m,x,p,xs,i)) ->
  H.Done(s,n,x,p,e,xs,ys,i,j,b,v,go,H.resume(n,m,xs,ys,j,b,Bool.pick(Z.Route,go,r,Z.EndScan{}))):
  match go:
    case False{}: {==}
    case True{}:
      (required,later) = ok
      use(s,n,m,x,p,e,xs,i,v,Z.select(m,xs,ys,j,b,r),
        B.read(s,x,p,e,m,xs,ys,j,b,v,r,moved,shape,required),later,tail)

def turn(+s: Bool,+n: Nat,+m: K.Mode,+x: G.Expr,+p: S.Policy,+c: F.Context,+xs: K.Rows(),+ys: K.Rows(),
         +i: Nat,+j: Nat,+b: Bool,+v: S.Value,
         moved: V.Reached(s,xs,ys,V.next(xs,j),b,
                  V.call(s,x,p,F.scope(c,xs,ys,j,b),xs,ys,j,b,S.link(True{},j),Z.row(xs,j)),
                  V.live(ys,Z.row(xs,j)),v,V.enter(xs,ys,j)),
         shape: B.Shape(x),tail: Next(s,n,m,x,p,xs,i)) ->
  @ok: Ready(s,1n+n,m,x,p,xs,ys,j,b) ->
  {F.turn(s,n,A.code(x),p,F.scope(c,xs,ys,j,b),xs,ys,i,j,b,v) ==
    F.value(s,xs,Z.walk(1n+n,m,xs,ys,j,b)) : S.Value}:
  +e = F.scope(c,xs,ys,j,b)
  +a = Bool.pick(Z.Route,F.test(j),V.enter(xs,ys,j),Z.EndScan{})
  %Equal.sym(Z.Route,Z.route(xs,ys,j),a,V.gate(xs,ys,j)) :
    @ok: Check(s,n,m,x,p,xs,ys,j,b,_) ->
    H.Done(s,n,x,p,e,xs,ys,i,j,b,v,F.test(j),H.resume(n,m,xs,ys,j,b,_))
  ok => step(s,n,m,x,p,e,xs,ys,i,j,b,v,F.test(j),V.enter(xs,ys,j),moved,shape,ok,tail)

def induction(+s: Bool,+n: Nat,+m: K.Mode,+x: G.Expr,+p: S.Policy,+xs: K.Rows(),+i: Nat,+shape: B.Shape(x)) ->
  Next(s,n,m,x,p,xs,i):
  match s n:
    case True{} 0n: +ys => +j => +b => +c => ok => {==}
    case False{} 0n: +ys => +j => +b => +c => ok => {==}
    case +source 1n++k:
      +ys => +j => +b => +c => ok =>
        +e = F.scope(c,xs,ys,j,b)
        +v = F.move(source,A.code(x),p,e,xs,ys,i,j,b)
        +a = F.actual(source,1n+k,A.code(x),p,c,xs,ys,i,j,b)
        +u = F.turn(source,k,A.code(x),p,e,xs,ys,i,j,b,v)
        +out = F.value(source,xs,Z.walk(1n+k,m,xs,ys,j,b))
        Equal.trans(S.Value,a,u,out,F.unroll(source,k,A.code(x),p,c,xs,ys,i,j,b),
          turn(source,k,m,x,p,c,xs,ys,i,j,b,v,V.reached(source,x,p,c,xs,ys,i,j,b),shape,
            induction(source,k,m,x,p,xs,i,shape))(ok))
