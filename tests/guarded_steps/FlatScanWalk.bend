import Base
import ./FlatScanField.bend as A
import ./FlatScanFold.bend as F
import ./FlatScanRule.bend as Z
import ./FlatScanVisit.bend as V
import ./Goose.bend as G
import ./Semantics.bend as S
import ./TailRule.bend as K

# Require no reference only along the part actually visited.
# A break may leave an arbitrary suffix, including invalid links.
def allowed(route: Z.Route,tail: Bool) -> Bool:
  match route:
    case Z.Reference{}: False{}
    case Z.Skip{}: tail
    case _: True{}

def simple(n: Nat,+xs: K.Rows(),+ys: K.Rows(),+j: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n+k: allowed(Z.route(xs,ys,j),simple(k,xs,ys,V.next(xs,j)))

def Holds(b: Bool) -> Type:
  Bool.pick(Type,b,Unit,Empty)

def resume(+n: Nat,+mode: K.Mode,+xs: K.Rows(),ys: K.Rows(),j: Nat,b: Bool,r: Z.Route) -> Z.Action:
  Z.resume(Z.select(mode,xs,ys,j,b,r),+zs => +l => +a => Z.walk(n,mode,xs,zs,l,a))

def Done(+s: Bool,n: Nat,x: G.Expr,p: S.Policy,e: G.Env,+xs: K.Rows(),ys: K.Rows(),i: Nat,j: Nat,b: Bool,
         v: S.Value,go: Bool,a: Z.Action) -> Type:
  {S.choose(S.bit(go),F.after(s,n,A.code(x),p,e,i,v),F.answer(s,xs,ys,j,b,True{})) == F.value(s,xs,a) : S.Value}

def Rest(+s: Bool,+n: Nat,mode: K.Mode,x: G.Expr,p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),i: Nat,+j: Nat,+b: Bool) -> Type:
  @+c: F.Context -> @ok: Holds(simple(n,xs,ys,j)) ->
  {F.actual(s,n,A.code(x),p,c,xs,ys,i,j,b) == F.value(s,xs,Z.walk(n,mode,xs,ys,j,b)) : S.Value}

def failed(+s: Bool,+n: Nat,+x: G.Expr,+p: S.Policy,+e: G.Env,+i: Nat) ->
  {F.after(s,n,x,p,e,i,S.Fault{}) == S.Fault{} : S.Value}:
  match s:
    case True{}: {==}
    case False{}: {==}

def step(+s: Bool,+n: Nat,+mode: K.Mode,+x: G.Expr,+p: S.Policy,+e: G.Env,+xs: K.Rows(),+ys: K.Rows(),
         +i: Nat,+j: Nat,+b: Bool,+v: S.Value,+go: Bool,+r: Z.Route,
         moved: V.Observed(s,xs,ys,V.next(xs,j),b,v,r),
         ok: Holds(allowed(Bool.pick(Z.Route,go,r,Z.EndScan{}),simple(n,xs,ys,V.next(xs,j)))),
         rest: Rest(s,n,mode,x,p,xs,ys,i,V.next(xs,j),b)) ->
  Done(s,n,x,p,e,xs,ys,i,j,b,v,go,resume(n,mode,xs,ys,j,b,Bool.pick(Z.Route,go,r,Z.EndScan{}))):
  match go r:
    case False{} _: {==}
    case True{} Z.EndScan{}:
      Empty.absurd(Done(s,n,x,p,e,xs,ys,i,j,b,v,True{},resume(n,mode,xs,ys,j,b,Z.EndScan{})),moved)
    case True{} Z.Reference{}:
      Empty.absurd(Done(s,n,x,p,e,xs,ys,i,j,b,v,True{},resume(n,mode,xs,ys,j,b,Z.Reference{})),ok)
    case True{} Z.Invalid{}:
      %Equal.sym(S.Value,v,S.Fault{},moved) :
        {F.after(s,n,A.code(x),p,e,i,_) == S.Fault{} : S.Value}
      failed(s,n,A.code(x),p,e,i)
    case True{} Z.Stop{}:
      +k = V.next(xs,j)
      %Equal.sym(S.Value,v,F.reply(s,xs,ys,k,b,True{}),moved) :
        {F.after(s,n,A.code(x),p,e,i,_) == F.answer(s,xs,ys,k,b,False{}) : S.Value}
      F.stop(s,n,A.code(x),p,e,xs,ys,i,k,b)
    case True{} Z.Skip{}:
      +k = V.next(xs,j)
      +u = F.reply(s,xs,ys,k,b,False{})
      +out = F.value(s,xs,Z.walk(n,mode,xs,ys,k,b))
      +c : F.Context = F.Resumed{G.Bind{195n,u,e}}
      %Equal.sym(S.Value,v,u,moved) : {F.after(s,n,A.code(x),p,e,i,_) == out : S.Value}
      Equal.trans(S.Value,F.after(s,n,A.code(x),p,e,i,u),F.actual(s,n,A.code(x),p,c,xs,ys,i,k,b),out,
        F.again(s,n,A.code(x),p,e,xs,ys,i,k,b),rest(c,ok))

def turn(+s: Bool,+n: Nat,+mode: K.Mode,+x: G.Expr,+p: S.Policy,+c: F.Context,+xs: K.Rows(),+ys: K.Rows(),
         +i: Nat,+j: Nat,+b: Bool,+v: S.Value,moved: V.Observed(s,xs,ys,V.next(xs,j),b,v,V.enter(xs,ys,j)),
         rest: Rest(s,n,mode,x,p,xs,ys,i,V.next(xs,j),b)) ->
  @ok: Holds(simple(1n+n,xs,ys,j)) ->
  {F.turn(s,n,A.code(x),p,F.scope(c,xs,ys,j,b),xs,ys,i,j,b,v) ==
    F.value(s,xs,Z.walk(1n+n,mode,xs,ys,j,b)) : S.Value}:
  +e = F.scope(c,xs,ys,j,b)
  +a = Bool.pick(Z.Route,F.test(j),V.enter(xs,ys,j),Z.EndScan{})
  %Equal.sym(Z.Route,Z.route(xs,ys,j),a,V.gate(xs,ys,j)) :
    @ok: Holds(allowed(_,simple(n,xs,ys,V.next(xs,j)))) ->
    Done(s,n,x,p,e,xs,ys,i,j,b,v,F.test(j),resume(n,mode,xs,ys,j,b,_))
  ok => step(s,n,mode,x,p,e,xs,ys,i,j,b,v,F.test(j),V.enter(xs,ys,j),moved,ok,rest)

def induction(+s: Bool,+n: Nat,+mode: K.Mode,+x: G.Expr,+p: S.Policy,+xs: K.Rows(),+ys: K.Rows(),
              +i: Nat,+j: Nat,+b: Bool) -> Rest(s,n,mode,x,p,xs,ys,i,j,b):
  match s n:
    case True{} 0n: +c => ok => {==}
    case False{} 0n: +c => ok => {==}
    case +source 1n++k:
      +c => ok =>
        +e = F.scope(c,xs,ys,j,b)
        +v = F.move(source,A.code(x),p,e,xs,ys,i,j,b)
        +a = F.actual(source,1n+k,A.code(x),p,c,xs,ys,i,j,b)
        +u = F.turn(source,k,A.code(x),p,e,xs,ys,i,j,b,v)
        +out = F.value(source,xs,Z.walk(1n+k,mode,xs,ys,j,b))
        Equal.trans(S.Value,a,u,out,F.unroll(source,k,A.code(x),p,c,xs,ys,i,j,b),
          turn(source,k,mode,x,p,c,xs,ys,i,j,b,v,V.visit(source,x,p,c,xs,ys,i,j,b),
            induction(source,k,mode,x,p,xs,ys,i,V.next(xs,j),b))(ok))
