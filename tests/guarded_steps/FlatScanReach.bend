import Base
import ./CodeSplit.bend as A
import ./FlatScanBudget.bend as B
import ./FlatScanEntry.bend as E
import ./FlatScanOuter.bend as O
import ./FlatScanRestarted.bend as T
import ./FlatScanRule.bend as Z
import ./FlatScanSignedGate.bend as G
import ./FlatScanVisit.bend as V
import ./Semantics.bend as S
import ./Signed.bend as H
import ./TailRule.bend as K
import ./Target.bend as Q
import ./Wasm.bend as W

# The suffix starting with the owner load only runs on a nonnegative
# cursor. A fault, sign exit or break requires no next visit.
def Visit(+tail: W.Code,+mode: K.Mode,+p: W.Slot,+xs: K.Rows(),+i: Nat,+m: Nat,+limit: Nat,
          +ys: K.Rows(),+j: Nat,+b: Bool) -> Type:
  @+ls: W.Locals -> @live: T.Live(ls,p,i,j,b,True{}) ->
    G.Need(Cmp.is_ge(H.compare32(j,0n)),T.visit(tail,ls,ys,m,limit),
           p,i,Z.select(mode,xs,ys,j,b,V.enter(xs,ys,j)))

def Pending(n: Nat,+tail: W.Code,+mode: K.Mode,+p: W.Slot,+xs: K.Rows(),+i: Nat,+m: Nat,+limit: Nat,
            +ys: K.Rows(),+j: Nat,+b: Bool) -> Type:
  match n:
    case 0n: Unit
    case 1n+ +k:
      Visit(tail,mode,p,xs,i,m,limit,ys,j,b) &
      T.Follow(Z.step(mode,xs,ys,j,b),+zs => +l => +r => Pending(k,tail,mode,p,xs,i,m,limit,zs,l,r))

def Lift(+n: Nat,+body: W.Code,+mode: K.Mode,+p: W.Slot,+xs: K.Rows(),+i: Nat,+m: Nat,+limit: Nat) -> Type:
  @+ys: K.Rows() -> @+j: Nat -> @+b: Bool ->
  @held: Pending(n,A.after(4n,body),mode,p,xs,i,m,limit,ys,j,b) ->
  T.Ready(n,body,mode,p,xs,i,m,limit,ys,j,b)

def later(+n: Nat,+body: W.Code,+mode: K.Mode,+p: W.Slot,+xs: K.Rows(),+i: Nat,+m: Nat,+limit: Nat,
          +a: Z.Action,
          held: T.Follow(a,+zs => +l => +r => Pending(n,A.after(4n,body),mode,p,xs,i,m,limit,zs,l,r)),
          ih: Lift(n,body,mode,p,xs,i,m,limit)) ->
  T.Follow(a,+zs => +l => +r => T.Ready(n,body,mode,p,xs,i,m,limit,zs,l,r)):
  match a:
    case Z.More{j,b,ys}: ih(ys,j,b,held)
    case Z.Fault{}: Unit{}
    case Z.Finished{j,b,ok,zs}: Unit{}

def current(+body: W.Code,+mode: K.Mode,+p: W.Slot,+xs: K.Rows(),+i: Nat,+m: Nat,+limit: Nat,
            +ys: K.Rows(),+j: Nat,+b: Bool,+ls: W.Locals,
            prefix: {A.take(5n,body,W.End{}) == O.gate(W.End{}) : W.Code},
            live: T.Live(ls,p,i,j,b,True{}),visit: Visit(A.after(4n,body),mode,p,xs,i,m,limit,ys,j,b)) ->
  T.Turn(T.visit(body,ls,ys,m,limit),p,i,Z.step(mode,xs,ys,j,b)):
  (+owner,+key,+cur,+seen,+ok,+alias,shared) = live
  +base : {W.shared(ls) == W.BaseLocals{} : W.Locals} = shared
  G.turn(body,mode,p,i,xs,ys,j,b,ls,m,limit,prefix,(owner,key,cur,seen,ok,alias,base),
    visit(ls,(owner,key,cur,seen,ok,alias,base)))

def step(+n: Nat,+body: W.Code,+mode: K.Mode,+p: W.Slot,+xs: K.Rows(),+i: Nat,+m: Nat,+limit: Nat,
         +ys: K.Rows(),+j: Nat,+b: Bool,
         prefix: {A.take(5n,body,W.End{}) == O.gate(W.End{}) : W.Code},
         held: Pending(1n+n,A.after(4n,body),mode,p,xs,i,m,limit,ys,j,b),
         ih: Lift(n,body,mode,p,xs,i,m,limit)) ->
  T.Ready(1n+n,body,mode,p,xs,i,m,limit,ys,j,b):
  (visit,more) = held
  (+ls => live => current(body,mode,p,xs,i,m,limit,ys,j,b,ls,prefix,live,visit),
   later(n,body,mode,p,xs,i,m,limit,Z.step(mode,xs,ys,j,b),more,ih))

def lift(n: Nat,+body: W.Code,+mode: K.Mode,+p: W.Slot,+xs: K.Rows(),+i: Nat,+m: Nat,+limit: Nat,
         +prefix: {A.take(5n,body,W.End{}) == O.gate(W.End{}) : W.Code}) ->
  Lift(n,body,mode,p,xs,i,m,limit):
  match n:
    case 0n: +ys => +j => +b => held => Unit{}
    case 1n+ +k: +ys => +j => +b => held =>
      step(k,body,mode,p,xs,i,m,limit,ys,j,b,prefix,held,lift(k,body,mode,p,xs,i,m,limit,prefix))

def execute(+n: Nat,+body: W.Code,+mode: K.Mode,+p: W.Slot,+xs: K.Rows(),+i: Nat,+m: Nat,+limit: Nat,
            +ys: K.Rows(),+j: Nat,+b: Bool,+ls: W.Locals,+c: W.Code,
            bound: {c == W.restarts(n,body) : W.Code},
            prefix: {A.take(5n,body,W.End{}) == O.gate(W.End{}) : W.Code},
            live: T.Live(ls,p,i,j,b,True{}),
            held: Pending(n,A.after(4n,body),mode,p,xs,i,m,limit,ys,j,b)) ->
  T.Done(T.visit(c,ls,ys,m,limit),p,i,Z.walk(n,mode,xs,ys,j,b)):
  %Equal.sym(W.Code,c,W.restarts(n,body),bound) :
    T.Done(T.visit(_,ls,ys,m,limit),p,i,Z.walk(n,mode,xs,ys,j,b))
  T.induction(n,body,mode,p,xs,i,m,limit)(ys,j,b,ls,live,
    lift(n,body,mode,p,xs,i,m,limit,prefix)(ys,j,b,held))

# The bound and the sign test are checked against the actual linked
# caller. The suffix obligations only mention the current row table.
def actual(+xs: K.Rows(),+ys: K.Rows(),+child: W.Code,+mode: K.Mode,+p: W.Slot,+i: Nat,+m: Nat,
           +zs: K.Rows(),+j: Nat,+b: Bool,+ls: W.Locals,
           live: T.Live(ls,p,i,j,b,True{}),
           held: Pending(1n+S.rows(xs),A.after(4n,O.ops(xs,ys,Q.code(),Q.target2816(),Q.queries(),child)),
                         mode,p,xs,i,m,1n+S.rows(xs),zs,j,b)) ->
  T.Done(T.visit(B.scan(E.attach(xs,ys,Q.code(),Q.target2816(),Q.queries(),child)),ls,zs,m,1n+S.rows(xs)),
         p,i,Z.walk(1n+S.rows(xs),mode,xs,zs,j,b)):
  +n : Nat = 1n+S.rows(xs)
  +body = O.ops(xs,ys,Q.code(),Q.target2816(),Q.queries(),child)
  +code = B.scan(E.attach(xs,ys,Q.code(),Q.target2816(),Q.queries(),child))
  execute(n,body,mode,p,xs,i,m,n,zs,j,b,ls,code,B.actual(xs,ys,child),{==},live,held)
