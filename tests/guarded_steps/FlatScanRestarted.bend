import Base
import ./FlatScanBudget.bend as B
import ./FlatScanRule.bend as Z
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

# Keep the six live slots and the shared base on the actual local
# stack. A restart preserves all writes without rebuilding the frame.
def Live(+ls: W.Locals,p: W.Slot,i: Nat,j: Nat,b: Bool,ok: Bool) -> Type:
  {W.get(ls,0n) == p : W.Slot} & {W.get(ls,1n) == W.Long{i} : W.Slot} &
  {W.get(ls,5n) == W.Full32{j} : W.Slot} & {W.get(ls,6n) == W.Flag{b} : W.Slot} &
  {W.get(ls,7n) == W.Flag{ok} : W.Slot} & {W.get(ls,8n) == W.Flag{False{}} : W.Slot} &
  {W.shared(ls) == W.BaseLocals{} : W.Locals}

def Returned(f: W.Flow,d: Nat,p: W.Slot,i: Nat,ys: K.Rows(),j: Nat,b: Bool,ok: Bool) -> Type:
  &ls: W.Locals -> {f == W.Jump{d,ls,R.state(ys)} : W.Flow} & Live(ls,p,i,j,b,ok)

def Turn(f: W.Flow,p: W.Slot,i: Nat,a: Z.Action) -> Type:
  match a:
    case Z.Fault{}: {f == W.Trap{} : W.Flow}
    case Z.More{j,b,ys}: Returned(f,0n,p,i,ys,j,b,True{})
    case Z.Finished{j,b,ok,ys}: Returned(f,1n,p,i,ys,j,b,ok)

def Done(f: W.Flow,p: W.Slot,i: Nat,a: Z.Action) -> Type:
  match a:
    case Z.Fault{}: {f == W.Trap{} : W.Flow}
    case Z.More{j,b,ys}: Empty
    case Z.Finished{j,b,ok,ys}: Returned(f,0n,p,i,ys,j,b,ok)

def visit(c: W.Code,ls: W.Locals,ys: K.Rows(),m: Nat,limit: Nat) -> W.Flow:
  F.path(W.limited(c,W.Run{ls,W.EmptyStack{},R.state(ys)},m,limit))

def fault(+n: Nat,+c: W.Code,+ls: W.Locals,+ys: K.Rows(),+m: Nat,+limit: Nat,
          trapped: {visit(c,ls,ys,m,limit) == W.Trap{} : W.Flow}) ->
  {B.run(1n+n,c,ls,R.state(ys),m,limit) == W.Trap{} : W.Flow}:
  +f = W.limited(c,W.Run{ls,W.EmptyStack{},R.state(ys)},m,limit)
  F.exec_at(W.Loop{W.End{},W.restarts(n,c)},W.leave(f),m,limit,
    W.Trap{},F.leave(f,W.Trap{},trapped))

# A short circuit or a trap has no later visit.
def Follow(a: Z.Action,next: @+ys: K.Rows() -> @+j: Nat -> @+b: Bool -> Type) -> Type:
  match a:
    case Z.More{j,b,ys}: next(ys,j,b)
    case _: Unit

def Ready(n: Nat,+c: W.Code,+mode: K.Mode,+p: W.Slot,+xs: K.Rows(),+i: Nat,+m: Nat,+limit: Nat,
          +ys: K.Rows(),+j: Nat,+b: Bool) -> Type:
  match n:
    case 0n: Unit
    case 1n+ +k:
      (@+ls: W.Locals -> @live: Live(ls,p,i,j,b,True{}) ->
        Turn(visit(c,ls,ys,m,limit),p,i,Z.step(mode,xs,ys,j,b))) &
      Follow(Z.step(mode,xs,ys,j,b),+zs => +l => +r => Ready(k,c,mode,p,xs,i,m,limit,zs,l,r))

def Goal(+n: Nat,+c: W.Code,+mode: K.Mode,+p: W.Slot,+xs: K.Rows(),+i: Nat,+m: Nat,+limit: Nat) -> Type:
  @+ys: K.Rows() -> @+j: Nat -> @+b: Bool -> @+ls: W.Locals ->
  @live: Live(ls,p,i,j,b,True{}) -> @ready: Ready(n,c,mode,p,xs,i,m,limit,ys,j,b) ->
  Done(B.run(n,c,ls,R.state(ys),m,limit),p,i,Z.walk(n,mode,xs,ys,j,b))

def resume(+n: Nat,+c: W.Code,+mode: K.Mode,+p: W.Slot,+xs: K.Rows(),+i: Nat,+m: Nat,+limit: Nat,
           +ys: K.Rows(),+ls: W.Locals,+a: Z.Action,
           held: Turn(visit(c,ls,ys,m,limit),p,i,a),
           ready: Follow(a,+zs => +l => +r => Ready(n,c,mode,p,xs,i,m,limit,zs,l,r)),
           ih: Goal(n,c,mode,p,xs,i,m,limit)) ->
  Done(B.run(1n+n,c,ls,R.state(ys),m,limit),p,i,Z.resume(a,+zs => +l => +r => Z.walk(n,mode,xs,zs,l,r))):
  match a:
    case Z.Fault{}: fault(n,c,ls,ys,m,limit,held)
    case Z.Finished{j,b,ok,+zs}:
      (+next,jump,live) = held
      (next,B.left(n,c,ls,R.state(ys),m,limit,0n,next,R.state(zs),jump),live)
    case Z.More{+j,+b,+zs}:
      (+next,jump,live) = held
      %Equal.sym(W.Flow,B.run(1n+n,c,ls,R.state(ys),m,limit),B.run(n,c,next,R.state(zs),m,limit),
        B.again(n,c,ls,R.state(ys),m,limit,next,R.state(zs),jump)) :
          Done(_,p,i,Z.walk(n,mode,xs,zs,j,b))
      ih(zs,j,b,next,live,ready)

def advance(+n: Nat,+c: W.Code,+mode: K.Mode,+p: W.Slot,+xs: K.Rows(),+i: Nat,+m: Nat,+limit: Nat,
            +ys: K.Rows(),+j: Nat,+b: Bool,+ls: W.Locals,
            live: Live(ls,p,i,j,b,True{}),ready: Ready(1n+n,c,mode,p,xs,i,m,limit,ys,j,b),
            ih: Goal(n,c,mode,p,xs,i,m,limit)) ->
  Done(B.run(1n+n,c,ls,R.state(ys),m,limit),p,i,Z.walk(1n+n,mode,xs,ys,j,b)):
  (current,later) = ready
  resume(n,c,mode,p,xs,i,m,limit,ys,ls,Z.step(mode,xs,ys,j,b),current(ls,live),later,ih)

def induction(n: Nat,+c: W.Code,+mode: K.Mode,+p: W.Slot,+xs: K.Rows(),+i: Nat,+m: Nat,+limit: Nat) ->
  Goal(n,c,mode,p,xs,i,m,limit):
  match n:
    case 0n: +ys => +j => +b => +ls => live => ready => {==}
    case 1n+ +k:
      +ys => +j => +b => +ls => live => ready =>
        advance(k,c,mode,p,xs,i,m,limit,ys,j,b,ls,live,ready,
          induction(k,c,mode,p,xs,i,m,limit))
