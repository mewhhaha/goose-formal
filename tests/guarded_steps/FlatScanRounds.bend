import Base
import ./FlatScanCalls.bend as C
import ./FlatScanFlow.bend as F
import ./FlatScanGate.bend as A
import ./FlatScanPath.bend as P
import ./FlatScanRule.bend as G
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailRule.bend as T
import ./Wasm.bend as W

# The loop consumes one label on exit. Keep all six live slots and the
# full machine state. Exited, fall-through and deeper jumps are not exits.
def finish(f: W.Flow) -> F.View:
  match f:
    case W.Fork{b,x,y}: Bool.pick(F.View,b,finish(x),finish(y))
    case W.Trap{}: F.FlatFault{}
    case W.Jump{0n,+ls,st}: F.FlatExit{W.get(ls,0n),W.get(ls,1n),W.get(ls,5n),W.get(ls,6n),W.get(ls,7n),W.get(ls,8n),st}
    case _: F.FlatBad{}

def run(n: Nat,c: C.Code,f: W.Flow,m: Nat) -> F.View:
  finish(W.rounds(n,C.ops(c),f,m))

def Live(+ls: W.Locals,p: W.Slot,i: W.Slot,j: W.Slot,b: W.Slot,ok: W.Slot,alias: W.Slot) -> Type:
  {W.get(ls,0n) == p : W.Slot} & {W.get(ls,1n) == i : W.Slot} & {W.get(ls,5n) == j : W.Slot} &
  {W.get(ls,6n) == b : W.Slot} & {W.get(ls,7n) == ok : W.Slot} & {W.get(ls,8n) == alias : W.Slot}

# Recover the actual locals for a backedge. Dead scratch slots can vary.
def Evidence(v: F.View,n: Nat,c: C.Code,m: Nat,out: F.View) -> Type:
  match v:
    case F.FlatBad{}: Unit
    case F.FlatFault{}: {out == F.FlatFault{} : F.View}
    case F.FlatExit{p,i,j,b,ok,alias,st}: {out == F.FlatExit{p,i,j,b,ok,alias,st} : F.View}
    case F.FlatBack{p,i,j,b,ok,alias,st}:
      &ls: W.Locals -> {out == run(n,c,W.Jump{0n,ls,st},m) : F.View} & Live(ls,p,i,j,b,ok,alias)

def inspect(+f: W.Flow,+n: Nat,+c: C.Code,+m: Nat) ->
  Evidence(F.view(f),n,c,m,run(n,c,f,m)):
  match f n:
    case W.Fork{True{},x,y} 0n: inspect(x,0n,c,m)
    case W.Fork{True{},x,y} 1n+ +k: inspect(x,1n+k,c,m)
    case W.Fork{False{},x,y} 0n: inspect(y,0n,c,m)
    case W.Fork{False{},x,y} 1n+ +k: inspect(y,1n+k,c,m)
    case W.Trap{} 0n: {==}
    case W.Trap{} 1n+k: {==}
    case W.Jump{0n,+ls,st} _: (ls,{==},{==},{==},{==},{==},{==},{==})
    case W.Jump{1n,ls,st} 0n: {==}
    case W.Jump{1n,ls,st} 1n+k: {==}
    case W.Jump{2n+d,ls,st} _: Unit{}
    case W.Run{ls,s,st} _: Unit{}
    case W.Exited{x,st} _: Unit{}

def evidence(+n: Nat,+c: C.Code,+m: Nat,+f: W.Flow,+v: F.View,same: {F.view(f) == v : F.View}) ->
  Evidence(v,n,c,m,run(n,c,f,m)):
  %same : Evidence(_,n,c,m,run(n,c,f,m))
  inspect(f,n,c,m)

def top(j: W.Slot,b: Bool,rest: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Flag{True{}},W.SetAt{6n,W.Flag{b},W.SetAt{5n,j,rest}}}}

def more(j: Nat,b: Bool,+ls: W.Locals,rest: W.Locals) -> W.Locals:
  top(W.Full32{j},b,W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.get(ls,2n),rest}}})

def registers(+c: C.Code,+p: W.Slot,+i: Nat,+j: Nat,+b: Bool,+ls: W.Locals,
              live: Live(ls,p,W.Long{i},W.Full32{j},W.Flag{b},W.Flag{True{}},W.Flag{False{}})) ->
  {W.resume_locals(C.ops(c),ls) == P.regs(p,i,j,b,ls) : W.Locals}:
  match c:
    case C.Bodies{im,fx,wd,fr}:
      (owner,key,cur,relative,ok,alias) = live
      +rhs = P.regs(p,i,j,b,ls)
      %Equal.sym(W.Slot,W.get(ls,8n),W.Flag{False{}},alias) : {W.SetAt{8n,_,W.prefix(8n,ls)} == rhs : W.Locals}
      %Equal.sym(W.Slot,W.get(ls,7n),W.Flag{True{}},ok) :
        {W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,_,W.prefix(7n,ls)}} == rhs : W.Locals}
      %Equal.sym(W.Slot,W.get(ls,6n),W.Flag{b},relative) :
        {W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Flag{True{}},W.SetAt{6n,_,W.prefix(6n,ls)}}} == rhs : W.Locals}
      %Equal.sym(W.Slot,W.get(ls,5n),W.Full32{j},cur) : {top(_,b,W.prefix(5n,ls)) == rhs : W.Locals}
      %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) : {more(j,b,ls,W.SetAt{1n,_,W.prefix(1n,ls)}) == rhs : W.Locals}
      %owner : {more(j,b,ls,W.SetAt{1n,W.Long{i},W.SetAt{0n,W.get(ls,0n),ls}}) == P.regs(_,i,j,b,ls) : W.Locals}
      {==}

def scheduled(n: Nat,+ops: W.Code,+ls: W.Locals,+state: W.State,+m: Nat,+v: F.View,
              ok: {F.view(W.iteration(ops,ls,state,m)) == v : F.View}) ->
  {F.view(W.scheduled(n,ops,ls,state,m)) == v : F.View}:
  match n:
    case 0n: ok
    case 1n+k: ok

def turn(+n: Nat,+c: C.Code,+check: T.Mode,+h: R.ABI,+xs: T.Rows(),+ys: T.Rows(),+i: Nat,+j: Nat,+b: Bool,
         +ls: W.Locals,+m: Nat,live: Live(ls,P.owner(h,xs),W.Long{i},W.Full32{j},W.Flag{b},W.Flag{True{}},W.Flag{False{}}),
         len: {S.rows(ys) == S.rows(R.initial(h)) : Nat},
         required: C.Selected(check,c,h,xs,ys,j,ls,m,G.route(xs,ys,j))) ->
  {F.view(W.scheduled(n,C.ops(c),W.resume_locals(C.ops(c),ls),R.state(ys),m)) ==
   A.signal(P.owner(h,xs),i,G.step(check,xs,ys,j,b)) : F.View}:
  +rhs = A.signal(P.owner(h,xs),i,G.step(check,xs,ys,j,b))
  +regs = P.regs(P.owner(h,xs),i,j,b,ls)
  %Equal.sym(W.Locals,W.resume_locals(C.ops(c),ls),regs,registers(c,P.owner(h,xs),i,j,b,ls,live)) :
    {F.view(W.scheduled(n,C.ops(c),_,R.state(ys),m)) == rhs : F.View}
  scheduled(n,C.ops(c),regs,R.state(ys),m,rhs,C.step(c,check,h,xs,ys,i,j,b,ls,m,len,required))

# The premises follow the rule's actual path. No later call is required
# after a short circuit, a failed bounds check or an invalid field.
def Follow(a: G.Action,next: @+ys: T.Rows() -> @+j: Nat -> @+b: Bool -> Type) -> Type:
  match a:
    case G.More{j,b,ys}: next(ys,j,b)
    case _: Unit

def Ready(n: Nat,+c: C.Code,+check: T.Mode,+h: R.ABI,+xs: T.Rows(),+m: Nat,
          +ys: T.Rows(),+j: Nat,b: Bool) -> Type:
  match n:
    case 0n: Unit
    case 1n+ +k:
      {S.rows(ys) == S.rows(R.initial(h)) : Nat} &
      (@+ls: W.Locals -> C.Selected(check,c,h,xs,ys,j,ls,m,G.route(xs,ys,j))) &
      Follow(G.step(check,xs,ys,j,b),+zs => +l => +r => Ready(k,c,check,h,xs,m,zs,l,r))

def Goal(+n: Nat,+c: C.Code,+check: T.Mode,+h: R.ABI,+xs: T.Rows(),+i: Nat,+m: Nat) -> Type:
  @+ys: T.Rows() -> @+j: Nat -> @+b: Bool -> @+ls: W.Locals ->
  @live: Live(ls,P.owner(h,xs),W.Long{i},W.Full32{j},W.Flag{b},W.Flag{True{}},W.Flag{False{}}) ->
  @ready: Ready(n,c,check,h,xs,m,ys,j,b) ->
  {run(n,c,W.Jump{0n,ls,R.state(ys)},m) == A.signal(P.owner(h,xs),i,G.walk(n,check,xs,ys,j,b)) : F.View}

def resume(+n: Nat,+c: C.Code,+check: T.Mode,+h: R.ABI,+xs: T.Rows(),+i: Nat,+m: Nat,+out: F.View,+a: G.Action,
           held: Evidence(A.signal(P.owner(h,xs),i,a),n,c,m,out),
           ready: Follow(a,+zs => +l => +r => Ready(n,c,check,h,xs,m,zs,l,r)),ih: Goal(n,c,check,h,xs,i,m)) ->
  {out == A.signal(P.owner(h,xs),i,G.resume(a,+zs => +l => +r => G.walk(n,check,xs,zs,l,r))) : F.View}:
  match a:
    case G.Fault{}: held
    case G.Finished{j,b,ok,zs}: held
    case G.More{+j,+b,+zs}:
      (+ls,same,live) = held
      Equal.trans(F.View,out,run(n,c,W.Jump{0n,ls,R.state(zs)},m),
        A.signal(P.owner(h,xs),i,G.walk(n,check,xs,zs,j,b)),same,ih(zs,j,b,ls,live,ready))

def one(+k: Nat,+c: C.Code,+check: T.Mode,+h: R.ABI,+xs: T.Rows(),+i: Nat,+m: Nat,
        +ys: T.Rows(),+j: Nat,+b: Bool,+ls: W.Locals,
        live: Live(ls,P.owner(h,xs),W.Long{i},W.Full32{j},W.Flag{b},W.Flag{True{}},W.Flag{False{}}),
        ready: Ready(1n+k,c,check,h,xs,m,ys,j,b),ih: Goal(k,c,check,h,xs,i,m)) ->
  {run(1n+k,c,W.Jump{0n,ls,R.state(ys)},m) == A.signal(P.owner(h,xs),i,G.walk(1n+k,check,xs,ys,j,b)) : F.View}:
  (len,calls,next) = ready
  +f = W.scheduled(k,C.ops(c),W.resume_locals(C.ops(c),ls),R.state(ys),m)
  +a = G.step(check,xs,ys,j,b)
  same = turn(k,c,check,h,xs,ys,i,j,b,ls,m,live,len,calls(ls))
  resume(k,c,check,h,xs,i,m,run(k,c,f,m),a,evidence(k,c,m,f,A.signal(P.owner(h,xs),i,a),same),
    next,ih)

def induction(n: Nat,+c: C.Code,+check: T.Mode,+h: R.ABI,+xs: T.Rows(),+i: Nat,+m: Nat) ->
  Goal(n,c,check,h,xs,i,m):
  match n:
    case 0n: +ys => +j => +b => +ls => live => ready => {==}
    case 1n+ +k:
      +ys => +j => +b => +ls => live => ready =>
        one(k,c,check,h,xs,i,m,ys,j,b,ls,live,ready,induction(k,c,check,h,xs,i,m))
