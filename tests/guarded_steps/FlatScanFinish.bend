import Base
import ./CodeSplit.bend as A
import ./FlatScanCalls.bend as C
import ./FlatScanFlow.bend as F
import ./FlatScanGate.bend as Gate
import ./FlatScanPath.bend as P
import ./FlatScanRounds.bend as N
import ./FlatScanRule.bend as G
import ./FlatScanTarget.bend as Q
import ./ScanFlow.bend as I
import ./SizeLive.bend as L
import ./SizeReturn.bend as R
import ./TailRule.bend as T
import ./Wasm.bend as W

# After the loop's enclosing block, the guard computes ok && relative.
# At this boundary the owner, key, result in slot 3 and rows are live.
def finish(f: W.Flow,m: Nat) -> L.View:
  L.look(I.run(Q.result(),W.leave(f),m))

def stage(k: Nat,m: Nat,ls: W.Locals,st: W.State,x: W.Slot) -> L.View:
  L.look(I.run(A.after(k,Q.result()),W.push(x,ls,W.EmptyStack{},st),m))

def arm(+m: Nat,ls: W.Locals,st: W.State,x: W.Slot) -> L.View:
  L.look(I.run(A.after(2n,Q.result()),W.leave(I.run(W.End{},W.push(x,ls,W.EmptyStack{},st),m)),m))

def flags(+ok: Bool,+b: Bool,+p: W.Slot,+i: W.Slot,+st: W.State) ->
  {Bool.pick(L.View,ok,L.LiveSize{p,i,W.Flag{b},st},L.LiveSize{p,i,W.Flag{False{}},st}) ==
   L.LiveSize{p,i,W.Flag{Bool.and(ok,b)},st} : L.View}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def complete(+ls: W.Locals,+st: W.State,+m: Nat,+b: Bool,+ok: Bool,
             rel: {W.get(ls,6n) == W.Flag{b} : W.Slot},done: {W.get(ls,7n) == W.Flag{ok} : W.Slot}) ->
  {finish(W.Jump{0n,ls,st},m) == L.LiveSize{W.get(ls,0n),W.get(ls,1n),W.Flag{Bool.and(ok,b)},st} : L.View}:
  +rhs : L.View = L.LiveSize{W.get(ls,0n),W.get(ls,1n),W.Flag{Bool.and(ok,b)},st}
  +off = stage(2n,m,ls,st,W.Flag{False{}})
  %Equal.sym(W.Slot,W.get(ls,7n),W.Flag{ok},done) : {stage(1n,m,ls,st,_) == rhs : L.View}
  %Equal.sym(W.Slot,W.get(ls,6n),W.Flag{b},rel) : {Bool.pick(L.View,ok,arm(m,ls,st,_),off) == rhs : L.View}
  flags(ok,b,W.get(ls,0n),W.get(ls,1n),st)

def Postcondition(v: F.View,out: L.View) -> Type:
  match v:
    case F.FlatFault{}: {out == L.SizeStop{} : L.View}
    case F.FlatExit{p,i,j,r,k,s,st}:
      @+b: Bool -> @+ok: Bool -> @rel: {r == W.Flag{b} : W.Slot} -> @done: {k == W.Flag{ok} : W.Slot} ->
      {out == L.LiveSize{p,i,W.Flag{Bool.and(ok,b)},st} : L.View}
    case _: Unit

def inspect(+f: W.Flow,+m: Nat) -> Postcondition(N.finish(f),finish(f,m)):
  match f:
    case W.Fork{True{},x,y}: inspect(x,m)
    case W.Fork{False{},x,y}: inspect(y,m)
    case W.Trap{}: {==}
    case W.Jump{0n,+ls,+st}: +b => +ok => rel => done => complete(ls,st,m,b,ok,rel,done)
    case W.Jump{1n+d,ls,st}: Unit{}
    case W.Run{ls,s,st}: Unit{}
    case W.Exited{x,st}: Unit{}

def exit(+f: W.Flow,+m: Nat,+p: W.Slot,+i: Nat,+j: Nat,+b: Bool,+ok: Bool,+ys: T.Rows(),
         normal: {N.finish(f) == F.exit(p,i,j,b,ok,ys) : F.View}) ->
  {finish(f,m) == L.LiveSize{p,W.Long{i},W.Flag{Bool.and(ok,b)},R.state(ys)} : L.View}:
  held : Postcondition(F.exit(p,i,j,b,ok,ys),finish(f,m)) =
    %normal : Postcondition(_,finish(f,m)) inspect(f,m)
  held(b,ok,{==},{==})

def derived(+n: Nat,+c: C.Code,+check: T.Mode,+h: R.ABI,+xs: T.Rows(),+i: Nat,+m: Nat,
            +ys: T.Rows(),+j: Nat,+b: Bool,+ls: W.Locals,+k: Nat,+r: Bool,+ok: Bool,+zs: T.Rows(),
            live: N.Live(ls,P.owner(h,xs),W.Long{i},W.Full32{j},W.Flag{b},W.Flag{True{}},W.Flag{False{}}),
            ready: N.Ready(n,c,check,h,xs,m,ys,j,b),
            normal: {G.walk(n,check,xs,ys,j,b) == G.Finished{k,r,ok,zs} : G.Action}) ->
  {finish(W.rounds(n,C.ops(c),W.Jump{0n,ls,R.state(ys)},m),m) ==
   L.LiveSize{P.owner(h,xs),W.Long{i},W.Flag{Bool.and(ok,r)},R.state(zs)} : L.View}:
  +f = W.rounds(n,C.ops(c),W.Jump{0n,ls,R.state(ys)},m)
  +p = P.owner(h,xs)
  same : {N.finish(f) == F.exit(p,i,k,r,ok,zs) : F.View} =
    %normal : {N.finish(f) == Gate.signal(p,i,_) : F.View}
    N.induction(n,c,check,h,xs,i,m)(ys,j,b,ls,live,ready)
  exit(f,m,p,i,k,r,ok,zs,same)
