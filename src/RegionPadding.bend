import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./RegionCode.bend as C
import ./RegionLoop.bend as U
import ./RegionFetch.bend as G
import ./RegionSlice.bend as V
import ./RegionUpdate.bend as Z
import ./RegionChild.bend as Y
import ./RegionCache.bend as E
import ./SizeReturn.bend as R
import ./SizeCursor.bend as B
import ./SizeClass.bend as H
import ./SizeLive.bend as L
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./CallPath.bend as P

def field() -> U.Scan:
  U.Fields{}

def test(op: W.Code) -> W.Code:
  A.take(6n,A.after(41n,A.block(4n,C.ops(0n))),Y.launch(field(),op))

def body(op: W.Code) -> W.Code:
  V.join(field(),G.Padding{},test(op))

def scan(k: U.Scan,op: W.Code) -> W.Code:
  match k:
    case U.Fields{}: W.Block{body(op),W.End{}}
    case other: Y.launch(other,op)

def leave(f: W.Flow,m: Nat) -> W.Flow:
  W.exec(W.End{},W.leave(f),m)

def unchanged(+f: W.Flow,+st: W.State,+m: Nat,+eq: {F.path(f) == W.Run{L.frame(F.path(f)),W.EmptyStack{},st} : W.Flow}) ->
  {F.path(leave(f,m)) == F.path(f) : W.Flow}:
  +g : W.Flow = W.Run{L.frame(F.path(f)),W.EmptyStack{},st}
  %Equal.sym(W.Flow,F.path(f),g,eq) : {F.path(leave(f,m)) == _ : W.Flow}
  P.block(W.End{},f,g,m,eq)

def use(+k: U.Scan,+f: W.Flow,+m: Nat,+w: Nat,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,
        ok: U.Holds(k,Z.changed(k,ls,E.Width{w,ys}),F.path(f))) ->
  {U.look(k,leave(f,m)) == U.look(k,f) : B.Head}:
  (same,o,i,j,x) = ok
  U.use(k,leave(f,m),f,U.look(k,f),unchanged(f,R.state(ys),m,same),{==})

def close(+f: W.Flow,+ls: W.Locals,+m: Nat,+r: E.Reply,ok: {U.look(field(),f) == Z.changed(field(),ls,r) : B.Head}) ->
  {U.look(field(),leave(f,m)) == Z.changed(field(),ls,r) : B.Head}:
  match r:
    case E.Failed{}:
      +eq : {F.path(f) == W.Trap{} : W.Flow} = U.evidence(field(),f,B.NoHead{},ok)
      U.use(field(),leave(f,m),W.Trap{},B.NoHead{},P.block(W.End{},f,W.Trap{},m,eq),{==})
    case E.Width{+w,+ys}:
      +v = Z.changed(field(),ls,E.Width{w,ys})
      +ok = ok
      %ok :
        {U.look(field(),leave(f,m)) == _ : B.Head}
      use(field(),f,m,w,ls,ys,U.evidence(field(),f,v,ok))

def choose(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,+acc: Nat,+active: Bool,+g: W.Flow,+r: E.Reply,
           ok: {U.look(field(),g) == Z.changed(field(),ls,r) : B.Head},x: {W.get(ls,3n) == W.Long{acc} : W.Slot}) ->
  {U.look(field(),leave(W.Fork{Bool.not(active),W.Jump{0n,ls,R.state(ys)},g},m)) ==
    Z.changed(field(),ls,Bool.pick(E.Reply,active,r,E.Width{acc,ys})) : B.Head}:
  match active:
    case True{}:
      %F.end_in(W.leave(g),m,W.scratch()) : {U.look(field(),_) == Z.changed(field(),ls,r) : B.Head}
      close(g,ls,m,r,ok)
    case False{}:
      %x : {U.live(field(),ls,R.state(ys)) == B.EnterSize{W.get(ls,0n),W.get(ls,1n),W.get(ls,8n),_,R.state(ys)} : B.Head}
      {==}

def execute(+sub: S.Schedule,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+j: Nat,+acc: Nat,+m: Nat,+a: R.ABI,
            +xs: List<&2,List<&2,Nat>>,ih: U.Query(sub,a,xs,m),
            +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+x: {W.get(ls,3n) == W.Long{acc} : W.Slot},
            +cursor: {W.get(ls,8n) == W.Full32{j} : W.Slot},+inside: {Nat.is_lt(S.link(True{},j),S.rows(xs)) == True{} : Bool},
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {U.look(field(),W.exec(scan(field(),U.code(sub,1n,a,xs)),R.start(ls,ys),m)) ==
    Z.changed(field(),ls,Bool.pick(E.Reply,H.active(S.row_at(xs,S.link(True{},j))),Y.reply(field(),sub,xs,ys,j,acc,m),E.Width{acc,ys})) : B.Head}:
  +k = field()
  +p = R.owner(a,xs)
  +base = G.ready(k,p,ls,j)
  +op = U.code(sub,1n,a,xs)
  +f = W.exec(body(op),R.start(ls,ys),m)
  +g = W.exec(test(op),V.loaded(k,G.Padding{},a,xs,ls,ys,acc,j),m)
  +active = H.active(S.row_at(xs,S.link(True{},j)))
  +r = Y.reply(k,sub,xs,ys,j,acc,m)
  +out = Bool.pick(E.Reply,active,r,E.Width{acc,ys})
  %Y.live(k,p,ls,j,out) : {U.look(k,leave(f,m)) == _ : B.Head}
  U.use(k,leave(f,m),leave(g,m),Z.changed(k,base,out),
    P.block(W.End{},f,g,m,V.enter(k,G.Padding{},test(op),a,xs,ls,ys,acc,m,j,{==},owner,cursor,inside)),
    choose(base,ys,m,acc,active,W.exec(Y.launch(k,op),R.start(base,ys),m),r,
      Y.execute(k,sub,base,ys,j,acc,m,a,xs,ih,owner,x,cursor,inside,length),x))

def reject(+op: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+j: Nat,+acc: Nat,+m: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
           owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},cursor: {W.get(ls,8n) == W.Full32{j} : W.Slot},
           outside: {Nat.is_lt(S.link(True{},j),S.rows(xs)) == False{} : Bool}) ->
  {F.path(W.exec(scan(field(),op),R.start(ls,ys),m)) == W.Trap{} : W.Flow}:
  +k = field()
  +f = W.exec(body(op),R.start(ls,ys),m)
  P.block(W.End{},f,W.Trap{},m,V.reject(k,G.Padding{},test(op),a,xs,ls,ys,acc,m,j,{==},owner,cursor,outside))
