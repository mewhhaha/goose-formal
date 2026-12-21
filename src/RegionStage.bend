import Base
import ./RegionAdvance.bend as A
import ./RegionPadding.bend as P
import ./RegionGuard.bend as G
import ./RegionUpdate.bend as Z
import ./CodeJoin.bend as J
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./RegionLoop.bend as U
import ./RegionCode.bend as C
import ./RegionChild.bend as Y
import ./RegionCache.bend as E
import ./RegionRule.bend as D
import ./SizeReturn.bend as R
import ./SizeClass.bend as H
import ./SizeCursor.bend as B
import ./SelectedFlow.bend as F

def change(+k: U.Scan,+sub: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+acc: Nat,+m: Nat) -> E.Reply:
  +v = U.wide(k,j)
  Bool.pick(E.Reply,Nat.is_lt(v,S.rows(xs)),
    Bool.pick(E.Reply,D.active(U.mode(k),S.row_at(xs,v)),Y.reply(k,sub,xs,ys,j,acc,m),E.Width{acc,ys}),E.Failed{})

def next(+k: U.Scan,xs: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  A.next(k,xs,j)

def goal(+k: U.Scan,p: W.Slot,i: Nat,j: Nat,xs: List<&2,List<&2,Nat>>,r: E.Reply) -> B.Head:
  A.goal(k,p,i,j,xs,r)

def run(+k: U.Scan,sub: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,ls: W.Locals,m: Nat) -> W.Flow:
  W.exec(C.step(U.mode(k),U.code(sub,1n,a,xs),W.End{}),R.start(ls,ys),m)

def stop(+k: U.Scan,+sub: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
         +ls: W.Locals,+m: Nat,cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},
         no: {H.nonnegative(U.wide(k,j)) == False{} : Bool}) ->
  {F.path(run(k,sub,a,xs,ys,ls,m)) == W.Jump{1n,ls,R.state(ys)} : W.Flow}:
  +op = U.code(sub,1n,a,xs)
  %no : {F.path(run(k,sub,a,xs,ys,ls,m)) == Bool.pick(W.Flow,_,F.path(G.work(k,op,ls,ys,m)),W.Jump{1n,ls,R.state(ys)}) : W.Flow}
  G.decide(k,op,ls,ys,j,m,cursor)

def scan(+k: U.Scan,op: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.exec(P.scan(k,op),R.start(ls,ys),m)

# Reconstruct each actual suffix after the signed loop guard.
def join(+k: U.Scan,+op: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {G.work(k,op,ls,ys,m) == W.exec(A.hop(k),scan(k,op,ls,ys,m),m) : W.Flow}:
  match k:
    case U.Fields{}: J.compose(J.prefix(P.scan(U.Fields{},op)),A.hop(U.Fields{}),R.start(ls,ys),m)
    case U.Items{}: J.compose(J.prefix(P.scan(U.Items{},op)),A.hop(U.Items{}),R.start(ls,ys),m)
    case U.Variants{}: J.compose(J.prefix(P.scan(U.Variants{},op)),A.hop(U.Variants{}),R.start(ls,ys),m)

def reject(+k: U.Scan,+op: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+j: Nat,+acc: Nat,+m: Nat,
           +a: R.ABI,+xs: List<&2,List<&2,Nat>>,owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
           x: {W.get(ls,3n) == W.Long{acc} : W.Slot},cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},
           outside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == False{} : Bool}) ->
  {F.path(scan(k,op,ls,ys,m)) == W.Trap{} : W.Flow}:
  match k:
    case U.Fields{}: P.reject(op,ls,ys,j,acc,m,a,xs,owner,cursor,outside)
    case U.Items{}: Y.reject(U.Items{},op,ls,ys,j,acc,m,a,xs,owner,x,cursor,outside)
    case U.Variants{}: Y.reject(U.Variants{},op,ls,ys,j,acc,m,a,xs,owner,x,cursor,outside)

def taken(+k: U.Scan,+sub: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+acc: Nat,+m: Nat) -> E.Reply:
  Bool.pick(E.Reply,D.active(U.mode(k),S.row_at(xs,U.wide(k,j))),Y.reply(k,sub,xs,ys,j,acc,m),E.Width{acc,ys})

def execute_child(+k: U.Scan,+sub: S.Schedule,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+j: Nat,+acc: Nat,+m: Nat,
                  +a: R.ABI,+xs: List<&2,List<&2,Nat>>,ih: U.Query(sub,a,xs,m),
                  owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},x: {W.get(ls,3n) == W.Long{acc} : W.Slot},
                  cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},inside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == True{} : Bool},
                  length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {U.look(k,scan(k,U.code(sub,1n,a,xs),ls,ys,m)) == Z.changed(k,ls,taken(k,sub,xs,ys,j,acc,m)) : B.Head}:
  match k:
    case U.Fields{}: P.execute(sub,ls,ys,j,acc,m,a,xs,ih,owner,x,cursor,inside,length)
    case U.Items{}: Y.execute(U.Items{},sub,ls,ys,j,acc,m,a,xs,ih,owner,x,cursor,inside,length)
    case U.Variants{}: Y.execute(U.Variants{},sub,ls,ys,j,acc,m,a,xs,ih,owner,x,cursor,inside,length)

def dispatch(+k: U.Scan,+sub: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,
             +acc: Nat,+ls: W.Locals,+m: Nat,+inside: Bool,child: U.Query(sub,a,xs,m),
             +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             +cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},x: {W.get(ls,3n) == W.Long{acc} : W.Slot},
             length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},+ok: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == inside : Bool}) ->
  {U.look(k,W.exec(A.hop(k),scan(k,U.code(sub,1n,a,xs),ls,ys,m),m)) ==
    goal(k,R.owner(a,xs),i,j,xs,Bool.pick(E.Reply,inside,taken(k,sub,xs,ys,j,acc,m),E.Failed{})) : B.Head}:
  match inside:
    case False{}:
      +op = U.code(sub,1n,a,xs)
      +f = scan(k,op,ls,ys,m)
      U.use(k,W.exec(A.hop(k),f,m),W.exec(A.hop(k),W.Trap{},m),B.NoHead{},
        F.exec(A.hop(k),f,m,W.Trap{},reject(k,op,ls,ys,j,acc,m,a,xs,owner,x,cursor,ok)),
        (%J.stop(A.hop(k),m) : {U.look(k,_) == B.NoHead{} : B.Head} {==}))
    case True{}:
      A.continue(k,a,xs,i,j,ls,m,scan(k,U.code(sub,1n,a,xs),ls,ys,m),taken(k,sub,xs,ys,j,acc,m),
        owner,key,cursor,ok,execute_child(k,sub,ls,ys,j,acc,m,a,xs,child,owner,x,cursor,ok,length))

def execute(+k: U.Scan,+sub: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,
            +acc: Nat,+ls: W.Locals,+m: Nat,child: U.Query(sub,a,xs,m),
            owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            +cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},x: {W.get(ls,3n) == W.Long{acc} : W.Slot},
            length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},yes: {H.nonnegative(U.wide(k,j)) == True{} : Bool}) ->
  {U.look(k,run(k,sub,a,xs,ys,ls,m)) == goal(k,R.owner(a,xs),i,j,xs,change(k,sub,xs,ys,j,acc,m)) : B.Head}:
  +op = U.code(sub,1n,a,xs)
  +f = run(k,sub,a,xs,ys,ls,m)
  +g = G.work(k,op,ls,ys,m)
  +v = goal(k,R.owner(a,xs),i,j,xs,change(k,sub,xs,ys,j,acc,m))
  +eq : {F.path(f) == F.path(g) : W.Flow} =
    (%yes : {F.path(f) == Bool.pick(W.Flow,_,F.path(g),W.Jump{1n,ls,R.state(ys)}) : W.Flow}
     G.decide(k,op,ls,ys,j,m,cursor))
  U.use(k,f,g,v,eq,
    (%Equal.sym(W.Flow,g,W.exec(A.hop(k),scan(k,op,ls,ys,m),m),join(k,op,ls,ys,m)) : {U.look(k,_) == v : B.Head}
     dispatch(k,sub,a,xs,ys,i,j,acc,ls,m,Nat.is_lt(U.wide(k,j),S.rows(xs)),child,owner,key,cursor,x,length,{==})))
