import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./RegionCases.bend as H
import ./RegionEnter.bend as N
import ./RegionExit.bend as V
import ./RegionLoop.bend as U
import ./RegionRule.bend as D
import ./RegionCache.bend as E
import ./SizeClass.bend as T
import ./SizeCursor.bend as B
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./SelectedFlow.bend as F

# Tuples store their first index directly. Struct and enum entries
# must read the declaration from the nodes table before the loop.
def order(k: U.Scan,xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>) -> Cmp:
  match k:
    case U.Items{}: LT{}
    case _: Nat.cmp(S.cell(row,3n),S.rows(xs))

def next(k: U.Scan,xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>) -> Nat:
  match k:
    case U.Items{}: S.cell(row,4n)
    case _: S.cell(S.row_at(xs,S.cell(row,3n)),4n)

def head(+k: U.Scan,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         p: W.Slot,key: W.Slot,seed: W.Slot) -> B.Head:
  +row = S.row_at(ys,i)
  B.seen(order(k,xs,row),B.EnterSize{p,key,U.slot(k,next(k,xs,row)),seed,R.state(ys)})

def load(+k: U.Scan,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {U.look(k,V.enter(k,N.ready(R.owner(a,xs),i,ls),ys,R.owner(a,xs),m)) ==
   head(k,xs,ys,i,W.get(ls,0n),W.get(ls,1n),W.get(ls,3n)) : B.Head}:
  match k:
    case U.Fields{}: {==}
    case U.Items{}: {==}
    case U.Variants{}: {==}

def outside(+s: S.Schedule,+m: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) ->
  {D.run(s,S.Modulo{m},n,xs,ys,T.Outside{},0n) == E.Failed{} : E.Reply}:
  match s:
    case S.Visit{_,_}: {==}
    case S.Query{_}: {==}
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}

def bad(+s: S.Schedule,+k: U.Scan,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        +i: Nat,+m: Nat,+f: W.Flow,ok: {U.look(k,f) == B.NoHead{} : B.Head}) ->
  {L.look(W.exec(U.loop(U.code(s,U.mode(k),a,xs)),f,m)) ==
   U.goal(R.owner(a,xs),i,D.run(s,S.Modulo{m},U.mode(k),xs,ys,T.Outside{},0n)) : L.View}:
  +op = U.loop(U.code(s,U.mode(k),a,xs))
  +r = D.run(s,S.Modulo{m},U.mode(k),xs,ys,T.Outside{},0n)
  %Equal.sym(E.Reply,r,E.Failed{},outside(s,m,U.mode(k),xs,ys)) :
    {L.look(W.exec(op,f,m)) == U.goal(R.owner(a,xs),i,_) : L.View}
  L.use(W.exec(op,f,m),W.Trap{},L.SizeStop{},F.exec(op,f,m,W.Trap{},U.evidence(k,f,B.NoHead{},ok)),{==})

def cursor(k: U.Scan,o: Cmp,n: Nat) -> T.Cursor:
  Bool.pick(T.Cursor,Cmp.is_lt(o),T.At{U.wide(k,n)},T.Outside{})

def start(+o: Cmp,+s: S.Schedule,+k: U.Scan,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+j: Nat,+m: Nat,+f: W.Flow,ih: U.Loops(s,a,xs,m),
          ok: {U.look(k,f) == B.seen(o,U.entry(k,R.owner(a,xs),i,j,0n,ys)) : B.Head},
          length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {L.look(W.exec(U.loop(U.code(s,U.mode(k),a,xs)),f,m)) ==
   U.goal(R.owner(a,xs),i,D.run(s,S.Modulo{m},U.mode(k),xs,ys,cursor(k,o,j),0n)) : L.View}:
  match o:
    case LT{}: ih(k,ys,i,j,0n,f,ok,length)
    case EQ{}: bad(s,k,a,xs,ys,i,m,f,ok)
    case GT{}: bad(s,k,a,xs,ys,i,m,f,ok)

def view(+k: U.Scan,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,m: Nat) -> L.View:
  +p = R.owner(a,xs)
  H.branch(k,U.code(s,U.mode(k),a,xs),U.code(s,1n,a,xs),U.code(s,2n,a,xs),N.ready(p,i,ls),ys,p,m)

def result(+k: U.Scan,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,m: Nat) -> E.Reply:
  +row = S.row_at(ys,i)
  D.run(s,S.Modulo{m},U.mode(k),xs,ys,cursor(k,order(k,xs,row),next(k,xs,row)),0n)

def execute(+k: U.Scan,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+ls: W.Locals,+m: Nat,ih: U.Loops(s,a,xs,m),
            owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            zero: {W.get(ls,3n) == W.Long{0n} : W.Slot},length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {view(k,s,a,xs,ys,i,ls,m) == U.goal(R.owner(a,xs),i,result(k,s,xs,ys,i,m)) : L.View}:
  +p = R.owner(a,xs)
  +ls2 = N.ready(p,i,ls)
  +f = V.enter(k,ls2,ys,p,m)
  +row = S.row_at(ys,i)
  +ok : {U.look(k,f) == head(k,xs,ys,i,p,W.Long{i},W.Long{0n}) : B.Head} =
    %owner : {U.look(k,f) == head(k,xs,ys,i,_,W.Long{i},W.Long{0n}) : B.Head}
    %key : {U.look(k,f) == head(k,xs,ys,i,W.get(ls,0n),_,W.Long{0n}) : B.Head}
    %zero : {U.look(k,f) == head(k,xs,ys,i,W.get(ls,0n),W.get(ls,1n),_) : B.Head}
    load(k,a,xs,ys,i,ls,m)
  V.connect(k,U.code(s,U.mode(k),a,xs),U.code(s,1n,a,xs),U.code(s,2n,a,xs),ls2,ys,p,m,i,result(k,s,xs,ys,i,m),
    start(order(k,xs,row),s,k,a,xs,ys,i,next(k,xs,row),m,f,ih,ok,length))
