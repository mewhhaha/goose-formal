import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeCode.bend as C
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./SizeLive.bend as L
import ./SizeExit.bend as X
import ./SizeConnect.bend as N
import ./SizeCursor.bend as U
import ./Signed.bend as Z
import ./SizeLoop.bend as O

import ./SizeGate.bend as E
import ./SizeStep.bend as T
import ./SizeNext.bend as Y

def through(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,c: D.Class,+m: Nat) -> D.Reply:
  Y.onward(t,xs,S.row_at(xs,j),T.change(s,xs,ys,j,c,m),m)

def run(+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        +i: Nat,+ls: W.Locals,+j: Nat,+c: D.Class,+m: Nat,
        child: N.Query(s,a,xs,m),rest: O.Loop(t,a,xs,m),
        +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
        v: {W.get(ls,3n) == W.Long{D.size(c)} : W.Slot},+length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {Y.read(E.tested(C.code(s),C.code(t),R.owner(a,xs),j,ls,ys,m),m) ==
   L.goal(R.owner(a,xs),i,through(s,t,xs,ys,j,c,m)) : L.View}:
  +p = R.owner(a,xs)
  +op = C.code(s)
  +t1 = C.code(t)
  +f = T.run(op,p,j,ls,ys,m)
  +out = L.goal(p,i,through(s,t,xs,ys,j,c,m))
  %Equal.sym(W.Flow,E.tested(op,t1,p,j,ls,ys,m),W.exec(t1,f,m),Y.join(op,t1,p,j,ls,ys,m)) :
    {Y.read(_,m) == out : L.View}
  Y.proceed(t,a,xs,S.row_at(xs,j),i,ls,m,f,T.change(s,xs,ys,j,c,m),rest,rec,key,
    T.simulate(s,a,xs,ys,ls,m,j,c,child,rec,v,length),Y.length(s,a,xs,ys,j,c,m,length))

def select(+sign: Cmp,+bound: Cmp,+f: W.Flow,+g: W.Flow,+p: W.Slot,+i: Nat,+ls: W.Locals,
           +ys: List<&2,List<&2,Nat>>,+c: D.Class,+m: Nat,+r: D.Reply,
           path: {F.path(f) == E.valid(sign,bound,W.Jump{1n,ls,R.state(ys)},F.path(g)) : W.Flow},
           done: {L.live(ls,R.state(ys)) == L.goal(p,i,D.Sized{c,ys}) : L.View},
           step: {Y.read(g,m) == L.goal(p,i,r) : L.View}) ->
  {Y.read(f,m) == L.goal(p,i,Bool.pick(D.Reply,Cmp.is_ge(sign),
     Bool.pick(D.Reply,Cmp.is_lt(bound),r,D.Failed{}),D.Sized{c,ys})) : L.View}:
  match sign bound:
    case LT{} _: Y.use(f,W.Jump{1n,ls,R.state(ys)},m,L.goal(p,i,D.Sized{c,ys}),path,done)
    case EQ{} LT{}: Y.use(f,g,m,L.goal(p,i,r),path,step)
    case GT{} LT{}: Y.use(f,g,m,L.goal(p,i,r),path,step)
    case EQ{} EQ{}: Y.use(f,W.Trap{},m,L.SizeStop{},path,{==})
    case EQ{} GT{}: Y.use(f,W.Trap{},m,L.SizeStop{},path,{==})
    case GT{} EQ{}: Y.use(f,W.Trap{},m,L.SizeStop{},path,{==})
    case GT{} GT{}: Y.use(f,W.Trap{},m,L.SizeStop{},path,{==})

def dropped(+s: S.Schedule,+t: S.Schedule,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,
            cur: {W.get(ls,4n) == W.Limit{True{},0n} : W.Slot}) ->
  {F.path(W.exec(C.code(S.Visit{s,t}),R.start(ls,ys),m)) == W.Jump{1n,ls,R.state(ys)} : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,4n),W.Limit{True{},0n},cur) :
    {F.path(E.run(C.code(S.Visit{s,t}),ls,ys,_,m)) == W.Jump{1n,ls,R.state(ys)} : W.Flow}
  E.dropped(C.code(s),C.code(t),ls,ys,m)

def apply(+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+j: D.Cursor,+c: D.Class,+m: Nat,+f: W.Flow,
          child: N.Query(s,a,xs,m),rest: O.Loop(t,a,xs,m),
          ok: U.Holds(U.goal(R.owner(a,xs),W.Long{i},ys,j,c),f),
          length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {L.look(W.exec(O.loop(C.code(S.Visit{s,t})),f,m)) ==
    L.goal(R.owner(a,xs),i,D.run(S.Visit{s,t},S.Modulo{m},xs,ys,j,c)) : L.View}:
  match j:
    case D.Outside{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) :
        {L.look(W.exec(O.loop(C.code(S.Visit{s,t})),_,m)) == L.SizeStop{} : L.View}
      {==}
    case D.NoFields{}:
      (same,rec,key,cur,v) = ok
      +ls = L.frame(f)
      +p = R.owner(a,xs)
      +r = L.goal(p,i,D.Sized{c,ys})
      +op = C.code(S.Visit{s,t})
      %Equal.sym(W.Flow,f,R.start(ls,ys),same) : {L.look(W.exec(O.loop(op),_,m)) == r : L.View}
      Y.use(W.exec(op,R.start(ls,ys),m),W.Jump{1n,ls,R.state(ys)},m,r,dropped(s,t,ls,ys,m,cur),
        X.keep(ls,ys,p,i,c,rec,key,v))
    case D.At{+k}:
      (same,rec,key,cur,v) = ok
      +ls = L.frame(f)
      +p = R.owner(a,xs)
      +r : {W.get(ls,0n) == p : W.Slot} = rec
      +id : {W.get(ls,1n) == W.Long{i} : W.Slot} = key
      +val : {W.get(ls,3n) == W.Long{D.size(c)} : W.Slot} = v
      +plan : S.Schedule = S.Visit{s,t}
      +op = C.code(plan)
      +out = L.goal(p,i,D.run(plan,S.Modulo{m},xs,ys,D.At{k},c))
      +g = E.tested(C.code(s),C.code(t),p,k,ls,ys,m)
      %Equal.sym(W.Flow,f,R.start(ls,ys),same) : {L.look(W.exec(O.loop(op),_,m)) == out : L.View}
      select(Z.compare(k,0n),Nat.cmp(k,S.rows(xs)),W.exec(op,R.start(ls,ys),m),g,p,i,ls,ys,c,m,
        through(s,t,xs,ys,k,c,m),E.simulate(a,xs,ys,ls,m,C.code(s),C.code(t),k,r,cur),
        X.keep(ls,ys,p,i,c,r,id,val),run(s,t,a,xs,ys,i,ls,k,c,m,child,rest,r,id,val,length))

def simulate(+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
             child: N.Query(s,a,xs,m),rest: O.Loop(t,a,xs,m)) -> O.Loop(S.Visit{s,t},a,xs,m):
  +ys => +i => +j => +c => +f => ok => length =>
    +plan : S.Schedule = S.Visit{s,t}
    +code = O.loop(C.code(plan))
    +p = R.owner(a,xs)
    +out = L.goal(p,i,D.run(plan,S.Modulo{m},xs,ys,j,c))
    L.use(W.exec(code,f,m),W.exec(code,F.path(f),m),out,F.through(code,f,m),
      apply(s,t,a,xs,ys,i,j,c,m,F.path(f),child,rest,U.evidence(f,U.goal(p,W.Long{i},ys,j,c),ok),length))
