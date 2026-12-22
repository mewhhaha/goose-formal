import Base
import ./CodeJoin.bend as J
import ./RegionCache.bend as E
import ./RegionCode.bend as C
import ./RegionLoop.bend as U
import ./RegionRows.bend as H
import ./RegionRule.bend as D
import ./RegionStage.bend as T
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as A
import ./SizeCursor.bend as B
import ./SizeFrame.bend as K
import ./SizeLive.bend as L
import ./SizeNext.bend as N
import ./SizeReturn.bend as R
import ./Wasm.bend as W

# The step ends at the rewritten backedge. The continuation follows
# the full step, including the empty Loop at the former branch.
def join(+k: U.Scan,+child: W.Code,+tail: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(C.step(U.mode(k),child,tail),f,m) ==
   W.exec(tail,W.exec(C.step(U.mode(k),child,W.End{}),f,m),m) : W.Flow}:
  match k:
    case U.Fields{}: J.compose(J.prefix(C.step(0n,child,W.End{})),tail,f,m)
    case U.Items{}: J.compose(J.prefix(C.step(1n,child,W.End{})),tail,f,m)
    case U.Variants{}: J.compose(J.prefix(C.step(2n,child,W.End{})),tail,f,m)

def row(+k: U.Scan,+xs: List<&2,List<&2,Nat>>,+j: Nat) -> List<&2,Nat>:
  S.row_at(xs,U.wide(k,j))

def change(+k: U.Scan,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+acc: Nat,+m: Nat) -> E.Reply:
  +n = row(k,xs,j)
  +child = D.run(s,S.Modulo{m},1n,xs,ys,A.At{A.wide(n,10n)},0n)
  Bool.pick(E.Reply,D.active(U.mode(k),n),D.combine(S.Modulo{m},U.mode(k),acc,child),E.Width{acc,ys})

def length(+k: U.Scan,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
           +acc: Nat,+m: Nat,ok: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  H.Held(K.Count{},S.rows(R.initial(a)),T.change(k,s,xs,ys,j,acc,m)):
  +q : K.Probe = K.Count{}
  +p : S.Policy = S.Modulo{m}
  +n = row(k,xs,j)
  +at : A.Cursor = A.At{A.wide(n,10n)}
  +child = D.run(s,p,1n,xs,ys,at,0n)
  +skip : E.Reply = E.Width{acc,ys}
  +mode = U.mode(k)
  +count = S.rows(ys)
  %ok : H.Held(q,_,T.change(k,s,xs,ys,j,acc,m))
  H.keep(q,count,Nat.is_lt(U.wide(k,j),S.rows(xs)),change(k,s,xs,ys,j,acc,m),E.Failed{},
    H.keep(q,count,D.active(mode,n),D.combine(p,mode,acc,child),skip,
      H.combine(q,count,p,mode,acc,child,H.frame(s,q,p,1n,xs,ys,at,0n,{==})),{==}),Unit{})

def onward(+k: U.Scan,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+j: Nat,r: E.Reply,+m: Nat) -> E.Reply:
  D.onward(r,row(k,xs,j),+ys => +at => +w => D.run(t,S.Modulo{m},U.mode(k),xs,ys,at,w))

def move(+k: U.Scan,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +j: Nat,+w: Nat,+m: Nat) ->
  {U.result(t,k,xs,ys,T.next(k,xs,j),w,m) == onward(k,t,xs,j,E.Width{w,ys},m) : E.Reply}:
  +n = S.cell(row(k,xs,j),6n)
  %U.extend(k,n) :
    {U.result(t,k,xs,ys,T.next(k,xs,j),w,m) == D.run(t,S.Modulo{m},U.mode(k),xs,ys,A.At{_},w) : E.Reply}
  {==}

# On the selected path a successful step restarts with an empty stack.
# The two labels around that path are exactly the ones in U.loop.
def extract(+k: U.Scan,+op: W.Code,+p: W.Slot,+i: Nat,+j: Nat,+w: Nat,+ys: List<&2,List<&2,Nat>>,
            +f: W.Flow,+m: Nat,+v: L.View,entry: U.Holds(k,U.entry(k,p,i,j,w,ys),f),
            ih: {L.look(W.exec(U.loop(op),f,m)) == v : L.View}) ->
  {N.read(W.exec(op,f,m),m) == v : L.View}:
  (same,r,key,cursor,x) = entry
  +eq : {f == R.start(L.frame(f),ys) : W.Flow} = same
  +base = R.start(L.frame(f),ys)
  %Equal.sym(W.Flow,f,base,eq) : {N.read(W.exec(op,_,m),m) == v : L.View}
  %eq : {L.look(W.exec(U.loop(op),_,m)) == v : L.View}
  ih

def proceed(+k: U.Scan,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,
            +m: Nat,+f: W.Flow,+r: E.Reply,ih: U.Loops(t,a,xs,m),
            +ok: {U.look(k,f) == T.goal(k,R.owner(a,xs),i,j,xs,r) : B.Head},
            count: H.Held(K.Count{},S.rows(R.initial(a)),r)) ->
  {N.read(W.exec(U.code(t,U.mode(k),a,xs),f,m),m) == U.goal(R.owner(a,xs),i,onward(k,t,xs,j,r,m)) : L.View}:
  match r:
    case E.Failed{}:
      +op = U.code(t,U.mode(k),a,xs)
      +eq : {F.path(f) == W.Trap{} : W.Flow} = U.evidence(k,f,B.NoHead{},ok)
      N.use(W.exec(op,f,m),W.exec(op,W.Trap{},m),m,L.SizeStop{},F.exec(op,f,m,W.Trap{},eq),
        (%J.stop(op,m) : {N.read(_,m) == L.SizeStop{} : L.View} {==}))
    case E.Width{+w,+ys}:
      +p = R.owner(a,xs)
      +g = F.path(f)
      +n = T.next(k,xs,j)
      +v = U.goal(p,i,U.result(t,k,xs,ys,n,w,m))
      +op = U.code(t,U.mode(k),a,xs)
      +loop = U.loop(op)
      %move(k,t,xs,ys,j,w,m) : {N.read(W.exec(op,f,m),m) == U.goal(p,i,_) : L.View}
      N.use(W.exec(op,f,m),W.exec(op,g,m),m,v,F.through(op,f,m),
        extract(k,op,p,i,n,w,ys,g,m,v,U.evidence(k,f,U.entry(k,p,i,n,w,ys),ok),
          L.use(W.exec(loop,g,m),W.exec(loop,f,m),v,
            Equal.sym(W.Flow,F.path(W.exec(loop,f,m)),F.path(W.exec(loop,g,m)),F.through(loop,f,m)),
            ih(k,ys,i,n,w,f,ok,count))))

def branch(+k: U.Scan,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat,+test: Bool,+r: E.Reply) ->
  {onward(k,t,xs,j,Bool.pick(E.Reply,test,r,E.Failed{}),m) ==
   Bool.pick(E.Reply,test,onward(k,t,xs,j,r,m),E.Failed{}) : E.Reply}:
  match test:
    case True{}: {==}
    case False{}: {==}

def continuing(+k: U.Scan,+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,
               +ys: List<&2,List<&2,Nat>>,+j: Nat,+acc: Nat,+m: Nat) -> E.Reply:
  Bool.pick(E.Reply,Nat.is_lt(U.wide(k,j),S.rows(xs)),onward(k,t,xs,j,change(k,s,xs,ys,j,acc,m),m),E.Failed{})

def keep(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+p: W.Slot,+i: Nat,+acc: Nat,
         owner: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         x: {W.get(ls,3n) == W.Long{acc} : W.Slot}) ->
  {L.live(ls,R.state(ys)) == U.goal(p,i,E.Width{acc,ys}) : L.View}:
  +st = R.state(ys)
  %owner : {L.live(ls,st) == L.LiveSize{_,W.Long{i},W.Long{acc},st} : L.View}
  %key : {L.live(ls,st) == L.LiveSize{W.get(ls,0n),_,W.Long{acc},st} : L.View}
  %x : {L.live(ls,st) == L.LiveSize{W.get(ls,0n),W.get(ls,1n),_,st} : L.View}
  {==}

# A negative cursor exits the two-label loop. Appending more code
# preserves this jump even if the guard forks before taking the exit.
def stop(+op: W.Code,+f: W.Flow,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat,+v: L.View,
         halt: {F.path(f) == W.Jump{1n,ls,R.state(ys)} : W.Flow},done: {L.live(ls,R.state(ys)) == v : L.View}) ->
  {N.read(W.exec(op,f,m),m) == v : L.View}:
  +exit : W.Flow = W.Jump{1n,ls,R.state(ys)}
  N.use(W.exec(op,f,m),W.exec(op,exit,m),m,v,F.exec(op,f,m,exit,halt),
    (%J.jump(op,m,1n,ls,R.state(ys)) : {N.read(_,m) == v : L.View} done))

def guard(+k: U.Scan,+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+acc: Nat,+ls: W.Locals,+m: Nat,+sign: Bool,
          rest: U.Loops(t,a,xs,m),len: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
          done: {L.live(ls,R.state(ys)) == U.goal(R.owner(a,xs),i,E.Width{acc,ys}) : L.View},
          halt: @no: {sign == False{} : Bool} -> {F.path(T.run(k,s,a,xs,ys,ls,m)) == W.Jump{1n,ls,R.state(ys)} : W.Flow},
          step: @yes: {sign == True{} : Bool} ->
            {U.look(k,T.run(k,s,a,xs,ys,ls,m)) == T.goal(k,R.owner(a,xs),i,j,xs,T.change(k,s,xs,ys,j,acc,m)) : B.Head}) ->
  {N.read(W.exec(U.code(t,U.mode(k),a,xs),T.run(k,s,a,xs,ys,ls,m),m),m) ==
    U.goal(R.owner(a,xs),i,Bool.pick(E.Reply,sign,continuing(k,s,t,xs,ys,j,acc,m),E.Width{acc,ys})) : L.View}:
  match sign:
    case False{}:
      stop(U.code(t,U.mode(k),a,xs),T.run(k,s,a,xs,ys,ls,m),ls,ys,m,U.goal(R.owner(a,xs),i,E.Width{acc,ys}),halt({==}),done)
    case True{}:
      +f = T.run(k,s,a,xs,ys,ls,m)
      +q = T.change(k,s,xs,ys,j,acc,m)
      %branch(k,t,xs,j,m,Nat.is_lt(U.wide(k,j),S.rows(xs)),change(k,s,xs,ys,j,acc,m)) :
        {N.read(W.exec(U.code(t,U.mode(k),a,xs),f,m),m) == U.goal(R.owner(a,xs),i,_) : L.View}
      proceed(k,t,a,xs,i,j,m,f,q,rest,step({==}),length(k,s,a,xs,ys,j,acc,m,len))

def route(+k: U.Scan,+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+acc: Nat,+ls: W.Locals,+m: Nat,
          rest: U.Loops(t,a,xs,m),len: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
          done: {L.live(ls,R.state(ys)) == U.goal(R.owner(a,xs),i,E.Width{acc,ys}) : L.View},
          halt: @no: {A.nonnegative(U.wide(k,j)) == False{} : Bool} ->
            {F.path(T.run(k,s,a,xs,ys,ls,m)) == W.Jump{1n,ls,R.state(ys)} : W.Flow},
          step: @yes: {A.nonnegative(U.wide(k,j)) == True{} : Bool} ->
            {U.look(k,T.run(k,s,a,xs,ys,ls,m)) == T.goal(k,R.owner(a,xs),i,j,xs,T.change(k,s,xs,ys,j,acc,m)) : B.Head}) ->
  {L.look(W.exec(U.loop(U.code(S.Visit{s,t},U.mode(k),a,xs)),R.start(ls,ys),m)) ==
    U.goal(R.owner(a,xs),i,U.result(S.Visit{s,t},k,xs,ys,j,acc,m)) : L.View}:
  +sub = U.code(s,1n,a,xs)
  +tail = U.code(t,U.mode(k),a,xs)
  +f = R.start(ls,ys)
  +before = W.exec(C.step(U.mode(k),sub,tail),f,m)
  +after = W.exec(tail,T.run(k,s,a,xs,ys,ls,m),m)
  +v = U.goal(R.owner(a,xs),i,U.result(S.Visit{s,t},k,xs,ys,j,acc,m))
  %Equal.sym(W.Flow,before,after,join(k,sub,tail,f,m)) : {N.read(_,m) == v : L.View}
  guard(k,s,t,a,xs,ys,i,j,acc,ls,m,A.nonnegative(U.wide(k,j)),rest,len,done,halt,step)

def apply(+k: U.Scan,+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+acc: Nat,+m: Nat,+f: W.Flow,
          child: U.Query(s,a,xs,m),rest: U.Loops(t,a,xs,m),
          ok: U.Holds(k,U.entry(k,R.owner(a,xs),i,j,acc,ys),f),
          +len: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {L.look(W.exec(U.loop(U.code(S.Visit{s,t},U.mode(k),a,xs)),f,m)) ==
    U.goal(R.owner(a,xs),i,U.result(S.Visit{s,t},k,xs,ys,j,acc,m)) : L.View}:
  (same,o,key,cur,v) = ok
  +ls = L.frame(f)
  +p = R.owner(a,xs)
  +owner : {W.get(ls,0n) == p : W.Slot} = o
  +id : {W.get(ls,1n) == W.Long{i} : W.Slot} = key
  +cursor : {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot} = cur
  +x : {W.get(ls,3n) == W.Long{acc} : W.Slot} = v
  +op = U.loop(U.code(S.Visit{s,t},U.mode(k),a,xs))
  +out = U.goal(p,i,U.result(S.Visit{s,t},k,xs,ys,j,acc,m))
  %Equal.sym(W.Flow,f,R.start(ls,ys),same) : {L.look(W.exec(op,_,m)) == out : L.View}
  route(k,s,t,a,xs,ys,i,j,acc,ls,m,rest,len,keep(ls,ys,p,i,acc,owner,id,x),
    no => T.stop(k,s,a,xs,ys,j,ls,m,cursor,no),
    yes => T.execute(k,s,a,xs,ys,i,j,acc,ls,m,child,owner,id,cursor,x,len,yes))

def visit(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
          child: U.Query(sub,a,xs,m),rest: U.Loops(tail,a,xs,m)) -> U.Loops(S.Visit{sub,tail},a,xs,m):
  +k => +ys => +i => +j => +acc => +f => ok => len =>
    +plan : S.Schedule = S.Visit{sub,tail}
    +code = U.loop(U.code(plan,U.mode(k),a,xs))
    +p = R.owner(a,xs)
    +out = U.goal(p,i,U.result(plan,k,xs,ys,j,acc,m))
    L.use(W.exec(code,f,m),W.exec(code,F.path(f),m),out,F.through(code,f,m),
      apply(k,sub,tail,a,xs,ys,i,j,acc,m,F.path(f),child,rest,U.evidence(k,f,U.entry(k,p,i,j,acc,ys),ok),len))
