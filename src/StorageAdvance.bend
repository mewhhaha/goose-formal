import Base
import ./CallPath.bend as B
import ./CloneStable.bend as K
import ./CodeJoin.bend as J
import ./ImageTypeRule.bend as X
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeFrame.bend as V
import ./SizeReturn.bend as R
import ./StorageCode.bend as C
import ./StorageFetch.bend as H
import ./StorageLoop.bend as U
import ./StorageRule.bend as Q
import ./StorageSlot.bend as L
import ./StorageStable.bend as E
import ./StorageTest.bend as T
import ./Wasm.bend as W

# Leave the loop label and the block around it.
def close(f: W.Flow,+m: Nat) -> W.Flow:
  W.exec(W.End{},W.leave(W.exec(W.End{},W.leave(f),m)),m)

def read(f: W.Flow,m: Nat) -> U.View:
  U.look(close(f,m))

def use(+f: W.Flow,+g: W.Flow,+m: Nat,+r: U.View,
        ok: {F.path(f) == F.path(g) : W.Flow},done: {read(g,m) == r : U.View}) ->
  {read(f,m) == r : U.View}:
  U.use(close(f,m),close(g,m),r,
    B.block(W.End{},W.exec(W.End{},W.leave(f),m),W.exec(W.End{},W.leave(g),m),m,
      B.block(W.End{},f,g,m,ok)),done)

def locals(+ls: W.Locals,+row: List<&2,Nat>) -> W.Locals:
  W.SetAt{10n,W.Long{D.wide(row,6n)},ls}

def advance(+next: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +j: Nat,+ls: W.Locals,+m: Nat) ->
  {F.path(W.exec(H.advance(next),R.start(H.ready(R.owner(a,xs),ls,j),ys),m)) ==
   F.path(W.exec(next,R.start(locals(H.ready(R.owner(a,xs),ls,j),S.row_at(xs,j)),ys),m)) : W.Flow}:
  {==}

# The bits needed by one more pass.
def Keep(+p: W.Slot,+i: Nat,+ls: W.Locals) -> Type:
  {W.get(ls,0n) == p : W.Slot} &
  {W.get(ls,1n) == W.Long{i} : W.Slot} &
  {W.get(ls,5n) == W.Flag{True{}} : W.Slot} &
  {W.get(ls,3n) == W.Flag{False{}} : W.Slot}

def tail(+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat,r: X.Reply) -> X.Reply:
  Q.onward(r,S.row_at(xs,j),+zs => +at => Q.run(t,S.Modulo{m},xs,zs,at))

def after(+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+j: Nat,+ls: W.Locals,+m: Nat,+r: X.Reply,rest: U.Loops(t,a,xs,m),
          ok: Keep(R.owner(a,xs),i,ls),length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
          count: K.Held(V.Count{},S.rows(ys),r)) ->
  {read(W.exec(H.advance(C.code(t)),W.leave(T.response(H.ready(R.owner(a,xs),ls,j),r)),m),m) ==
    U.goal(R.owner(a,xs),i,tail(t,xs,j,m,r)) : U.View}:
  match r:
    case X.Failed{}:
      +c = H.advance(C.code(t))
      %J.stop(c,m) : {read(_,m) == U.LoopTrap{} : U.View}
      {==}
    case X.Flagged{False{},+zs}:
      (rec,key,flag,saved) = ok
      +p = R.owner(a,xs)
      +c = H.advance(C.code(t))
      +v : W.Locals = W.SetAt{5n,W.Flag{False{}},H.ready(p,ls,j)}
      %J.jump(c,m,1n,v,R.state(zs)) : {read(_,m) == U.goal(p,i,X.Flagged{False{},zs}) : U.View}
      U.exit(v,p,i,zs,False{},rec,key,{==})
    case X.Flagged{True{},+zs}:
      (rec,key,flag,saved) = ok
      +p = R.owner(a,xs)
      +c = C.code(t)
      +v = H.ready(p,ls,j)
      +w = locals(v,S.row_at(xs,j))
      use(W.exec(H.advance(c),R.start(v,zs),m),W.exec(c,R.start(w,zs),m),m,U.goal(p,i,tail(t,xs,j,m,X.Flagged{True{},zs})),
        advance(c,a,xs,zs,j,ls,m),
        rest(zs,i,D.wide(S.row_at(xs,j),6n),w,rec,key,flag,saved,{==},
          Equal.trans(Nat,S.rows(zs),S.rows(ys),S.rows(R.initial(a)),count,length)))

def through(+c: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+want: U.View,ok: {F.path(f) == g : W.Flow},
            done: {read(W.exec(c,W.leave(g),m),m) == want : U.View}) ->
  {read(W.exec(c,W.leave(f),m),m) == want : U.View}:
  +x = F.path(W.exec(c,W.leave(f),m))
  +y = F.path(W.exec(c,W.leave(g),m))
  +z = F.path(W.exec(c,F.path(W.leave(g)),m))
  use(W.exec(c,W.leave(f),m),W.exec(c,W.leave(g),m),m,want,
    Equal.trans(W.Flow,x,z,y,F.exec(c,W.leave(f),m,F.path(W.leave(g)),F.leave(f,g,ok)),
      Equal.sym(W.Flow,y,z,F.through(c,W.leave(g),m))),done)

def length(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat) ->
  K.Held(V.Count{},S.rows(ys),T.change(s,xs,ys,j,m)):
  K.pick(V.Count{},S.rows(ys),T.hit(xs,j),T.reply(s,xs,ys,j,m),X.Flagged{True{},ys},
    E.frame(s,V.Count{},S.Modulo{m},xs,ys,D.At{T.key(xs,j)},{==}),{==})

def inside(+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+j: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(s,a,xs,m),rest: U.Loops(t,a,xs,m),
           +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           flag: {W.get(ls,5n) == W.Flag{True{}} : W.Slot},+saved: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},
           +count: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {read(H.tested(C.code(s),C.code(t),R.owner(a,xs),j,ls,ys,m),m) ==
    U.goal(R.owner(a,xs),i,tail(t,xs,j,m,T.change(s,xs,ys,j,m))) : U.View}:
  +p = R.owner(a,xs)
  +r = T.change(s,xs,ys,j,m)
  +v = H.ready(p,ls,j)
  through(H.advance(C.code(t)),W.exec(H.test(C.code(s)),R.start(v,ys),m),T.response(v,r),m,
    U.goal(p,i,tail(t,xs,j,m,r)),T.execute(s,a,xs,ys,j,ls,m,ih,rec,saved,count),
    after(t,a,xs,ys,i,j,ls,m,r,rest,(rec,key,flag,saved),count,length(s,xs,ys,j,m)))

def choose(+sign: Cmp,+bound: Cmp,+f: W.Flow,+g: W.Flow,+m: Nat,+p: W.Slot,+ls: W.Locals,
           +i: Nat,+ys: List<&2,List<&2,Nat>>,+r: X.Reply,
           ok: {F.path(f) == L.valid(sign,bound,W.Jump{1n,ls,R.state(ys)},F.path(g)) : W.Flow},
           pass: {read(g,m) == U.goal(p,i,r) : U.View},
           done: {U.live(ls,R.state(ys)) == U.goal(p,i,X.Flagged{True{},ys}) : U.View}) ->
  {read(f,m) == U.goal(p,i,Bool.pick(X.Reply,Cmp.is_ge(sign),
    Bool.pick(X.Reply,Cmp.is_lt(bound),r,X.Failed{}),X.Flagged{True{},ys})) : U.View}:
  match sign bound:
    case LT{} _: use(f,W.Jump{1n,ls,R.state(ys)},m,U.goal(p,i,X.Flagged{True{},ys}),ok,done)
    case EQ{} LT{}: use(f,g,m,U.goal(p,i,r),ok,pass)
    case EQ{} EQ{}: use(f,W.Trap{},m,U.LoopTrap{},ok,{==})
    case EQ{} GT{}: use(f,W.Trap{},m,U.LoopTrap{},ok,{==})
    case GT{} LT{}: use(f,g,m,U.goal(p,i,r),ok,pass)
    case GT{} EQ{}: use(f,W.Trap{},m,U.LoopTrap{},ok,{==})
    case GT{} GT{}: use(f,W.Trap{},m,U.LoopTrap{},ok,{==})

def empty(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> U.Loops(S.Exhausted{},a,xs,m):
  +ys => +i => +j => +ls => rec => key => flag => saved => cursor => count => {==}

def visit(+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
          ih: U.Query(s,a,xs,m),rest: U.Loops(t,a,xs,m)) -> U.Loops(S.Visit{s,t},a,xs,m):
  +ys => +i => +j => +ls => rec => key => flag => saved => cursor => count =>
    +rec = rec
    +key = key
    +flag = flag
    +p = R.owner(a,xs)
    +c = C.code(s)
    +d = C.code(t)
    choose(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),W.exec(C.step(c,d),R.start(ls,ys),m),
      H.tested(c,d,p,j,ls,ys,m),m,p,ls,i,ys,tail(t,xs,j,m,T.change(s,xs,ys,j,m)),
      H.simulate(a,xs,ys,ls,m,c,d,j,rec,cursor),
      inside(s,t,a,xs,ys,i,j,ls,m,ih,rest,rec,key,flag,saved,count),
      U.exit(ls,p,i,ys,True{},rec,key,flag))
