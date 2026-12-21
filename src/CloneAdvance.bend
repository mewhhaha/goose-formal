import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SizeReturn.bend as R
import ./SizeClass.bend as H
import ./ImageTypeRule.bend as X
import ./CloneTest.bend as T
import ./CloneGuard.bend as B
import ./CloneLoop.bend as U
import ./CloneAttempt.bend as A
import ./CloneContinue.bend as N
import ./CloneRule.bend as Z
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J

def continue(+c: W.Code,+f: W.Flow,+m: Nat,+v: W.Locals,+r: X.Reply,+want: U.View,
             ok: {F.path(f) == T.response(v,r) : W.Flow},
             done: {B.read(W.exec(c,W.leave(T.response(v,r)),m),m) == want : U.View}) ->
  {B.read(W.exec(c,W.leave(f),m),m) == want : U.View}:
  +g = W.leave(T.response(v,r))
  +x = W.exec(c,W.leave(f),m)
  +y = W.exec(c,g,m)
  +lhs = F.path(x)
  +rhs = F.path(y)
  +mid = F.path(W.exec(c,F.path(g),m))
  B.use(x,y,m,want,Equal.trans(W.Flow,lhs,mid,rhs,F.exec(c,W.leave(f),m,F.path(g),F.leave(f,T.response(v,r),ok)),
    Equal.sym(W.Flow,rhs,mid,F.through(c,g,m))),done)

def inside(+s: S.Schedule,+t: S.Schedule,+k: U.Scan,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+d: Nat,+j: Nat,+ls: W.Locals,+m: Nat,ih: U.Query(s,a,xs,m),rest: U.Loops(t,a,xs,m),
           +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           +depth: {W.get(ls,2n) == W.Long{d} : W.Slot},zero: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},
           +saved: {W.get(ls,U.alias(k)) == W.Flag{False{}} : W.Slot},
           +cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},
           +count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},+valid: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == True{} : Bool}) ->
  {B.read(B.run(k,U.code(s,1n,a,xs),U.code(t,U.mode(k),a,xs),ls,ys,m),m) ==
    U.goal(R.owner(a,xs),i,d,N.tail(t,k,xs,j,d,m,T.change(k,s,xs,ys,j,d,m))) : U.View}:
  +p = R.owner(a,xs)
  +op = U.code(s,1n,a,xs)
  +c = T.advance(k,U.code(t,U.mode(k),a,xs))
  +f = W.exec(T.test(k,op),R.start(ls,ys),m)
  +v = T.caller(k,p,ls,j,T.hit(k,xs,j))
  +r = T.change(k,s,xs,ys,j,d,m)
  continue(c,f,m,v,r,U.goal(p,i,d,N.tail(t,k,xs,j,d,m,r)),
    T.execute(k,s,a,xs,ys,j,d,ls,m,ih,rec,depth,saved,cursor,valid,count),
    N.after(k,t,a,xs,ys,i,d,j,v,m,r,rest,T.kept(k,p,i,j,d,ls,T.hit(k,xs,j),(rec,key,depth,zero,saved,cursor)),
      valid,count,N.length(s,k,xs,ys,j,d,m)))

def outside(+k: U.Scan,+child: W.Code,+rest: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+m: Nat,
            rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},
            invalid: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == False{} : Bool}) ->
  {B.read(B.run(k,child,rest,ls,ys,m),m) == U.LoopTrap{} : U.View}:
  +f = W.exec(T.test(k,child),R.start(ls,ys),m)
  +c = T.advance(k,rest)
  continue(c,f,m,ls,X.Failed{},U.LoopTrap{},T.invalid(k,child,a,xs,ys,j,ls,m,rec,cursor,invalid),
    (%J.stop(c,m) : {B.read(_,m) == U.LoopTrap{} : U.View} {==}))

def choose(+b: Bool,+s: S.Schedule,+t: S.Schedule,+k: U.Scan,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+j: Nat,+ls: W.Locals,+m: Nat,
           ih: U.Query(s,a,xs,m),rest: U.Loops(t,a,xs,m),
           rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           depth: {W.get(ls,2n) == W.Long{d} : W.Slot},zero: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},
           saved: {W.get(ls,U.alias(k)) == W.Flag{False{}} : W.Slot},cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},
           count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},valid: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == b : Bool}) ->
  {B.read(B.run(k,U.code(s,1n,a,xs),U.code(t,U.mode(k),a,xs),ls,ys,m),m) ==
    U.goal(R.owner(a,xs),i,d,Bool.pick(X.Reply,b,N.tail(t,k,xs,j,d,m,T.change(k,s,xs,ys,j,d,m)),X.Failed{})) : U.View}:
  match b:
    case True{}: inside(s,t,k,a,xs,ys,i,d,j,ls,m,ih,rest,rec,key,depth,zero,saved,cursor,count,valid)
    case False{}: outside(k,U.code(s,1n,a,xs),U.code(t,U.mode(k),a,xs),a,xs,ys,j,ls,m,rec,cursor,valid)

def selected(+test: Bool,+f: W.Flow,+g: W.Flow,+m: Nat,+p: W.Slot,+ls: W.Locals,
             +i: Nat,+d: Nat,+ys: List<&2,List<&2,Nat>>,+r: X.Reply,
             ok: {F.path(f) == Bool.pick(W.Flow,test,F.path(g),W.Jump{1n,ls,R.state(ys)}) : W.Flow},
             pass: {B.read(g,m) == U.goal(p,i,d,r) : U.View},
             done: {U.live(ls,R.state(ys)) == U.goal(p,i,d,X.Flagged{False{},ys}) : U.View}) ->
  {B.read(f,m) == U.goal(p,i,d,Bool.pick(X.Reply,test,r,X.Flagged{False{},ys})) : U.View}:
  match test:
    case False{}: B.use(f,W.Jump{1n,ls,R.state(ys)},m,U.goal(p,i,d,X.Flagged{False{},ys}),ok,done)
    case True{}: B.use(f,g,m,U.goal(p,i,d,r),ok,pass)

def empty(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) ->
  U.Loops(S.Exhausted{},a,xs,m):
  +k => +ys => +i => +d => +j => +ls => rec => key => depth => zero => saved => cursor => count => {==}

def visit(+s: S.Schedule,+t: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
          ih: U.Query(s,a,xs,m),rest: U.Loops(t,a,xs,m)) -> U.Loops(S.Visit{s,t},a,xs,m):
  +k => +ys => +i => +d => +j => +ls => rec => key => depth => zero => saved => cursor => count =>
    +rec = rec
    +key = key
    +depth = depth
    +zero = zero
    +cursor = cursor
    +p = R.owner(a,xs)
    +child = U.code(s,1n,a,xs)
    +next = U.code(t,U.mode(k),a,xs)
    +f = W.exec(B.step(k,child,next),R.start(ls,ys),m)
    +g = B.run(k,child,next,ls,ys,m)
    +valid = Nat.is_lt(U.wide(k,j),S.rows(xs))
    +r = Bool.pick(X.Reply,valid,N.tail(t,k,xs,j,d,m,T.change(k,s,xs,ys,j,d,m)),X.Failed{})
    selected(H.nonnegative(U.wide(k,j)),f,g,m,p,ls,i,d,ys,r,B.decide(k,child,next,ls,ys,j,m,cursor),
      choose(valid,s,t,k,a,xs,ys,i,d,j,ls,m,ih,rest,rec,key,depth,zero,saved,cursor,count,{==}),
      B.exit(ls,p,i,d,ys,False{},rec,key,depth,zero))
