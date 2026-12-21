import Base
import ./Signed.bend as Z
import ./SizeClass.bend as Size
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as F
import ./CallPath.bend as P
import ./SizeLive.bend as L
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./SizeFrame.bend as H
import ./ImageTypeRule.bend as X
import ./RegionCode.bend as C
import ./RegionLoop.bend as U
import ./RegionRule.bend as D
import ./RegionCache.bend as E
import ./RegionProbe.bend as B
import ./RegionImageCall.bend as I
import ./RegionRows.bend as Rows
import ./RegionDispatch.bend as Cases
import ./RegionPublish.bend as Cache

def last() -> W.Code:
  W.Step{W.Get{2n},W.End{}}

def leave(f: W.Flow,m: Nat) -> W.Flow:
  W.exec(last(),W.leave(f),m)

def store() -> W.Code:
  A.after(5n,C.main())

def tail(s: S.Schedule,a: R.ABI,xs: List<&2,List<&2,Nat>>) -> W.Code:
  W.Step{W.Const64{0n},W.Step{W.Set{3n},W.Block{I.branch(s,a,xs),store()}}}

def exit(t: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  leave(W.exec(t,f,m),m)

# All three returns leave the outer block through label zero. The final
# local carries a full i64 on a miss and a sign-extended i32 on a hit.
def found(+t: W.Code,+f: W.Flow,+m: Nat,+ys: List<&2,List<&2,Nat>>,+w: Nat,
          ok: K.Holds(K.FoundSize{W.Long{w},R.state(ys)},f)) ->
  {R.finish(exit(t,f,m)) == U.end(E.Width{w,ys}) : W.Flow}:
  (same,value) = ok
  +ls = K.frame(f)
  +st = R.state(ys)
  +out = U.end(E.Width{w,ys})
  +jump : W.Flow = W.Jump{0n,ls,st}
  +stack = W.push(W.get(ls,2n),ls,W.EmptyStack{},st)
  %Equal.sym(W.Flow,f,jump,same) : {R.finish(exit(t,_,m)) == out : W.Flow}
  %J.jump(t,m,0n,ls,st) : {R.finish(leave(_,m)) == out : W.Flow}
  %Equal.sym(W.Flow,W.exec(W.End{},stack,m),stack,F.end_in(stack,m,W.scratch())) : {R.finish(_) == out : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,2n),W.Long{w},value) :
    {R.finish(W.push(_,ls,W.EmptyStack{},st)) == out : W.Flow}
  {==}

def written(+f: W.Flow,+m: Nat,+ys: List<&2,List<&2,Nat>>,+w: Nat,
            ok: {K.read(f) == K.FoundSize{W.Long{w},R.state(ys)} : K.Read}) ->
  {R.finish(leave(f,m)) == U.end(E.Width{w,ys}) : W.Flow}:
  +g = F.path(f)
  +out = U.end(E.Width{w,ys})
  R.use(leave(f,m),leave(g,m),out,
    P.continue(last(),W.leave(f),W.leave(g),m,F.leaving(f)),
    (%F.end_in(g,m,W.scratch()) : {R.finish(leave(_,m)) == out : W.Flow}
      found(W.End{},g,m,ys,w,K.evidence(f,K.FoundSize{W.Long{w},R.state(ys)},ok))))

# The final write runs on the receiver returned by the entire branch.
# Its row count is preserved through the classifier and all field visits.
def Publish(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+w: Nat -> @+ls: W.Locals ->
  @+owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot} ->
  @+key: {W.get(ls,1n) == W.Long{i} : W.Slot} ->
  @acc: {W.get(ls,3n) == W.Long{w} : W.Slot} ->
  @+inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool} ->
  {K.read(W.exec(store(),R.start(ls,ys),m)) == K.FoundSize{W.Long{w},R.state(E.changed(ys,i,w))} : K.Read}

def write(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+f: W.Flow,+r: E.Reply,
          publish: Publish(a,xs,i,m),ok: L.Holds(U.goal(R.owner(a,xs),i,r),f),
          +inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
          count: Rows.Held(H.Count{},S.rows(R.initial(a)),r)) ->
  {R.finish(exit(store(),f,m)) == U.end(E.write(S.Modulo{m},i,r)) : W.Flow}:
  match r:
    case E.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {R.finish(exit(store(),_,m)) == W.Trap{} : W.Flow}
      {==}
    case E.Width{+w,+ys}:
      (same,owner,key,acc) = ok
      +ls = L.frame(f)
      +zs = E.changed(ys,i,w)
      +out = U.end(E.write(S.Modulo{m},i,E.Width{w,ys}))
      %Equal.sym(W.Flow,f,R.start(ls,ys),same) : {R.finish(exit(store(),_,m)) == out : W.Flow}
      %Equal.sym(Nat,S.rows(ys),S.rows(R.initial(a)),count) :
        {R.finish(exit(store(),R.start(ls,ys),m)) ==
         U.end(Bool.pick(E.Reply,Bool.and(Nat.is_lt(i,_),True{}),E.Width{w,zs},E.Failed{})) : W.Flow}
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(R.initial(a))),True{},inside) :
        {R.finish(exit(store(),R.start(ls,ys),m)) ==
         U.end(Bool.pick(E.Reply,Bool.and(_,True{}),E.Width{w,zs},E.Failed{})) : W.Flow}
      written(W.exec(store(),R.start(ls,ys),m),m,zs,w,publish(ys,w,ls,owner,key,acc,inside))

def Dispatch(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) -> Type:
  @+ls: W.Locals -> @+owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot} ->
  @+key: {W.get(ls,1n) == W.Long{i} : W.Slot} -> @+zero: {W.get(ls,3n) == W.Long{0n} : W.Slot} ->
  @+inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool} -> I.Dispatch(s,a,xs,i,ls,m)

def miss(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
         +f: W.Flow,dispatch: Dispatch(s,a,xs,i,m),publish: Publish(a,xs,i,m),
         ok: K.Holds(K.NeedSize{R.owner(a,xs),W.Long{i},R.state(ys)},f),
         +inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
         +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {R.finish(exit(tail(s,a,xs),f,m)) == U.end(E.write(S.Modulo{m},i,I.miss(s,m,xs,ys,i))) : W.Flow}:
  (same,owner,key) = ok
  +ls = K.frame(f)
  +owner : {W.get(ls,0n) == R.owner(a,xs) : W.Slot} = owner
  +key : {W.get(ls,1n) == W.Long{i} : W.Slot} = key
  +start : W.Locals = W.SetAt{3n,W.Long{0n},ls}
  +r = I.miss(s,m,xs,ys,i)
  +g = W.leave(W.exec(I.branch(s,a,xs),R.start(start,ys),m))
  +next = F.path(g)
  +out = U.end(E.write(S.Modulo{m},i,r))
  %Equal.sym(W.Flow,f,R.start(ls,ys),same) :
    {R.finish(exit(tail(s,a,xs),_,m)) == out : W.Flow}
  R.use(exit(store(),g,m),exit(store(),next,m),out,
    P.block(last(),W.exec(store(),g,m),W.exec(store(),next,m),m,F.through(store(),g,m)),
    write(a,xs,i,m,next,r,publish,
      L.evidence(g,U.goal(R.owner(a,xs),i,r),I.execute(s,a,xs,ys,i,start,m,owner,key,length,
        dispatch(start,owner,key,{==},inside))),inside,I.count(s,a,xs,ys,i,m,length)))

def answer(+s: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           outside: Bool,inside: Bool,hit: Bool) -> E.Reply:
  Bool.pick(E.Reply,outside,E.Width{0n,ys},Bool.pick(E.Reply,Bool.and(inside,True{}),
    Bool.pick(E.Reply,hit,E.Width{E.cached(ys,i),ys},E.write(S.Modulo{m},i,I.miss(s,m,xs,ys,i))),E.Failed{}))

def choose(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
           +f: W.Flow,+outside: Bool,+inside: Bool,+hit: Bool,dispatch: Dispatch(s,a,xs,i,m),publish: Publish(a,xs,i,m),
           ok: K.Holds(B.answer(R.owner(a,xs),i,R.state(ys),outside,inside,hit,E.cached(ys,i)),f),
           range: {Nat.is_lt(i,S.rows(R.initial(a))) == inside : Bool},
           length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {R.finish(exit(tail(s,a,xs),f,m)) == U.end(answer(s,m,xs,ys,i,outside,inside,hit)) : W.Flow}:
  match outside inside hit:
    case True{} _ _: found(tail(s,a,xs),f,m,ys,0n,ok)
    case False{} False{} _:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {R.finish(exit(tail(s,a,xs),_,m)) == W.Trap{} : W.Flow}
      {==}
    case False{} True{} True{}: found(tail(s,a,xs),f,m,ys,E.cached(ys,i),ok)
    case False{} True{} False{}: miss(s,a,xs,ys,i,m,f,dispatch,publish,ok,range,length)

def compile(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            +top: Bool,+ls: W.Locals,dispatch: Dispatch(s,a,xs,i,m),publish: Publish(a,xs,i,m),
            +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {R.finish(exit(tail(s,a,xs),B.run(a,xs,ys,i,top,ls,m),m)) ==
   U.end(D.run(S.Query{s},S.Modulo{m},1n,xs,ys,Size.At{i},0n)) : W.Flow}:
  +f = B.run(a,xs,ys,i,top,ls,m)
  +g = F.path(f)
  +outside = X.outside(i,R.initial(a))
  +inside = Nat.is_lt(i,S.rows(R.initial(a)))
  +hit = E.hit(ys,i)
  +k = B.answer(R.owner(a,xs),i,R.state(ys),outside,inside,hit,E.cached(ys,i))
  +t = tail(s,a,xs)
  %Equal.sym(Nat,S.rows(ys),S.rows(R.initial(a)),length) :
    {R.finish(exit(t,f,m)) == U.end(answer(s,m,xs,ys,i,
      Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,_))),Nat.is_lt(i,_),hit)) : W.Flow}
  R.use(exit(t,f,m),exit(t,g,m),U.end(answer(s,m,xs,ys,i,outside,inside,hit)),
    P.block(last(),W.exec(t,f,m),W.exec(t,g,m),m,F.through(t,f,m)),
    choose(s,a,xs,ys,i,m,g,outside,inside,hit,dispatch,publish,
      K.evidence(f,k,B.simulate(top,a,xs,ys,i,ls,m)),{==},length))

def enter(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
          dispatch: @+i: Nat -> Dispatch(s,a,xs,i,m),publish: @+i: Nat -> Publish(a,xs,i,m)) ->
  U.Query(S.Query{s},a,xs,m):
  +ys => +i => +top => +ls => length =>
    +f = R.start(K.params(top,R.owner(a,xs),i,ls),ys)
    +c = J.prefix(B.body())
    +t = tail(s,a,xs)
    +lhs = W.exec(J.emit(c,t),f,m)
    +rhs = W.exec(t,B.run(a,xs,ys,i,top,ls,m),m)
    +out = U.end(D.run(S.Query{s},S.Modulo{m},1n,xs,ys,Size.At{i},0n))
    %Equal.sym(W.Flow,lhs,rhs,J.compose(c,t,f,m)) :
      {R.finish(leave(_,m)) == out : W.Flow}
    compile(s,a,xs,ys,i,m,top,ls,dispatch(i),publish(i),length)

# Discharge both continuations with the optimized bodies. Only the
# induction hypothesis for the strictly smaller visits remains.
def query(+fields: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,ih: U.Loops(fields,a,xs,m)) ->
  U.Query(S.Query{fields},a,xs,m):
  enter(fields,a,xs,m,
    +i => +ls => +owner => +key => +zero => +inside => +ys => +length =>
      Cases.execute(fields,a,xs,ys,i,m,ls,ih,owner,key,zero,inside,length),
    +i => +ys => +w => +ls => +owner => +key => acc => +inside =>
      Cache.execute(a,xs,ys,i,w,ls,m,owner,key,acc,inside))
