import Base
import ./CodeJoin.bend as J
import ./FrameCache.bend as Cache
import ./FrameEnum.bend as E
import ./FrameHit.bend as H
import ./FrameItems.bend as I
import ./FrameLinked.bend as B
import ./FrameMeets.bend as M
import ./FrameOwn.bend as O
import ./FramePublish.bend as Pub
import ./FrameRows.bend as FR
import ./FrameRule.bend as Q
import ./FrameSearch.bend as SE
import ./FrameText.bend as X
import ./FrameTrade.bend as V
import ./FrameTurns.bend as T
import ./GuardScanLimit.bend as GL
import ./ImageTypeRule.bend as TR
import ./RegionCache.bend as C
import ./RegionLoop.bend as RL
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeLive.bend as L
import ./SizeProbe.bend as PP
import ./SizeReturn.bend as R
import ./TailBody.bend as TB
import ./TailCall.bend as K
import ./TailProbe.bend as P
import ./TailRule.bend as U
import ./Wasm.bend as W

# Everything after the cache read: clear the size, search the type and
# write the answer.
def rest(p: X.Parts) -> W.Code:
  X.number(0n,X.set(3n,W.Block{X.search(p),Pub.code()}))

def last() -> W.Code:
  X.get(2n,W.End{})

def goal(r: C.Reply) -> P.Read:
  match r:
    case C.Failed{}: P.Aborted{}
    case C.Width{w,ys}: P.Found{W.Long{w},R.state(ys)}

def present(+b: Bool,-r: C.Reply,ok: {b == True{} : Bool}) -> {goal(Bool.pick(C.Reply,b,r,C.Failed{})) == goal(r) : P.Read}:
  %Equal.sym(Bool,b,True{},ok) : {goal(Bool.pick(C.Reply,_,r,C.Failed{})) == goal(r) : P.Read}
  {==}

def within(+a: R.ABI,+zs: U.Rows(),+i: Nat,count: K.Count(a,zs),here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) -> {Nat.is_lt(i,S.rows(zs)) == True{} : Bool}:
  E.smaller(a,zs,i,count,here)

# The write runs on the exact table that the search left.
def store(+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat,+n: Nat,+f: W.Flow,+r: C.Reply,value: L.Holds(RL.goal(R.owner(a,xs),i,r),f),
          count: M.Held(S.rows(R.initial(a)),r),+here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {P.read(W.limited(Pub.code(),f,m,n)) == goal(Cache.write(i,r)) : P.Read}:
  match r:
    case C.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},value) : {P.read(W.limited(Pub.code(),_,m,n)) == P.Aborted{} : P.Read}
      %J.stop_at(Pub.code(),m,n) : {P.read(_) == P.Aborted{} : P.Read}
      {==}
    case C.Width{+w,+zs}:
      (same,owner,key,acc) = value
      +ls = L.frame(f)
      +c = Pub.code()
      +start = R.start(ls,zs)
      -all : C.Reply = C.Width{w,Cache.changed(zs,i,w)}
      %Equal.sym(P.Read,goal(Bool.pick(C.Reply,Nat.is_lt(i,S.rows(zs)),all,C.Failed{})),goal(all),present(Nat.is_lt(i,S.rows(zs)),all,within(a,zs,i,count,here))) :
        {P.read(W.limited(c,f,m,n)) == _ : P.Read}
      %Equal.sym(W.Flow,f,start,same) : {P.read(W.limited(c,_,m,n)) == goal(all) : P.Read}
      %Equal.sym(W.Flow,W.limited(c,start,m,n),W.exec(c,start,m),GL.same(c,start,m,n,{==})) : {P.read(_) == goal(all) : P.Read}
      Pub.execute(a,xs,zs,i,w,ls,m,owner,key,acc,here)

# A branch out of the body skips all remaining code. The answer is read
# from local 2 at that branch.
def skip(+t: W.Code,+f: W.Flow,+m: Nat,+n: Nat,+r: C.Reply,ok: P.Holds(goal(r),f)) -> {P.read(W.limited(t,f,m,n)) == goal(r) : P.Read}:
  match r:
    case C.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {P.read(W.limited(t,_,m,n)) == P.Aborted{} : P.Read}
      %J.stop_at(t,m,n) : {P.read(_) == P.Aborted{} : P.Read}
      {==}
    case C.Width{+w,+ys}:
      (same,value) = ok
      +ls = P.frame(f)
      +st = R.state(ys)
      +out = goal(C.Width{w,ys})
      %Equal.sym(W.Flow,f,W.Jump{0n,ls,st},same) : {P.read(W.limited(t,_,m,n)) == out : P.Read}
      %J.jump_at(t,m,0n,ls,st,n) : {P.read(_) == out : P.Read}
      %value : {P.Found{W.get(ls,2n),st} == P.Found{_,st} : P.Read}
      {==}

def read(+f: W.Flow,+m: Nat,+n: Nat,+r: C.Reply,ok: P.Holds(goal(r),f)) ->
  {R.finish(W.limited(last(),W.leave(f),m,n)) == RL.end(r) : W.Flow}:
  match r:
    case C.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {R.finish(W.limited(last(),W.leave(_),m,n)) == W.Trap{} : W.Flow}
      {==}
    case C.Width{+w,+ys}:
      (same,value) = ok
      +ls = P.frame(f)
      +st = R.state(ys)
      +out = RL.end(C.Width{w,ys})
      +stack = W.push(W.get(ls,2n),ls,W.EmptyStack{},st)
      %Equal.sym(W.Flow,f,W.Jump{0n,ls,st},same) : {R.finish(W.limited(last(),W.leave(_),m,n)) == out : W.Flow}
      %Equal.sym(W.Flow,W.limited(W.End{},stack,m,n),stack,F.end_limit(stack,m,W.scratch(),n)) : {R.finish(_) == out : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,2n),W.Long{w},value) : {R.finish(W.push(_,ls,W.EmptyStack{},st)) == out : W.Flow}
      {==}

def result(+f: W.Flow,+m: Nat,+n: Nat,+r: C.Reply,ok: {P.read(f) == goal(r) : P.Read}) ->
  {R.finish(W.limited(last(),W.leave(f),m,n)) == RL.end(r) : W.Flow}:
  +x = W.leave(f)
  +y = W.leave(F.path(f))
  +u = F.path(W.limited(last(),x,m,n))
  +v = F.path(W.limited(last(),y,m,n))
  +w = F.path(W.limited(last(),F.path(y),m,n))
  R.use(W.limited(last(),x,m,n),W.limited(last(),y,m,n),RL.end(r),
    Equal.trans(W.Flow,u,w,v,F.exec_at(last(),x,m,n,F.path(y),F.leaving(f)),
      Equal.sym(W.Flow,v,w,F.through_limit(last(),y,m,W.scratch(),n))),
    read(F.path(f),m,n,r,P.evidence(f,goal(r),ok)))

def shown(v: M.View) -> L.View:
  match v:
    case M.Seen{x}: x
    case M.Final{_}: L.SizeStop{}

# The three live locals behind the block of the search.
def looked(+c: W.Code,+f: W.Flow,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,+r: C.Reply,ok: M.Meets(T.nest(0n),c,f,m,n,p,i,r)) ->
  {L.look(W.leave(W.limited(c,f,m,n))) == RL.goal(p,i,r) : L.View}:
  +g = W.leave(W.limited(c,f,m,n))
  +out = RL.goal(p,i,r)
  %F.end_limit(g,m,W.scratch(),n) : {L.look(_) == out : L.View}
  %ok : {shown(M.Seen{L.look(W.limited(W.End{},g,m,n))}) == shown(_) : L.View}
  {==}

def answered(+sub: S.Schedule,+rest: S.Schedule,+m: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> C.Reply:
  Q.image(K.mode(m),xs,i,Q.imaged(K.mode(m),xs,ys,i),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs))

def counted(+sub: S.Schedule,+rest: S.Schedule,+m: Nat,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,length: K.Count(a,ys)) ->
  M.Held(S.rows(R.initial(a)),answered(sub,rest,m,xs,ys,i)):
  +r = answered(sub,rest,m,xs,ys,i)
  %length : M.Held(_,r)
  E.held(S.rows(ys),r,FR.image(S.rows(ys),K.mode(m),xs,i,Q.imaged(K.mode(m),xs,ys,i),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs),
    FR.imaged(K.mode(m),xs,ys,i),+ts => +k => FR.frame(sub,K.mode(m),Q.Owner{},xs,ts,D.At{k},0n),
    +h => +ts => +j => +t => FR.frame(S.Visit{sub,rest},K.mode(m),h,xs,ts,j,t)))

def begins(+a: R.ABI,+xs: U.Rows(),+i: Nat,+ls: W.Locals,own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           bare: {W.shared(ls) == W.BaseLocals{} : W.Locals}) -> SE.Begins(a,xs,i,0n,W.SetAt{3n,W.Long{0n},ls}):
  +v = SE.live(W.SetAt{3n,W.Long{0n},ls})
  %own : {v == SE.Live{_,W.Long{i},W.Long{0n},W.BaseLocals{}} : SE.Live}
  %key : {v == SE.Live{W.get(ls,0n),_,W.Long{0n},W.BaseLocals{}} : SE.Live}
  %bare : {v == SE.Live{W.get(ls,0n),W.get(ls,1n),W.Long{0n},_} : SE.Live}
  {==}

# What the recursion gives to one level of the search.
def Below(-sub: S.Schedule,-rest: S.Schedule,-k: B.Kit,-child: W.Code,-h: W.Code,-b: W.Code,-c: W.Code,-e: W.Code,-a: R.ABI,-xs: U.Rows(),-m: Nat) -> Type:
  @+ys: U.Rows() -> @+i: Nat -> @+ls: W.Locals -> @+length: K.Count(a,ys) -> @+ok: SE.Begins(a,xs,i,0n,ls) -> @+here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool} ->
    @+sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool} ->
      M.Meets(T.nest(0n),X.search(B.parts(k,child,h,b,c,e)),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,answered(sub,rest,m,xs,ys,i))

def missed(+sub: S.Schedule,+rest0: S.Schedule,+k: B.Kit,+child: W.Code,+h: W.Code,+b: W.Code,+c: W.Code,+e: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,
           +length: K.Count(a,ys),here: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
           own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},bare: {W.shared(ls) == W.BaseLocals{} : W.Locals},
           ih: Below(sub,rest0,k,child,h,b,c,e,a,xs,m)) ->
  {P.read(W.limited(rest(B.parts(k,child,h,b,c,e)),R.start(ls,ys),m,1n+S.rows(xs))) == goal(Cache.write(i,answered(sub,rest0,m,xs,ys,i))) : P.Read}:
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +ws : W.Locals = W.SetAt{3n,W.Long{0n},ls}
  +op = X.search(B.parts(k,child,h,b,c,e))
  +start = M.run(ws,ys,W.EmptyStack{})
  +r = answered(sub,rest0,m,xs,ys,i)
  +g = W.leave(W.limited(op,start,m,n))
  +inside : {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool} = (%length : {Nat.is_lt(i,_) == True{} : Bool} here)
  P.use(W.limited(Pub.code(),g,m,n),W.limited(Pub.code(),F.path(g),m,n),goal(Cache.write(i,r)),F.through_limit(Pub.code(),g,m,W.scratch(),n),
    store(a,xs,i,m,n,F.path(g),r,L.evidence(g,RL.goal(p,i,r),looked(op,start,m,n,p,i,r,ih(ys,i,ws,length,begins(a,xs,i,ls,own,key,bare),inside,sign))),
      counted(sub,rest0,m,a,xs,ys,i,length),inside))

def answer(+ys: U.Rows(),+i: Nat,outside: Bool,inside: Bool,hit: Bool,miss: C.Reply) -> C.Reply:
  Bool.pick(C.Reply,outside,C.Width{0n,ys},Bool.pick(C.Reply,Bool.and(inside,True{}),Bool.pick(C.Reply,hit,C.Width{Cache.cached(ys,i),ys},miss),C.Failed{}))

# A cached answer jumps straight to the return label, so neither the
# search nor the write runs.
def chosen(+sub: S.Schedule,+rest0: S.Schedule,+k: B.Kit,+child: W.Code,+h: W.Code,+b: W.Code,+c: W.Code,+e: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat,+f: W.Flow,
           +outside: Bool,+inside: Bool,+hit: Bool,+base: W.Locals,+alone: {W.shared(base) == W.BaseLocals{} : W.Locals},+length: K.Count(a,ys),
           ih: Below(sub,rest0,k,child,h,b,c,e,a,xs,m),
           ok: P.Holds(H.answer(R.owner(a,xs),i,base,R.state(ys),outside,inside,hit,Cache.cached(ys,i)),f),
           far: {TR.outside(i,ys) == outside : Bool},range: {Nat.is_lt(i,S.rows(ys)) == inside : Bool}) ->
  {P.read(W.limited(rest(B.parts(k,child,h,b,c,e)),f,m,1n+S.rows(xs))) ==
   goal(answer(ys,i,outside,inside,hit,Cache.write(i,answered(sub,rest0,m,xs,ys,i)))) : P.Read}:
  match outside inside hit:
    case True{} _ _:
      +q = B.parts(k,child,h,b,c,e)
      skip(rest(q),f,m,1n+S.rows(xs),C.Width{0n,ys},ok)
    case False{} False{} _:
      +q = B.parts(k,child,h,b,c,e)
      skip(rest(q),f,m,1n+S.rows(xs),C.Failed{},ok)
    case False{} True{} True{}:
      +q = B.parts(k,child,h,b,c,e)
      skip(rest(q),f,m,1n+S.rows(xs),C.Width{Cache.cached(ys,i),ys},ok)
    case False{} True{} False{}:
      (same,owner,key,bare) = ok
      +q = B.parts(k,child,h,b,c,e)
      +ls = P.frame(f)
      %Equal.sym(W.Flow,f,R.start(ls,ys),same) :
        {P.read(W.limited(rest(q),_,m,1n+S.rows(xs))) == goal(Cache.write(i,answered(sub,rest0,m,xs,ys,i))) : P.Read}
      missed(sub,rest0,k,child,h,b,c,e,a,xs,ys,i,ls,m,length,range,
        TB.natural(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))),far),owner,key,Equal.trans(W.Locals,W.shared(ls),W.shared(base),W.BaseLocals{},bare,alone),ih)

# The parts in the order of the body.
def parts(+k: B.Kit,+child: W.Code,+h: W.Code,+b: W.Code,+c: W.Code,+e: W.Code) ->
  {B.whole(k,child,h,b,c,e) == W.Block{J.emit(J.prefix(H.body()),rest(B.parts(k,child,h,b,c,e))),last()} : W.Code}:
  {==}

def framed(+top: Bool,+c: W.Code,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+r: C.Reply,
           same: {c == W.Block{J.emit(J.prefix(H.body()),t),last()} : W.Code},
           ok: {P.read(W.limited(t,F.path(H.run(top,a,xs,ys,i,ls,m,n)),m,n)) == goal(r) : P.Read}) ->
  {R.finish(W.limited(c,R.start(PP.params(top,R.owner(a,xs),i,ls),ys),m,n)) == RL.end(r) : W.Flow}:
  +op = J.prefix(H.body())
  +start = R.start(PP.params(top,R.owner(a,xs),i,ls),ys)
  +f = H.run(top,a,xs,ys,i,ls,m,n)
  %Equal.sym(W.Code,c,W.Block{J.emit(op,t),last()},same) : {R.finish(W.limited(_,start,m,n)) == RL.end(r) : W.Flow}
  %Equal.sym(W.Flow,W.limited(J.emit(op,t),start,m,n),W.limited(t,f,m,n),J.compose_at(op,t,start,m,n)) :
    {R.finish(W.limited(last(),W.leave(_),m,n)) == RL.end(r) : W.Flow}
  result(W.limited(t,f,m,n),m,n,r,P.use(W.limited(t,f,m,n),W.limited(t,F.path(f),m,n),goal(r),F.through_limit(t,f,m,W.scratch(),n),ok))

def reply(+sub: S.Schedule,+rest0: S.Schedule,+m: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {answer(ys,i,TR.outside(i,ys),Nat.is_lt(i,S.rows(ys)),Cache.hit(ys,i),Cache.write(i,answered(sub,rest0,m,xs,ys,i))) ==
   Q.run(S.Query{S.Visit{sub,rest0}},K.mode(m),Q.Owner{},xs,ys,D.At{i},0n) : C.Reply}:
  {==}

def whole(+top: Bool,+sub: S.Schedule,+rest0: S.Schedule,+k: B.Kit,+child: W.Code,+h: W.Code,+b: W.Code,+c: W.Code,+e: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,
          +length: K.Count(a,ys),+bare: {W.shared(ls) == W.BaseLocals{} : W.Locals},ih: Below(sub,rest0,k,child,h,b,c,e,a,xs,m)) ->
  {R.finish(W.limited(B.whole(k,child,h,b,c,e),R.start(PP.params(top,R.owner(a,xs),i,ls),ys),m,1n+S.rows(xs))) ==
   RL.end(Q.run(S.Query{S.Visit{sub,rest0}},K.mode(m),Q.Owner{},xs,ys,D.At{i},0n)) : W.Flow}:
  +n : Nat = 1n+S.rows(xs)
  +f = H.run(top,a,xs,ys,i,ls,m,n)
  +hit = Cache.hit(ys,i)
  +v = H.answer(R.owner(a,xs),i,ls,R.state(ys),TR.outside(i,ys),Nat.is_lt(i,S.rows(ys)),hit,Cache.cached(ys,i))
  +r = answer(ys,i,TR.outside(i,ys),Nat.is_lt(i,S.rows(ys)),hit,Cache.write(i,answered(sub,rest0,m,xs,ys,i)))
  %reply(sub,rest0,m,xs,ys,i) : {R.finish(W.limited(B.whole(k,child,h,b,c,e),R.start(PP.params(top,R.owner(a,xs),i,ls),ys),m,n)) == RL.end(_) : W.Flow}
  framed(top,B.whole(k,child,h,b,c,e),rest(B.parts(k,child,h,b,c,e)),a,xs,ys,i,ls,m,n,r,parts(k,child,h,b,c,e),
    chosen(sub,rest0,k,child,h,b,c,e,a,xs,ys,i,m,F.path(f),TR.outside(i,ys),Nat.is_lt(i,S.rows(ys)),hit,ls,bare,length,ih,
      P.evidence(f,v,H.simulate(top,a,xs,ys,i,ls,m,n,length)),{==},{==}))
