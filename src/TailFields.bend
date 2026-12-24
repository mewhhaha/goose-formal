import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./GuardPublish.bend as Pub
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as M
import ./RegionCache.bend as Y
import ./RegionLoop.bend as RL
import ./RegionRule.bend as RR
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeLive.bend as V
import ./SizeReturn.bend as R
import ./StorageRule.bend as FR
import ./StorageSlot.bend as L
import ./TailCall.bend as K
import ./TailCode.bend as C
import ./TailCount.bend as Q
import ./TailEnds.bend as B
import ./TailFlow.bend as N
import ./TailGrow.bend as H
import ./TailReply.bend as P
import ./TailRule.bend as U
import ./TailSteps.bend as E
import ./TailTests.bend as T
import ./TailWalk.bend as I
import ./Target.bend as G
import ./Wasm.bend as W

# One turn of the walk. The next turn is still open here.
def walking(+q: C.Kit) -> N.Outer:
  N.Inside{W.End{},N.Inside{W.Block{B.closing(q),W.End{}},B.home()}}

def questions(+m: Nat,+xs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool,+zs: U.Rows()) -> X.Reply:
  U.linked(K.mode(m),xs,i,B.tail(K.mode(m),xs,k,rec,zs))

def goal(n: Nat,+m: Nat,+xs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool,+zs: U.Rows(),j: Nat) -> X.Reply:
  U.also(U.scan(n,K.mode(m),i,xs,zs,j),+ws => questions(m,xs,i,k,rec,ws),U.keep(False{}))

# The walk leaves both its labels with the answer in local 8.
def stops(+q: C.Kit,+c: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,zs),
          +kept: H.Kept(a,xs,i,k,ls),+marks: B.Marked(rec,True{},ls)) ->
  N.Meets(walking(q),c,W.Jump{1n,ls,R.state(zs)},m,1n+S.rows(xs),R.owner(a,xs),i,questions(m,xs,i,k,rec,zs)):
  E.up(N.Inside{W.Block{B.closing(q),W.End{}},B.home()},W.End{},c,0n,ls,zs,m,1n+S.rows(xs),R.owner(a,xs),i,questions(m,xs,i,k,rec,zs),
    E.out(B.home(),W.Block{B.closing(q),W.End{}},W.End{},ls,zs,m,1n+S.rows(xs),R.owner(a,xs),i,questions(m,xs,i,k,rec,zs),
      B.questions(q,a,xs,zs,i,k,rec,ls,m,same,length,kept,marks)))

def unfit(e: B.Extra) -> B.Extra:
  match e:
    case B.Extra{a,b,_,d}: B.Extra{a,b,W.Flag{False{}},d}

def remarked(+rec: Bool,+ls: W.Locals,ok: B.Marked(rec,True{},ls)) -> B.Marked(rec,False{},W.SetAt{8n,W.Flag{False{}},ls}):
  %ok : {unfit(B.extra(ls)) == unfit(_) : B.Extra}
  {==}

def fails(+q: C.Kit,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool,+ls: W.Locals,+m: Nat,
          +kept: H.Kept(a,xs,i,k,ls),+marks: B.Marked(rec,False{},ls)) ->
  N.Meets(walking(q),W.End{},W.Jump{1n,ls,R.state(zs)},m,1n+S.rows(xs),R.owner(a,xs),i,X.Flagged{False{},zs}):
  E.up(N.Inside{W.Block{B.closing(q),W.End{}},B.home()},W.End{},W.End{},0n,ls,zs,m,1n+S.rows(xs),R.owner(a,xs),i,X.Flagged{False{},zs},
    E.out(B.home(),W.Block{B.closing(q),W.End{}},W.End{},ls,zs,m,1n+S.rows(xs),R.owner(a,xs),i,X.Flagged{False{},zs},
      B.failed(a,xs,zs,i,k,rec,q,ls,m,1n+S.rows(xs),kept,marks)))

# Outside the test of one field the turn goes on with its next link.
def beside(+q: C.Kit,+rest: W.Code) -> N.Outer:
  N.Inside{rest,walking(q)}

def within(+q: C.Kit,+rest: W.Code) -> N.Outer:
  N.Inside{W.End{},beside(q,rest)}

def asks(+q: C.Kit) -> W.Code:
  A.block(0n,A.block(15n,A.block(51n,C.body(q))))

def refused(+q: C.Kit,+rest: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool,+ls: W.Locals,+m: Nat,
            +kept: H.Kept(a,xs,i,k,ls),+marks: B.Marked(rec,True{},ls)) ->
  N.Meets(within(q,rest),I.clear(),T.start(ls,zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,X.Flagged{False{},zs}):
  +ws : W.Locals = W.SetAt{8n,W.Flag{False{}},ls}
  +n : Nat = 1n+S.rows(xs)
  +p = R.owner(a,xs)
  +r : X.Reply = X.Flagged{False{},zs}
  N.then(within(q,rest),J.prefix(I.clear()),W.End{},T.start(ls,zs,W.EmptyStack{}),W.Jump{3n,ws,R.state(zs)},m,n,p,i,r,
    I.cleared(zs,ls,m,n,B.is_saved(rec,True{},ls,marks)),
    E.up(beside(q,rest),W.End{},W.End{},2n,ws,zs,m,n,p,i,r,
      E.up(walking(q),rest,W.End{},1n,ws,zs,m,n,p,i,r,
        N.jumped(walking(q),rest,1n,ws,R.state(zs),m,n,p,i,r,fails(q,a,xs,zs,i,k,rec,ws,m,kept,remarked(rec,ls,marks))))))

# A field that owns no region fits, and the test ends one label early.
def owned(+b: Bool,+q: C.Kit,+rest: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool,+ls: W.Locals,+m: Nat,
          -out: @+zs: U.Rows() -> X.Reply,+length: K.Count(a,zs),+kept: H.Kept(a,xs,i,k,ls),+marks: B.Marked(rec,True{},ls),
          next: @+zs: U.Rows() -> @+length: K.Count(a,zs) -> N.Meets(walking(q),rest,T.start(ls,zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,out(zs))) ->
  N.Meets(N.Inside{I.clear(),within(q,rest)},W.End{},I.quit(b,ls,zs),m,1n+S.rows(xs),R.owner(a,xs),i,U.also(X.Flagged{b,zs},out,U.keep(False{}))):
  match b:
    case True{}:
      E.up(within(q,rest),I.clear(),W.End{},0n,ls,zs,m,1n+S.rows(xs),R.owner(a,xs),i,out(zs),
        E.out(beside(q,rest),W.End{},I.clear(),ls,zs,m,1n+S.rows(xs),R.owner(a,xs),i,out(zs),next(zs,length)))
    case False{}: refused(q,rest,a,xs,zs,i,k,rec,ls,m,kept,marks)

def emptied(+w: Y.Reply,+q: C.Kit,+rest: W.Code,+a: R.ABI,+xs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool,+ls: W.Locals,+m: Nat,
            -out: @+zs: U.Rows() -> X.Reply,count: Q.Count(S.rows(R.initial(a)),U.zero(w)),+kept: H.Kept(a,xs,i,k,ls),+marks: B.Marked(rec,True{},ls),
            next: @+zs: U.Rows() -> @+length: K.Count(a,zs) -> N.Meets(walking(q),rest,T.start(ls,zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,out(zs))) ->
  N.Meets(N.Inside{I.clear(),within(q,rest)},I.zero(),R.bind(RL.end(w),ls),m,1n+S.rows(xs),R.owner(a,xs),i,U.also(U.zero(w),out,U.keep(False{}))):
  match w:
    case Y.Failed{}: N.trapped(N.Inside{I.clear(),within(q,rest)},I.zero(),m,1n+S.rows(xs),R.owner(a,xs),i)
    case Y.Width{+w,+zs}:
      N.then(N.Inside{I.clear(),within(q,rest)},J.prefix(I.zero()),W.End{},T.start(ls,zs,W.Push{W.Long{w},W.EmptyStack{}}),I.quit(Nat.is_eq(w,0n),ls,zs),m,1n+S.rows(xs),R.owner(a,xs),i,
        U.also(X.Flagged{Nat.is_eq(w,0n),zs},out,U.keep(False{})),I.empty(w,zs,ls,m,1n+S.rows(xs)),
        owned(Nat.is_eq(w,0n),q,rest,a,xs,zs,i,k,rec,ls,m,out,count,kept,marks,next))

def width(+m: Nat,+xs: U.Rows(),+zs: U.Rows(),+t: Nat) -> Y.Reply:
  RR.run(FR.plan(xs,zs),S.Modulo{m},1n,xs,zs,D.At{t},0n)

def owns(+q: C.Kit,+t: W.Code) -> W.Code:
  W.Call{G.cc_region_width_index(),2n,C.region(q),t}

def measured(+q: C.Kit,+rest: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+j: Nat,+rec: Bool,+ls: W.Locals,+m: Nat,
             -out: @+zs: U.Rows() -> X.Reply,+same: K.Linked(a,xs,q),+length: K.Count(a,zs),+kept: H.Kept(a,xs,i,k,ls),+marks: B.Marked(rec,True{},ls),
             next: @+zs: U.Rows() -> @+length: K.Count(a,zs) -> N.Meets(walking(q),rest,T.start(I.ready(R.owner(a,xs),j,ls),zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,out(zs))) ->
  N.Meets(N.Inside{I.clear(),within(q,rest)},A.after(15n,asks(q)),T.start(I.ready(R.owner(a,xs),j,ls),zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    U.also(U.width(K.mode(m),xs,zs,T.stored(xs,j)),out,U.keep(False{}))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +ws = I.ready(p,j,ls)
  +t = T.stored(xs,j)
  +w = width(m,xs,zs,t)
  +o : N.Outer = N.Inside{I.clear(),within(q,rest)}
  +f = T.start(ws,zs,T.ask(t,p))
  N.then(o,J.prefix(A.take(12n,A.after(15n,I.both()),W.End{})),owns(q,I.zero()),T.start(ws,zs,W.EmptyStack{}),f,m,n,p,i,U.also(U.zero(w),out,U.keep(False{})),
    I.region(a,xs,zs,j,ls,m,n,H.is_own(a,xs,i,k,ls,kept)),
    N.then(o,J.prefix(owns(q,W.End{})),I.zero(),f,R.bind(RL.end(w),ws),m,n,p,i,U.also(U.zero(w),out,U.keep(False{})),
      E.call(a,xs,G.cc_region_width_index(),C.region(q),zs,t,ws,m,n,RL.end(w),P.region(a,xs,q,same,zs,t,m,W.shared(ws),length)),
      emptied(w,q,rest,a,xs,i,k,rec,ws,m,out,Q.width(S.rows(R.initial(a)),K.mode(m),xs,t)(zs,length),kept,marks,next)))

def fixes(+q: C.Kit,+t: W.Code) -> W.Code:
  W.Call{G.cc_fixed_storage_index(),2n,C.storage(q),t}

def fitted(+q: C.Kit,+rest: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+j: Nat,+rec: Bool,+ls: W.Locals,+m: Nat,
           -out: @+zs: U.Rows() -> X.Reply,+same: K.Linked(a,xs,q),+length: K.Count(a,zs),+kept: H.Kept(a,xs,i,k,ls),+marks: B.Marked(rec,True{},ls),
           next: @+zs: U.Rows() -> @+length: K.Count(a,zs) -> N.Meets(walking(q),rest,T.start(I.ready(R.owner(a,xs),j,ls),zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,out(zs))) ->
  N.Meets(N.Inside{I.clear(),within(q,rest)},asks(q),T.start(I.ready(R.owner(a,xs),j,ls),zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    U.also(U.fixed(K.mode(m),xs,zs,T.stored(xs,j)),+ts => U.also(U.width(K.mode(m),xs,ts,T.stored(xs,j)),out,U.keep(False{})),U.keep(False{}))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +ws = I.ready(p,j,ls)
  +t = T.stored(xs,j)
  +r = U.fixed(K.mode(m),xs,zs,t)
  +o : N.Outer = N.Inside{I.clear(),within(q,rest)}
  +f = T.start(ws,zs,T.ask(t,p))
  +c = A.after(13n,asks(q))
  N.then(o,J.prefix(A.take(12n,I.both(),W.End{})),fixes(q,c),T.start(ws,zs,W.EmptyStack{}),f,m,n,p,i,
    U.also(r,+ts => U.also(U.width(K.mode(m),xs,ts,t),out,U.keep(False{})),U.keep(False{})),
    I.storage(a,xs,zs,j,ls,m,n,H.is_own(a,xs,i,k,ls,kept)),
    N.then(o,J.prefix(fixes(q,W.End{})),c,f,R.bind(Pub.end(r),ws),m,n,p,i,U.also(r,+ts => U.also(U.width(K.mode(m),xs,ts,t),out,U.keep(False{})),U.keep(False{})),
      E.call(a,xs,G.cc_fixed_storage_index(),C.storage(q),zs,t,ws,m,n,Pub.end(r),P.storage(a,xs,q,same,zs,t,m,W.shared(ws),length)),
      E.split(a,o,c,ws,r,+ts => U.also(U.width(K.mode(m),xs,ts,t),out,U.keep(False{})),U.keep(False{}),m,n,p,i,
        Q.fixed(S.rows(R.initial(a)),K.mode(m),xs,t)(zs,length),
        +ts => +length => N.then(o,J.prefix(I.denied()),A.after(15n,asks(q)),T.start(ws,ts,E.flag(True{})),T.start(ws,ts,W.EmptyStack{}),m,n,p,i,
          U.also(U.width(K.mode(m),xs,ts,t),out,U.keep(False{})),I.deny(True{},ts,ws,m,n),
          measured(q,rest,a,xs,ts,i,k,j,rec,ls,m,out,same,length,kept,marks,next)),
        +ts => +length => N.then(o,J.prefix(I.denied()),A.after(15n,asks(q)),T.start(ws,ts,E.flag(False{})),W.Jump{0n,ws,R.state(ts)},m,n,p,i,
          X.Flagged{False{},ts},I.deny(False{},ts,ws,m,n),
          E.out(within(q,rest),I.clear(),A.after(15n,asks(q)),ws,ts,m,n,p,i,X.Flagged{False{},ts},
            refused(q,rest,a,xs,ts,i,k,rec,ws,m,kept,marks))))))

def tests(+q: C.Kit) -> W.Code:
  A.block(51n,C.body(q))

def used(+b: Bool,+q: C.Kit,+rest: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+j: Nat,+rec: Bool,+ls: W.Locals,+m: Nat,
         -out: @+zs: U.Rows() -> X.Reply,+same: K.Linked(a,xs,q),+length: K.Count(a,zs),+kept: H.Kept(a,xs,i,k,ls),+marks: B.Marked(rec,True{},ls),
         next: @+zs: U.Rows() -> @+length: K.Count(a,zs) -> N.Meets(walking(q),rest,T.start(I.ready(R.owner(a,xs),j,ls),zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,out(zs))) ->
  N.Meets(beside(q,rest),A.after(15n,tests(q)),T.leave(Bool.not(b),I.ready(R.owner(a,xs),j,ls),zs),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(X.Reply,b,U.also(U.fixed(K.mode(m),xs,zs,T.stored(xs,j)),+ts => U.also(U.width(K.mode(m),xs,ts,T.stored(xs,j)),out,U.keep(False{})),U.keep(False{})),out(zs))):
  match b:
    case True{}: fitted(q,rest,a,xs,zs,i,k,j,rec,ls,m,out,same,length,kept,marks,next)
    case False{}: E.out(walking(q),rest,A.after(15n,tests(q)),I.ready(R.owner(a,xs),j,ls),zs,m,1n+S.rows(xs),R.owner(a,xs),i,out(zs),next(zs,length))

# The rule of one field, seen from the end of the walk.
def nested(+r: X.Reply,-f: @+zs: U.Rows() -> X.Reply,-yes: @+zs: U.Rows() -> X.Reply) ->
  {U.also(U.also(r,f,U.keep(False{})),yes,U.keep(False{})) == U.also(r,+zs => U.also(f(zs),yes,U.keep(False{})),U.keep(False{})) : X.Reply}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},zs}: {==}
    case X.Flagged{False{},zs}: {==}

def unrolled(+b: Bool,+r: X.Reply,w: @+zs: U.Rows() -> X.Reply,+ys: U.Rows(),-f: @+zs: U.Rows() -> X.Reply,-yes: @+zs: U.Rows() -> X.Reply) ->
  {U.also(U.also(Bool.pick(X.Reply,b,U.also(r,w,U.keep(False{})),X.Flagged{True{},ys}),f,U.keep(False{})),yes,U.keep(False{})) ==
   Bool.pick(X.Reply,b,U.also(r,+ts => U.also(w(ts),+zs => U.also(f(zs),yes,U.keep(False{})),U.keep(False{})),U.keep(False{})),U.also(f(ys),yes,U.keep(False{}))) : X.Reply}:
  match b r:
    case False{} _: {==}
    case True{} X.Failed{}: {==}
    case True{} X.Flagged{False{},zs}: {==}
    case True{} X.Flagged{True{},+zs}: nested(w(zs),f,yes)

def advance(+q: C.Kit,+next: W.Code) -> W.Code:
  A.after(52n,C.step(q,next))

def rested(+n: Nat,+m: Nat,+xs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool,+ys: U.Rows(),+j: Nat) -> X.Reply:
  U.also(Bool.pick(X.Reply,D.active(S.row_at(xs,j)),U.item(K.mode(m),xs,ys,T.stored(xs,j)),X.Flagged{True{},ys}),
    +zs => U.scan(n,K.mode(m),i,xs,zs,D.wide(S.row_at(xs,j),6n)),U.keep(False{}))

def fielded(+n: Nat,+q: C.Kit,+next: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+j: Nat,+rec: Bool,+ls: W.Locals,+m: Nat,
            +same: K.Linked(a,xs,q),+length: K.Count(a,ys),+kept: H.Kept(a,xs,i,k,ls),+marks: B.Marked(rec,True{},ls),
            go: @+zs: U.Rows() -> @+length: K.Count(a,zs) -> N.Meets(walking(q),advance(q,next),T.start(I.ready(R.owner(a,xs),j,ls),zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
              goal(n,m,xs,i,k,rec,zs,D.wide(S.row_at(xs,j),6n)))) ->
  N.Meets(walking(q),A.after(51n,C.step(q,next)),T.start(I.ready(R.owner(a,xs),j,ls),ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    U.also(rested(n,m,xs,i,k,rec,ys,j),+ws => questions(m,xs,i,k,rec,ws),U.keep(False{}))):
  +p = R.owner(a,xs)
  +b = D.active(S.row_at(xs,j))
  +t = T.stored(xs,j)
  +c = K.mode(m)
  +ws = I.ready(p,j,ls)
  +r = Bool.pick(X.Reply,b,U.also(U.fixed(c,xs,ys,t),+ts => U.also(U.width(c,xs,ts,t),+zs => goal(n,m,xs,i,k,rec,zs,D.wide(S.row_at(xs,j),6n)),U.keep(False{})),U.keep(False{})),goal(n,m,xs,i,k,rec,ys,D.wide(S.row_at(xs,j),6n)))
  %Equal.sym(X.Reply,U.also(rested(n,m,xs,i,k,rec,ys,j),+ws => questions(m,xs,i,k,rec,ws),U.keep(False{})),r,
    unrolled(b,U.fixed(c,xs,ys,t),+zs => U.width(c,xs,zs,t),ys,+zs => U.scan(n,c,i,xs,zs,D.wide(S.row_at(xs,j),6n)),+ws => questions(m,xs,i,k,rec,ws))) :
    N.Meets(walking(q),A.after(51n,C.step(q,next)),T.start(ws,ys,W.EmptyStack{}),m,1n+S.rows(xs),p,i,_)
  E.enter(walking(q),tests(q),advance(q,next),ws,ys,m,1n+S.rows(xs),p,i,r,
    N.then(beside(q,advance(q,next)),J.prefix(A.take(15n,I.field(),W.End{})),A.after(15n,tests(q)),T.start(ws,ys,W.EmptyStack{}),T.leave(Bool.not(b),ws,ys),m,1n+S.rows(xs),p,i,r,
      I.unused(a,xs,ys,j,ls,m,1n+S.rows(xs)),
      used(b,q,advance(q,next),a,xs,ys,i,k,j,rec,ls,m,+zs => goal(n,m,xs,i,k,rec,zs,D.wide(S.row_at(xs,j),6n)),same,length,kept,marks,go)))

def ordered(+s: Cmp,+c: Cmp,+b: Bool,+r: X.Reply,+ys: U.Rows(),-yes: @+zs: U.Rows() -> X.Reply) ->
  {U.also(Bool.pick(X.Reply,Cmp.is_ge(s),Bool.pick(X.Reply,Bool.not(Cmp.is_eq(c)),Bool.pick(X.Reply,b,r,X.Failed{}),X.Flagged{True{},ys}),X.Flagged{True{},ys}),yes,U.keep(False{})) ==
   Bool.pick(X.Reply,Cmp.is_lt(s),yes(ys),Bool.pick(X.Reply,Cmp.is_eq(c),yes(ys),Bool.pick(X.Reply,b,U.also(r,yes,U.keep(False{})),X.Failed{}))) : X.Reply}:
  match s c b:
    case LT{} _ _: {==}
    case EQ{} EQ{} _: {==}
    case GT{} EQ{} _: {==}
    case EQ{} LT{} True{}: {==}
    case EQ{} LT{} False{}: {==}
    case EQ{} GT{} True{}: {==}
    case EQ{} GT{} False{}: {==}
    case GT{} LT{} True{}: {==}
    case GT{} LT{} False{}: {==}
    case GT{} GT{} True{}: {==}
    case GT{} GT{} False{}: {==}

# The machine tests the sign, then the tail, then the bound. A record
# that is still in the table has a tail to compare with.
def order(+s: Cmp,+here: Bool,+c: Cmp,+b: Bool,+r: X.Reply,+ys: U.Rows(),-yes: @+zs: U.Rows() -> X.Reply,ok: {here == True{} : Bool}) ->
  {U.also(Bool.pick(X.Reply,Cmp.is_ge(s),Bool.pick(X.Reply,here,Bool.pick(X.Reply,Bool.not(Cmp.is_eq(c)),Bool.pick(X.Reply,b,r,X.Failed{}),X.Flagged{True{},ys}),X.Failed{}),X.Flagged{True{},ys}),yes,U.keep(False{})) ==
   Bool.pick(X.Reply,Cmp.is_lt(s),yes(ys),Bool.pick(X.Reply,Cmp.is_eq(c),yes(ys),Bool.pick(X.Reply,b,U.also(r,yes,U.keep(False{})),X.Failed{}))) : X.Reply}:
  %Equal.sym(Bool,here,True{},ok) :
    {U.also(Bool.pick(X.Reply,Cmp.is_ge(s),Bool.pick(X.Reply,_,Bool.pick(X.Reply,Bool.not(Cmp.is_eq(c)),Bool.pick(X.Reply,b,r,X.Failed{}),X.Flagged{True{},ys}),X.Failed{}),X.Flagged{True{},ys}),yes,U.keep(False{})) ==
     Bool.pick(X.Reply,Cmp.is_lt(s),yes(ys),Bool.pick(X.Reply,Cmp.is_eq(c),yes(ys),Bool.pick(X.Reply,b,U.also(r,yes,U.keep(False{})),X.Failed{}))) : X.Reply}
  ordered(s,c,b,r,ys,yes)

def Walk(+n: Nat,+q: C.Kit,+a: R.ABI,+xs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool,+m: Nat) -> Type:
  @+x: Nat -> @+ys: U.Rows() -> @+ls: W.Locals -> @+length: K.Count(a,ys) -> @+kept: H.Kept(a,xs,i,k,ls) -> @+marks: B.Marked(rec,True{},ls) ->
    @+cur: {W.get(ls,9n) == W.Full32{x} : W.Slot} ->
      N.Meets(walking(q),W.unroll(n,C.body(q)),T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,goal(n,m,xs,i,k,rec,ys,I.wide(x)))

def bounded(+n: Nat,+q: C.Kit,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+x: Nat,+rec: Bool,+ls: W.Locals,+m: Nat,
            +same: K.Linked(a,xs,q),+length: K.Count(a,ys),+kept: H.Kept(a,xs,i,k,ls),+marks: B.Marked(rec,True{},ls),+cur: {W.get(ls,9n) == W.Full32{x} : W.Slot},
            go: Walk(n,q,a,xs,i,k,rec,m)) ->
  N.Meets(walking(q),A.after(18n,C.step(q,W.unroll(n,C.body(q)))),T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(X.Reply,Nat.is_lt(I.wide(x),S.rows(xs)),U.also(rested(n,m,xs,i,k,rec,ys,I.wide(x)),+ws => questions(m,xs,i,k,rec,ws),U.keep(False{})),X.Failed{})):
  +p = R.owner(a,xs)
  +j = I.wide(x)
  +next = W.unroll(n,C.body(q))
  +g = T.start(I.ready(p,j,ls),ys,W.EmptyStack{})
  +r = U.also(rested(n,m,xs,i,k,rec,ys,j),+ws => questions(m,xs,i,k,rec,ws),U.keep(False{}))
  +out = Bool.pick(X.Reply,Nat.is_lt(j,S.rows(xs)),r,X.Failed{})
  N.then(walking(q),J.prefix(I.turn(18n,17n)),A.after(35n,C.step(q,next)),T.start(ls,ys,W.EmptyStack{}),T.start(I.node_locals(p,ls),ys,W.EmptyStack{}),m,1n+S.rows(xs),p,i,out,
    I.nodes(a,xs,ys,ls,m,1n+S.rows(xs),H.is_own(a,xs,i,k,ls,kept)),
    N.then(walking(q),J.prefix(I.turn(35n,16n)),A.after(51n,C.step(q,next)),T.start(I.node_locals(p,ls),ys,W.EmptyStack{}),L.bounded(Nat.cmp(j,S.rows(xs)),g),m,1n+S.rows(xs),p,i,out,
      I.addressed(a,xs,ys,x,ls,m,1n+S.rows(xs),cur),
      N.bounded(walking(q),A.after(51n,C.step(q,next)),Nat.cmp(j,S.rows(xs)),g,m,1n+S.rows(xs),p,i,r,
        fielded(n,q,next,a,xs,ys,i,k,j,rec,ls,m,same,length,kept,marks,
          +zs => +length => N.then(walking(q),J.prefix(I.turn(52n,11n)),W.Loop{W.End{},next},T.start(I.ready(p,j,ls),zs,W.EmptyStack{}),
            T.start(W.SetAt{9n,I.link(xs,j,6n),I.ready(p,j,ls)},zs,W.EmptyStack{}),m,1n+S.rows(xs),p,i,goal(n,m,xs,i,k,rec,zs,D.wide(S.row_at(xs,j),6n)),
            I.onward(a,xs,zs,j,ls,m,1n+S.rows(xs)),
            go(S.cell(S.row_at(xs,j),6n),zs,W.SetAt{9n,I.link(xs,j,6n),I.ready(p,j,ls)},length,kept,marks,{==}))))))

def visit(+n: Nat,+q: C.Kit,+a: R.ABI,+xs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool,+m: Nat,+same: K.Linked(a,xs,q),+here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
          go: Walk(n,q,a,xs,i,k,rec,m)) -> Walk(1n+n,q,a,xs,i,k,rec,m):
  +x => +ys => +ls => +length => +kept => +marks => +cur =>
    +p = R.owner(a,xs)
    +limit : Nat = 1n+S.rows(xs)
    +j = I.wide(x)
    +stop = S.cell(S.row_at(ys,i),16n)
    +code = C.step(q,W.unroll(n,C.body(q)))
    +sign = Z.compare(j,0n)
    +eq = Nat.cmp(j,stop)
    +b = Nat.is_lt(j,S.rows(xs))
    +end = questions(m,xs,i,k,rec,ys)
    +r = rested(n,m,xs,i,k,rec,ys,j)
    +mid = Bool.pick(X.Reply,b,U.also(r,+ws => questions(m,xs,i,k,rec,ws),U.keep(False{})),X.Failed{})
    +late = Bool.pick(X.Reply,Cmp.is_eq(eq),end,mid)
    +f = T.start(ls,ys,W.EmptyStack{})
    %Equal.sym(X.Reply,goal(1n+n,m,xs,i,k,rec,ys,j),Bool.pick(X.Reply,Cmp.is_lt(sign),end,late),
      order(sign,Nat.is_lt(i,S.rows(ys)),eq,b,r,ys,+ws => questions(m,xs,i,k,rec,ws),H.smaller(a,ys,i,length,here))) :
      N.Meets(walking(q),code,f,m,limit,p,i,_)
    N.then(walking(q),J.prefix(I.turn(0n,4n)),A.after(4n,code),f,I.quit(Cmp.is_lt(sign),ls,ys),m,limit,p,i,Bool.pick(X.Reply,Cmp.is_lt(sign),end,late),
      I.ended(x,ys,ls,m,limit,cur),
      N.pick(walking(q),A.after(4n,code),Cmp.is_lt(sign),W.Jump{1n,ls,R.state(ys)},f,m,limit,p,i,end,late,
        stops(q,A.after(4n,code),a,xs,ys,i,k,rec,ls,m,same,length,kept,marks),
        N.then(walking(q),J.prefix(I.turn(4n,2n)),A.after(6n,code),f,I.kept(x,ls,ys),m,limit,p,i,late,I.fresh(x,ys,ls,m,limit,cur),
          N.then(walking(q),J.prefix(I.turn(6n,12n)),A.after(18n,code),I.kept(x,ls,ys),I.quit(Cmp.is_eq(eq),ls,ys),m,limit,p,i,late,
            I.tailed(a,xs,ys,i,x,ls,m,limit,H.is_at(a,xs,i,k,ls,kept)),
            N.pick(walking(q),A.after(18n,code),Cmp.is_eq(eq),W.Jump{1n,ls,R.state(ys)},f,m,limit,p,i,end,mid,
              stops(q,A.after(18n,code),a,xs,ys,i,k,rec,ls,m,same,length,kept,marks),
              bounded(n,q,a,xs,ys,i,k,x,rec,ls,m,same,length,kept,marks,cur,go))))))

def walk(+n: Nat,+q: C.Kit,+a: R.ABI,+xs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool,+m: Nat,+same: K.Linked(a,xs,q),+here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  Walk(n,q,a,xs,i,k,rec,m):
  match n:
    case 0n: +x => +ys => +ls => +length => +kept => +marks => +cur => N.stuck(walking(q),ls,ys,m,1n+S.rows(xs),R.owner(a,xs),i)
    case 1n+n: visit(n,q,a,xs,i,k,rec,m,same,here,walk(n,q,a,xs,i,k,rec,m,same,here))
