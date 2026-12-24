import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./GuardPublish.bend as Pub
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as M
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeLive.bend as V
import ./SizeReturn.bend as R
import ./StorageSlot.bend as L
import ./TailCall.bend as K
import ./TailCode.bend as C
import ./TailCount.bend as Q
import ./TailFlow.bend as N
import ./TailGrow.bend as H
import ./TailReply.bend as P
import ./TailRule.bend as U
import ./TailSteps.bend as E
import ./TailTests.bend as T
import ./Target.bend as G
import ./Wasm.bend as W

# The two questions after the fields. The type of the tail is either a
# growing array, whose elements are asked, or a record that already
# answered for its own tail.
type Extra is Data:
  Extra{grows: W.Slot,rests: W.Slot,held: W.Slot,saved: W.Slot}

def extra(+ls: W.Locals) -> Extra:
  Extra{W.get(ls,6n),W.get(ls,7n),W.get(ls,8n),W.get(ls,10n)}

def Marked(+rec: Bool,+b: Bool,+ls: W.Locals) -> Data:
  {extra(ls) == Extra{W.Flag{Bool.not(rec)},W.Flag{rec},W.Flag{b},W.Flag{False{}}} : Extra}

def grows(e: Extra) -> W.Slot:
  match e:
    case Extra{x,_,_,_}: x

def rests(e: Extra) -> W.Slot:
  match e:
    case Extra{_,x,_,_}: x

def held(e: Extra) -> W.Slot:
  match e:
    case Extra{_,_,x,_}: x

def saved(e: Extra) -> W.Slot:
  match e:
    case Extra{_,_,_,x}: x

def is_grows(+rec: Bool,+b: Bool,+ls: W.Locals,ok: Marked(rec,b,ls)) -> {W.get(ls,6n) == W.Flag{Bool.not(rec)} : W.Slot}:
  %ok : {W.get(ls,6n) == grows(_) : W.Slot}
  {==}

def is_rests(+rec: Bool,+b: Bool,+ls: W.Locals,ok: Marked(rec,b,ls)) -> {W.get(ls,7n) == W.Flag{rec} : W.Slot}:
  %ok : {W.get(ls,7n) == rests(_) : W.Slot}
  {==}

def is_held(+rec: Bool,+b: Bool,+ls: W.Locals,ok: Marked(rec,b,ls)) -> {W.get(ls,8n) == W.Flag{b} : W.Slot}:
  %ok : {W.get(ls,8n) == held(_) : W.Slot}
  {==}

def is_saved(+rec: Bool,+b: Bool,+ls: W.Locals,ok: Marked(rec,b,ls)) -> {W.get(ls,10n) == W.Flag{False{}} : W.Slot}:
  %ok : {W.get(ls,10n) == saved(_) : W.Slot}
  {==}

def home() -> N.Outer:
  N.Inside{W.End{},N.Inside{W.End{},N.Top{}}}

def closing(+k: C.Kit) -> W.Code:
  A.block(58n,C.fill(C.fields(),k,W.End{}))

def inside() -> N.Outer:
  N.Inside{W.End{},home()}

# The last flag becomes the answer in local 3.
def last() -> W.Code:
  A.after(13n,A.block(58n,C.fields()))

def answered(+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+b: Bool,+ls: W.Locals,+m: Nat,+n: Nat,
             rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  N.Meets(inside(),last(),T.start(ls,zs,E.flag(b)),m,n,R.owner(a,xs),i,X.Flagged{b,zs}):
  N.live(W.SetAt{3n,W.Flag{b},ls},R.owner(a,xs),i,zs,b,rec,key,{==})

def refused(+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+kept: H.Kept(a,xs,i,k,ls)) ->
  {N.finish(home(),T.start(ls,zs,W.EmptyStack{}),m,n) == M.goal(R.owner(a,xs),i,X.Flagged{False{},zs}) : V.View}:
  N.live(ls,R.owner(a,xs),i,zs,False{},H.is_own(a,xs,i,k,ls,kept),H.is_key(a,xs,i,k,ls,kept),H.is_flag(a,xs,i,k,ls,kept))

def front() -> W.Code:
  A.take(3n,A.block(58n,C.fields()),W.End{})

def tested(+b: Bool,+zs: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat,flag: {W.get(ls,8n) == W.Flag{b} : W.Slot}) ->
  {F.path(W.limited(front(),T.start(ls,zs,W.EmptyStack{}),m,n)) == T.leave(Bool.not(b),ls,zs) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,8n),W.Flag{b},flag) : {F.path(T.read(front(),ls,zs,_,m,n)) == T.leave(Bool.not(b),ls,zs) : W.Flow}
  {==}

# A field that does not fit skips both questions.
def failed(+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool,+q: C.Kit,+ls: W.Locals,+m: Nat,+n: Nat,
           +kept: H.Kept(a,xs,i,k,ls),+marks: Marked(rec,False{},ls)) ->
  N.Meets(home(),W.Block{closing(q),W.End{}},T.start(ls,zs,W.EmptyStack{}),m,n,R.owner(a,xs),i,X.Flagged{False{},zs}):
  E.enter(home(),closing(q),W.End{},ls,zs,m,n,R.owner(a,xs),i,X.Flagged{False{},zs},
    N.then(inside(),J.prefix(front()),A.after(3n,closing(q)),T.start(ls,zs,W.EmptyStack{}),W.Jump{0n,ls,R.state(zs)},m,n,R.owner(a,xs),i,X.Flagged{False{},zs},
      tested(False{},zs,ls,m,n,is_held(rec,False{},ls,marks)),
      E.out(home(),W.End{},A.after(3n,closing(q)),ls,zs,m,n,R.owner(a,xs),i,X.Flagged{False{},zs},
        refused(a,xs,zs,i,k,ls,m,n,kept))))

# The element of the growing array, read below the receiver of its call.
def grown() -> W.Code:
  T.arm(A.after(1n,T.otherwise(A.after(4n,A.block(58n,C.fields())))))

def below(+p: W.Slot) -> W.Stack:
  W.Push{p,W.EmptyStack{}}

def table_locals(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = L.types(p)
  W.SetAt{13n,L.table(h),W.SetAt{5n,h,ls}}

def early(+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat,+rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.limited(A.take(18n,grown(),W.End{}),T.start(ls,zs,W.EmptyStack{}),m,n)) == T.start(table_locals(R.owner(a,xs),ls),zs,below(R.owner(a,xs))) : W.Flow}:
  +p = R.owner(a,xs)
  +want = T.start(table_locals(p,ls),zs,below(p))
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) : {F.path(T.read(A.take(18n,grown(),W.End{}),ls,zs,_,m,n)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) : {F.path(W.limited(A.take(16n,A.after(2n,grown()),W.End{}),W.push(_,ls,below(p),R.state(zs)),m,n)) == want : W.Flow}
  {==}

def row_base(+p: W.Slot) -> W.Stack:
  W.append(L.base(L.table(L.types(p))),below(p))

def middle() -> W.Code:
  A.take(8n,A.after(18n,grown()),W.End{})

def bound(+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+ls: W.Locals,+m: Nat,+n: Nat,at: {W.get(ls,12n) == W.Long{k} : W.Slot}) ->
  {F.path(W.limited(middle(),T.start(table_locals(R.owner(a,xs),ls),zs,below(R.owner(a,xs))),m,n)) ==
   Bool.pick(W.Flow,Cmp.is_ge(Nat.cmp(k,S.rows(R.initial(a)))),W.Trap{},T.start(table_locals(R.owner(a,xs),ls),zs,row_base(R.owner(a,xs)))) : W.Flow}:
  +p = R.owner(a,xs)
  +ws = table_locals(p,ls)
  %Equal.sym(W.Slot,W.get(ls,12n),W.Long{k},at) :
    {F.path(W.limited(A.after(1n,middle()),W.push(_,ws,below(p),R.state(zs)),m,n)) ==
     Bool.pick(W.Flow,Cmp.is_ge(Nat.cmp(k,S.rows(R.initial(a)))),W.Trap{},T.start(ws,zs,row_base(p))) : W.Flow}
  {==}

def top(j: Nat,p: W.Slot) -> W.Stack:
  W.Push{W.Flag{True{}},T.ask(j,p)}

def late() -> W.Code:
  A.take(15n,A.after(26n,grown()),W.End{})

def element(+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+ls: W.Locals,+m: Nat,+n: Nat,at: {W.get(ls,12n) == W.Long{k} : W.Slot}) ->
  {F.path(W.limited(late(),T.start(ls,zs,row_base(R.owner(a,xs))),m,n)) ==
   Bool.pick(W.Flow,Cmp.is_lt(Nat.cmp(k,S.rows(R.initial(a)))),T.start(ls,zs,top(S.cell(S.row_at(zs,k),1n),R.owner(a,xs))),W.Trap{}) : W.Flow}:
  +p = R.owner(a,xs)
  %Equal.sym(W.Slot,W.get(ls,12n),W.Long{k},at) :
    {F.path(W.limited(A.after(1n,late()),W.push(_,ls,row_base(p),R.state(zs)),m,n)) ==
     Bool.pick(W.Flow,Cmp.is_lt(Nat.cmp(k,S.rows(R.initial(a)))),T.start(ls,zs,top(S.cell(S.row_at(zs,k),1n),p)),W.Trap{}) : W.Flow}
  {==}

def grown_with(+k: C.Kit) -> W.Code:
  A.take(41n,grown(),W.Call{G.cc_relative_fields_index(),3n,C.relative(k),W.End{}})

# A relative question ends with the flag of its reply.
def replied(+a: R.ABI,+o: N.Outer,+t: W.Code,+ls: W.Locals,+r: X.Reply,-yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply,
            +c: W.Code,+f: W.Flow,+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,count: Q.Count(S.rows(R.initial(a)),r),
            ran: {F.path(W.limited(W.Call{G.cc_relative_fields_index(),3n,c,W.End{}},f,m,n)) == R.bind(Pub.end(r),ls) : W.Flow},
            one: @+zs: U.Rows() -> @+length: K.Count(a,zs) -> N.Meets(o,t,T.start(ls,zs,E.flag(True{})),m,n,p,i,yes(zs)),
            two: @+zs: U.Rows() -> @+length: K.Count(a,zs) -> N.Meets(o,t,T.start(ls,zs,E.flag(False{})),m,n,p,i,no(zs))) ->
  N.Meets(o,W.Call{G.cc_relative_fields_index(),3n,c,t},f,m,n,p,i,U.also(r,yes,no)):
  N.then(o,J.prefix(W.Call{G.cc_relative_fields_index(),3n,c,W.End{}}),t,f,R.bind(Pub.end(r),ls),m,n,p,i,U.also(r,yes,no),ran,
    E.split(a,o,t,ls,r,yes,no,m,n,p,i,count,one,two))

def asks(+a: R.ABI,+xs: U.Rows(),+q: C.Kit,+same: K.Linked(a,xs,q),+zs: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,+length: K.Count(a,zs)) ->
  {F.path(W.limited(W.Call{G.cc_relative_fields_index(),3n,C.relative(q),W.End{}},T.start(ls,zs,top(j,R.owner(a,xs))),m,1n+S.rows(xs))) ==
   R.bind(Pub.end(U.relative(K.mode(m),xs,zs,j)),ls) : W.Flow}:
  E.call_top(a,xs,G.cc_relative_fields_index(),C.relative(q),zs,j,ls,m,1n+S.rows(xs),Pub.end(U.relative(K.mode(m),xs,zs,j)),
    P.relative(a,xs,q,same,zs,j,m,W.shared(ls),length))

def picked(+b: Bool,+r: X.Reply,-yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply) ->
  {U.also(Bool.pick(X.Reply,b,r,X.Failed{}),yes,no) == Bool.pick(X.Reply,b,U.also(r,yes,no),X.Failed{}) : X.Reply}:
  match b:
    case True{}: {==}
    case False{}: {==}

# The element is asked only inside the table. Both answers go on.
def elements(+o: N.Outer,+q: C.Kit,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,
             -yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply,+same: K.Linked(a,xs,q),+kept: H.Kept(a,xs,i,k,ls),+length: K.Count(a,zs),
             one: @+ws: U.Rows() -> @+length: K.Count(a,ws) -> N.Meets(o,W.End{},T.start(table_locals(R.owner(a,xs),ls),ws,E.flag(True{})),m,1n+S.rows(xs),R.owner(a,xs),i,yes(ws)),
             two: @+ws: U.Rows() -> @+length: K.Count(a,ws) -> N.Meets(o,W.End{},T.start(table_locals(R.owner(a,xs),ls),ws,E.flag(False{})),m,1n+S.rows(xs),R.owner(a,xs),i,no(ws))) ->
  N.Meets(o,grown_with(q),T.start(ls,zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,U.also(U.element(K.mode(m),xs,zs,k),yes,no)):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +ws = table_locals(p,ls)
  +j = S.cell(S.row_at(zs,k),1n)
  +r = U.relative(K.mode(m),xs,zs,j)
  +c = Nat.cmp(k,S.rows(R.initial(a)))
  +g = T.start(ws,zs,top(j,p))
  +call : W.Code = W.Call{G.cc_relative_fields_index(),3n,C.relative(q),W.End{}}
  %Equal.sym(X.Reply,U.also(U.element(K.mode(m),xs,zs,k),yes,no),Bool.pick(X.Reply,Nat.is_lt(k,S.rows(zs)),U.also(r,yes,no),X.Failed{}),picked(Nat.is_lt(k,S.rows(zs)),r,yes,no)) :
    N.Meets(o,grown_with(q),T.start(ls,zs,W.EmptyStack{}),m,n,p,i,_)
  %Equal.sym(Nat,S.rows(zs),S.rows(R.initial(a)),length) :
    N.Meets(o,grown_with(q),T.start(ls,zs,W.EmptyStack{}),m,n,p,i,Bool.pick(X.Reply,Nat.is_lt(k,_),U.also(r,yes,no),X.Failed{}))
  N.then(o,J.prefix(A.take(18n,grown(),W.End{})),A.after(18n,grown_with(q)),T.start(ls,zs,W.EmptyStack{}),T.start(ws,zs,below(p)),m,n,p,i,
    Bool.pick(X.Reply,Cmp.is_lt(c),U.also(r,yes,no),X.Failed{}),
    early(a,xs,zs,ls,m,n,H.is_own(a,xs,i,k,ls,kept)),
    N.then(o,J.prefix(A.take(23n,A.after(18n,grown()),W.End{})),call,T.start(ws,zs,below(p)),L.bounded(c,g),m,n,p,i,
      Bool.pick(X.Reply,Cmp.is_lt(c),U.also(r,yes,no),X.Failed{}),
      T.guarded(J.prefix(middle()),late(),T.start(ws,zs,below(p)),Cmp.is_ge(c),T.start(ws,zs,row_base(p)),Bool.pick(W.Flow,Cmp.is_lt(c),g,W.Trap{}),m,n,
        bound(a,xs,zs,k,ls,m,n,H.is_kind(a,xs,i,k,ls,kept)),element(a,xs,zs,k,ws,m,n,H.is_kind(a,xs,i,k,ls,kept))),
      N.bounded(o,call,c,g,m,n,p,i,U.also(r,yes,no),
        replied(a,o,W.End{},ws,r,yes,no,C.relative(q),g,m,n,p,i,Q.relative(S.rows(R.initial(a)),K.mode(m),xs,j)(zs,length),
          asks(a,xs,q,same,zs,j,ws,m,length),one,two))))

def lead() -> W.Code:
  A.take(6n,A.after(5n,A.block(58n,C.fields())),W.End{})

# The first flag moves to local 5 and the record itself is asked.
def posed(+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+b: Bool,+ls: W.Locals,+m: Nat,+n: Nat,
          rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {F.path(W.limited(lead(),T.start(ls,zs,E.flag(b)),m,n)) == T.start(W.SetAt{5n,W.Flag{b},ls},zs,top(i,R.owner(a,xs))) : W.Flow}:
  +p = R.owner(a,xs)
  +ws : W.Locals = W.SetAt{5n,W.Flag{b},ls}
  +want = T.start(ws,zs,top(i,p))
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) : {F.path(W.limited(A.after(4n,lead()),W.push(_,ws,W.EmptyStack{},R.state(zs)),m,n)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) : {F.path(W.limited(A.after(5n,lead()),W.push(_,ws,below(p),R.state(zs)),m,n)) == want : W.Flow}
  {==}

def either(+b: Bool,+r: X.Reply) ->
  {Bool.pick(X.Reply,b,U.also(r,U.keep(True{}),U.keep(True{})),r) == U.also(r,U.keep(True{}),U.keep(b)) : X.Reply}:
  match b r:
    case True{} _: {==}
    case False{} X.Failed{}: {==}
    case False{} X.Flagged{True{},zs}: {==}
    case False{} X.Flagged{False{},zs}: {==}

def yes_code() -> W.Code:
  W.Step{W.True32{},W.End{}}

def back() -> W.Code:
  W.Step{W.Get{5n},W.End{}}

def second(+q: C.Kit,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+b: Bool,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,zs),
           +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  N.Meets(inside(),A.after(5n,closing(q)),T.start(ls,zs,E.flag(b)),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(X.Reply,b,U.also(U.relative(K.mode(m),xs,zs,i),U.keep(True{}),U.keep(True{})),U.relative(K.mode(m),xs,zs,i))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +r = U.relative(K.mode(m),xs,zs,i)
  +ws : W.Locals = W.SetAt{5n,W.Flag{b},ls}
  %Equal.sym(X.Reply,Bool.pick(X.Reply,b,U.also(r,U.keep(True{}),U.keep(True{})),r),U.also(r,U.keep(True{}),U.keep(b)),either(b,r)) :
    N.Meets(inside(),A.after(5n,closing(q)),T.start(ls,zs,E.flag(b)),m,n,p,i,_)
  N.then(inside(),J.prefix(lead()),A.after(11n,closing(q)),T.start(ls,zs,E.flag(b)),T.start(ws,zs,top(i,p)),m,n,p,i,U.also(r,U.keep(True{}),U.keep(b)),
    posed(a,xs,zs,i,b,ls,m,n,rec,key),
    replied(a,inside(),A.after(12n,closing(q)),ws,r,U.keep(True{}),U.keep(b),C.relative(q),T.start(ws,zs,top(i,p)),m,n,p,i,
      Q.relative(S.rows(R.initial(a)),K.mode(m),xs,i)(zs,length),asks(a,xs,q,same,zs,i,ws,m,length),
      +ts => +length => E.fork(inside(),yes_code(),back(),last(),True{},ws,ts,m,n,p,i,X.Flagged{True{},ts},
        answered(a,xs,ts,i,k,True{},ws,m,n,rec,key)),
      +ts => +length => E.fork(inside(),yes_code(),back(),last(),False{},ws,ts,m,n,p,i,X.Flagged{b,ts},
        answered(a,xs,ts,i,k,b,ws,m,n,rec,key))))

def tail(+check: U.Mode,+xs: U.Rows(),+k: Nat,+rec: Bool,+zs: U.Rows()) -> X.Reply:
  Bool.pick(X.Reply,rec,X.Flagged{True{},zs},U.element(check,xs,zs,k))

def asking(+x: Nat) -> W.Code:
  W.Step{W.Get{x},W.End{}}

def marked(+x: Nat,+b: Bool,+ls: W.Locals,+zs: U.Rows(),+m: Nat,+n: Nat,ok: {W.get(ls,x) == W.Flag{b} : W.Slot}) ->
  {F.path(W.limited(asking(x),T.start(ls,zs,W.EmptyStack{}),m,n)) == T.start(ls,zs,E.flag(b)) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,x),W.Flag{b},ok) : {F.path(T.read(asking(x),ls,zs,_,m,n)) == T.start(ls,zs,E.flag(b)) : W.Flow}
  {==}

def other(+q: C.Kit) -> W.Code:
  W.Step{W.Get{6n},W.If32{grown_with(q),H.false(),W.End{}}}

def first(+q: C.Kit,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,zs),
          +kept: H.Kept(a,xs,i,k,ls),+grows: {W.get(ls,6n) == W.Flag{Bool.not(rec)} : W.Slot}) ->
  N.Meets(inside(),A.after(4n,closing(q)),T.start(ls,zs,E.flag(rec)),m,1n+S.rows(xs),R.owner(a,xs),i,U.linked(K.mode(m),xs,i,tail(K.mode(m),xs,k,rec,zs))):
  match rec:
    case True{}:
      E.fork(inside(),yes_code(),other(q),A.after(5n,closing(q)),True{},ls,zs,m,1n+S.rows(xs),R.owner(a,xs),i,U.linked(K.mode(m),xs,i,tail(K.mode(m),xs,k,True{},zs)),
        second(q,a,xs,zs,i,k,True{},ls,m,same,length,H.is_own(a,xs,i,k,ls,kept),H.is_key(a,xs,i,k,ls,kept)))
    case False{}:
      E.fork(inside(),yes_code(),other(q),A.after(5n,closing(q)),False{},ls,zs,m,1n+S.rows(xs),R.owner(a,xs),i,U.linked(K.mode(m),xs,i,tail(K.mode(m),xs,k,False{},zs)),
        N.then(N.Inside{A.after(5n,closing(q)),inside()},J.prefix(asking(6n)),A.after(1n,other(q)),T.start(ls,zs,W.EmptyStack{}),T.start(ls,zs,E.flag(True{})),m,1n+S.rows(xs),R.owner(a,xs),i,
          U.linked(K.mode(m),xs,i,tail(K.mode(m),xs,k,False{},zs)),marked(6n,True{},ls,zs,m,1n+S.rows(xs),grows),
          E.fork(N.Inside{A.after(5n,closing(q)),inside()},grown_with(q),H.false(),W.End{},True{},ls,zs,m,1n+S.rows(xs),R.owner(a,xs),i,
            U.linked(K.mode(m),xs,i,tail(K.mode(m),xs,k,False{},zs)),
            elements(N.Inside{W.End{},N.Inside{A.after(5n,closing(q)),inside()}},q,a,xs,zs,i,k,ls,m,
              +ws => U.also(U.relative(K.mode(m),xs,ws,i),U.keep(True{}),U.keep(True{})),+ws => U.relative(K.mode(m),xs,ws,i),same,kept,length,
              +ws => +length => second(q,a,xs,ws,i,k,True{},table_locals(R.owner(a,xs),ls),m,same,length,H.is_own(a,xs,i,k,ls,kept),H.is_key(a,xs,i,k,ls,kept)),
              +ws => +length => second(q,a,xs,ws,i,k,False{},table_locals(R.owner(a,xs),ls),m,same,length,H.is_own(a,xs,i,k,ls,kept),H.is_key(a,xs,i,k,ls,kept))))))

def questions(+q: C.Kit,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,zs),
              +kept: H.Kept(a,xs,i,k,ls),+marks: Marked(rec,True{},ls)) ->
  N.Meets(home(),W.Block{closing(q),W.End{}},T.start(ls,zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,U.linked(K.mode(m),xs,i,tail(K.mode(m),xs,k,rec,zs))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +r = U.linked(K.mode(m),xs,i,tail(K.mode(m),xs,k,rec,zs))
  E.enter(home(),closing(q),W.End{},ls,zs,m,n,p,i,r,
    N.then(inside(),J.prefix(front()),A.after(3n,closing(q)),T.start(ls,zs,W.EmptyStack{}),T.start(ls,zs,W.EmptyStack{}),m,n,p,i,r,
      tested(True{},zs,ls,m,n,is_held(rec,True{},ls,marks)),
      N.then(inside(),J.prefix(asking(7n)),A.after(4n,closing(q)),T.start(ls,zs,W.EmptyStack{}),T.start(ls,zs,E.flag(rec)),m,n,p,i,r,
        marked(7n,rec,ls,zs,m,n,is_rests(rec,True{},ls,marks)),
        first(q,a,xs,zs,i,k,rec,ls,m,same,length,kept,is_grows(rec,True{},ls,marks)))))
