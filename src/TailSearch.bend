import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./GuardPublish.bend as Pub
import ./GuardScanLimit.bend as GL
import ./ImageTypeRule.bend as X
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizePredicate.bend as SP
import ./SizeProbe.bend as PP
import ./SizeReturn.bend as R
import ./StorageSlot.bend as L
import ./TailCall.bend as K
import ./TailCode.bend as C
import ./TailCount.bend as Q
import ./TailEnds.bend as B
import ./TailFields.bend as FF
import ./TailFlow.bend as N
import ./TailGrow.bend as H
import ./TailReply.bend as P
import ./TailRule.bend as U
import ./TailSteps.bend as E
import ./TailTests.bend as T
import ./TailWalk.bend as I
import ./Target.bend as G
import ./Wasm.bend as W

# The search of one record, in the order of the machine.
def before() -> N.Outer:
  N.Inside{W.End{},N.Top{}}

def turns(+q: C.Kit,+xs: U.Rows()) -> W.Code:
  W.unroll(1n+S.rows(xs),C.body(q))

def last(+q: C.Kit,+c: W.Code) -> W.Code:
  C.rest(q,c)

# The fields are walked when the type grows or answered yes.
def first_gate() -> W.Code:
  A.take(2n,A.block(0n,C.fields()),W.End{})

def second_gate() -> W.Code:
  A.after(2n,A.block(0n,C.fields()))

def grown(+b: Bool,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,ok: {W.get(ls,6n) == W.Flag{b} : W.Slot}) ->
  {F.path(W.limited(first_gate(),T.start(ls,ys,W.EmptyStack{}),m,n)) == T.leave(b,ls,ys) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,6n),W.Flag{b},ok) : {F.path(T.read(first_gate(),ls,ys,_,m,n)) == T.leave(b,ls,ys) : W.Flow}
  {==}

def rested(+b: Bool,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,ok: {W.get(ls,7n) == W.Flag{b} : W.Slot}) ->
  {F.path(W.limited(second_gate(),T.start(ls,ys,W.EmptyStack{}),m,n)) == I.quit(Bool.not(b),ls,ys) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,7n),W.Flag{b},ok) : {F.path(T.read(second_gate(),ls,ys,_,m,n)) == I.quit(Bool.not(b),ls,ys) : W.Flow}
  {==}

def gate() -> W.Code:
  A.block(0n,C.fields())

def opens(+rec: Bool,+t: W.Code,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: X.Reply,
          six: {W.get(ls,6n) == W.Flag{Bool.not(rec)} : W.Slot},seven: {W.get(ls,7n) == W.Flag{rec} : W.Slot},
          ok: N.Meets(B.home(),t,T.start(ls,ys,W.EmptyStack{}),m,n,p,i,r)) ->
  N.Meets(B.home(),W.Block{gate(),t},T.start(ls,ys,W.EmptyStack{}),m,n,p,i,r):
  match rec:
    case False{}:
      E.enter(B.home(),gate(),t,ls,ys,m,n,p,i,r,
        N.then(N.Inside{t,B.home()},J.prefix(first_gate()),second_gate(),T.start(ls,ys,W.EmptyStack{}),W.Jump{0n,ls,R.state(ys)},m,n,p,i,r,grown(True{},ls,ys,m,n,six),
          E.out(B.home(),t,second_gate(),ls,ys,m,n,p,i,r,ok)))
    case True{}:
      E.enter(B.home(),gate(),t,ls,ys,m,n,p,i,r,
        N.then(N.Inside{t,B.home()},J.prefix(first_gate()),second_gate(),T.start(ls,ys,W.EmptyStack{}),T.start(ls,ys,W.EmptyStack{}),m,n,p,i,r,grown(False{},ls,ys,m,n,six),
          N.then(N.Inside{t,B.home()},J.prefix(second_gate()),W.End{},T.start(ls,ys,W.EmptyStack{}),T.start(ls,ys,W.EmptyStack{}),m,n,p,i,r,rested(True{},ls,ys,m,n,seven),ok)))

# Neither flag is set: the record has no tail of its own.
def skips(+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+kept: H.Kept(a,xs,i,k,ls),
          six: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},seven: {W.get(ls,7n) == W.Flag{False{}} : W.Slot}) ->
  N.Meets(before(),W.Block{W.Block{gate(),t},W.End{}},T.start(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,X.Flagged{False{},ys}):
  +p = R.owner(a,xs)
  +r : X.Reply = X.Flagged{False{},ys}
  E.enter(before(),W.Block{gate(),t},W.End{},ls,ys,m,n,p,i,r,
    E.enter(B.home(),gate(),t,ls,ys,m,n,p,i,r,
      N.then(N.Inside{t,B.home()},J.prefix(first_gate()),second_gate(),T.start(ls,ys,W.EmptyStack{}),T.start(ls,ys,W.EmptyStack{}),m,n,p,i,r,grown(False{},ls,ys,m,n,six),
        N.then(N.Inside{t,B.home()},J.prefix(second_gate()),W.End{},T.start(ls,ys,W.EmptyStack{}),W.Jump{1n,ls,R.state(ys)},m,n,p,i,r,rested(False{},ls,ys,m,n,seven),
          E.up(B.home(),t,W.End{},0n,ls,ys,m,n,p,i,r,
            E.out(before(),W.End{},t,ls,ys,m,n,p,i,r,
              B.refused(a,xs,ys,i,k,ls,m,n,kept)))))))

def prefixed(+here: Bool,+b: Bool,+r: X.Reply,-yes: @+zs: U.Rows() -> X.Reply,ok: {here == True{} : Bool}) ->
  {U.also(Bool.pick(X.Reply,here,Bool.pick(X.Reply,b,r,X.Failed{}),X.Failed{}),yes,U.keep(False{})) == Bool.pick(X.Reply,b,U.also(r,yes,U.keep(False{})),X.Failed{}) : X.Reply}:
  %Equal.sym(Bool,here,True{},ok) :
    {U.also(Bool.pick(X.Reply,_,Bool.pick(X.Reply,b,r,X.Failed{}),X.Failed{}),yes,U.keep(False{})) == Bool.pick(X.Reply,b,U.also(r,yes,U.keep(False{})),X.Failed{}) : X.Reply}
  B.picked(b,r,yes,U.keep(False{}))

def set() -> W.Code:
  A.take(4n,A.after(1n,C.fields()),W.End{})

def setting(+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat) ->
  {F.path(W.limited(set(),T.start(ls,ys,W.EmptyStack{}),m,n)) == T.start(W.SetAt{8n,W.Flag{True{}},ls},ys,W.EmptyStack{}) : W.Flow}:
  {==}

def marked(+rec: Bool,+a: R.ABI,+xs: U.Rows(),+d: Nat,+ls: W.Locals,six: {W.get(ls,6n) == W.Flag{Bool.not(rec)} : W.Slot},seven: {W.get(ls,7n) == W.Flag{rec} : W.Slot}) ->
  B.Marked(rec,True{},I.first_locals(a,xs,d,ls)):
  %six : {B.Extra{W.get(ls,6n),W.get(ls,7n),W.Flag{True{}},W.Flag{False{}}} == B.Extra{_,W.Flag{rec},W.Flag{True{}},W.Flag{False{}}} : B.Extra}
  %seven : {B.Extra{W.get(ls,6n),W.get(ls,7n),W.Flag{True{}},W.Flag{False{}}} == B.Extra{W.get(ls,6n),_,W.Flag{True{}},W.Flag{False{}}} : B.Extra}
  {==}

def after(+rec: Bool,+q: C.Kit,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,ys),+kept: H.Kept(a,xs,i,k,ls),
          +here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},+six: {W.get(ls,6n) == W.Flag{Bool.not(rec)} : W.Slot},+seven: {W.get(ls,7n) == W.Flag{rec} : W.Slot}) ->
  N.Meets(before(),W.Block{last(q,turns(q,xs)),W.End{}},T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    U.after(K.mode(m),xs,ys,i,+zs => B.tail(K.mode(m),xs,k,rec,zs))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +d = S.cell(S.row_at(ys,i),3n)
  +b = Nat.cmp(d,S.rows(xs))
  +j = D.wide(S.row_at(xs,d),4n)
  +g = FF.goal(n,m,xs,i,k,rec,ys,j)
  +r = Bool.pick(X.Reply,Cmp.is_lt(b),g,X.Failed{})
  +code = last(q,turns(q,xs))
  +ws = I.first_locals(a,xs,d,ls)
  %Equal.sym(X.Reply,U.after(K.mode(m),xs,ys,i,+zs => B.tail(K.mode(m),xs,k,rec,zs)),r,
    prefixed(Nat.is_lt(i,S.rows(ys)),Cmp.is_lt(b),U.scan(n,K.mode(m),i,xs,ys,j),+zs => FF.questions(m,xs,i,k,rec,zs),H.smaller(a,ys,i,length,here))) :
    N.Meets(before(),W.Block{code,W.End{}},T.start(ls,ys,W.EmptyStack{}),m,n,p,i,_)
  E.enter(before(),code,W.End{},ls,ys,m,n,p,i,r,
    opens(rec,A.after(1n,code),ls,ys,m,n,p,i,r,six,seven,
      N.then(B.home(),J.prefix(set()),A.after(5n,code),T.start(ls,ys,W.EmptyStack{}),T.start(W.SetAt{8n,W.Flag{True{}},ls},ys,W.EmptyStack{}),m,n,p,i,r,setting(ls,ys,m,n),
        N.then(B.home(),J.prefix(I.piece(5n,17n)),A.after(22n,code),T.start(W.SetAt{8n,W.Flag{True{}},ls},ys,W.EmptyStack{}),T.start(I.headed(p,ls),ys,W.EmptyStack{}),m,n,p,i,r,
          I.opened(a,xs,ys,ls,m,n,H.is_own(a,xs,i,k,ls,kept)),
          N.then(B.home(),J.prefix(I.piece(22n,35n)),A.after(57n,code),T.start(I.headed(p,ls),ys,W.EmptyStack{}),L.bounded(b,T.start(ws,ys,W.EmptyStack{})),m,n,p,i,r,
            I.first(a,xs,ys,i,ls,m,n,H.is_at(a,xs,i,k,ls,kept)),
            N.bounded(B.home(),A.after(57n,code),b,T.start(ws,ys,W.EmptyStack{}),m,n,p,i,g,
              E.enter(B.home(),W.Block{turns(q,xs),W.End{}},A.after(58n,code),ws,ys,m,n,p,i,g,
                E.enter(N.Inside{W.Block{B.closing(q),W.End{}},B.home()},turns(q,xs),W.End{},ws,ys,m,n,p,i,g,
                  FF.walk(n,q,a,xs,i,k,rec,m,same,here)(S.cell(S.row_at(xs,d),4n),ys,ws,length,kept,marked(rec,a,xs,d,ls,six,seven),{==})))))))))

# The rest of the search once the growing-array flag is on the stack.
def suffix(+q: C.Kit,+child: W.Code,+c: W.Code) -> W.Code:
  A.after(104n,C.inner(q,child,c))

def noted() -> W.Code:
  A.take(4n,A.after(104n,C.search()),W.End{})

def note(+b: Bool,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat) ->
  {F.path(W.limited(noted(),T.start(ls,ys,E.flag(b)),m,n)) == T.start(W.SetAt{6n,W.Flag{b},ls},ys,E.flag(Bool.not(b))) : W.Flow}:
  {==}

def noted_seven() -> W.Code:
  A.take(3n,A.after(109n,C.search()),W.End{})

def keep(+b: Bool,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat) ->
  {F.path(W.limited(noted_seven(),T.start(ls,ys,E.flag(b)),m,n)) == T.start(W.SetAt{7n,W.Flag{b},ls},ys,W.EmptyStack{}) : W.Flow}:
  {==}

def body(+q: C.Kit,+xs: U.Rows()) -> W.Code:
  last(q,turns(q,xs))

def down(+child: W.Code) -> W.Code:
  W.Call{G.cc_relative_tail_struct_index(),2n,child,W.End{}}

def nested(+child: W.Code) -> W.Code:
  J.emit(J.prefix(T.pair(12n)),down(child))

def Below(+d: Nat,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+m: Nat) -> Type:
  @+zs: U.Rows() -> @+j: Nat -> @+ls: W.Locals -> @+bare: {W.shared(ls) == W.BaseLocals{} : W.Locals} -> @+length: K.Count(a,zs) ->
    {R.finish(W.limited(child,R.start(PP.params(False{},R.owner(a,xs),j,ls),zs),m,1n+S.rows(xs))) == Pub.end(U.run(d,K.mode(m),xs,zs,j)) : W.Flow}

# A nested search starts without a caller frame of its own.
def alone(+ls: W.Locals,ok: {W.shared(ls) == W.BaseLocals{} : W.Locals}) -> {W.shared(W.shared(ls)) == W.BaseLocals{} : W.Locals}:
  %Equal.sym(W.Locals,W.shared(ls),W.BaseLocals{},ok) : {W.shared(_) == W.BaseLocals{} : W.Locals}
  {==}

def array(+q: C.Kit,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,ys),+kept: H.Kept(a,xs,i,k,ls),
          +here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  N.Meets(before(),suffix(q,child,turns(q,xs)),T.start(ls,ys,E.flag(True{})),m,1n+S.rows(xs),R.owner(a,xs),i,
    U.after(K.mode(m),xs,ys,i,+ts => U.element(K.mode(m),xs,ts,k))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +code = suffix(q,child,turns(q,xs))
  +r = U.after(K.mode(m),xs,ys,i,+ts => U.element(K.mode(m),xs,ts,k))
  +us : W.Locals = W.SetAt{6n,W.Flag{True{}},ls}
  +ws : W.Locals = W.SetAt{7n,W.Flag{False{}},us}
  N.then(before(),J.prefix(noted()),A.after(4n,code),T.start(ls,ys,E.flag(True{})),T.start(us,ys,E.flag(False{})),m,n,p,i,r,note(True{},ls,ys,m,n),
    E.fork(before(),nested(child),H.false(),A.after(5n,code),False{},us,ys,m,n,p,i,r,
      N.then(before(),J.prefix(noted_seven()),A.after(8n,code),T.start(us,ys,E.flag(False{})),T.start(ws,ys,W.EmptyStack{}),m,n,p,i,r,keep(False{},us,ys,m,n),
        after(False{},q,a,xs,ys,i,k,ws,m,same,length,kept,here,{==},{==}))))

def record(+d: Nat,+q: C.Kit,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,ys),+kept: H.Kept(a,xs,i,k,ls),
           +here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},ih: Below(d,child,a,xs,m)) ->
  N.Meets(before(),suffix(q,child,turns(q,xs)),T.start(ls,ys,E.flag(False{})),m,1n+S.rows(xs),R.owner(a,xs),i,
    U.also(U.run(d,K.mode(m),xs,ys,k),+ts => U.after(K.mode(m),xs,ts,i,U.keep(True{})),U.keep(False{}))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +code = suffix(q,child,turns(q,xs))
  +v = U.run(d,K.mode(m),xs,ys,k)
  +r = U.also(v,+ts => U.after(K.mode(m),xs,ts,i,U.keep(True{})),U.keep(False{}))
  +us : W.Locals = W.SetAt{6n,W.Flag{False{}},ls}
  +o : N.Outer = N.Inside{A.after(5n,code),before()}
  +f = T.start(us,ys,T.ask(k,p))
  N.then(before(),J.prefix(noted()),A.after(4n,code),T.start(ls,ys,E.flag(False{})),T.start(us,ys,E.flag(True{})),m,n,p,i,r,note(False{},ls,ys,m,n),
    E.fork(before(),nested(child),H.false(),A.after(5n,code),True{},us,ys,m,n,p,i,r,
      N.then(o,J.prefix(T.pair(12n)),down(child),T.start(us,ys,W.EmptyStack{}),f,m,n,p,i,r,
        T.operands(a,xs,k,12n,us,ys,m,n,H.is_own(a,xs,i,k,ls,kept),H.is_kind(a,xs,i,k,ls,kept)),
        N.then(o,J.prefix(down(child)),W.End{},f,R.bind(Pub.end(v),us),m,n,p,i,r,
          E.call(a,xs,G.cc_relative_tail_struct_index(),child,ys,k,us,m,n,Pub.end(v),ih(ys,k,W.shared(us),alone(us,H.is_base(a,xs,i,k,ls,kept)),length)),
          E.split(a,o,W.End{},us,v,+ts => U.after(K.mode(m),xs,ts,i,U.keep(True{})),U.keep(False{}),m,n,p,i,Q.run(S.rows(R.initial(a)),d,K.mode(m),xs)(k)(ys,length),
            +ts => +length => N.then(before(),J.prefix(noted_seven()),A.after(8n,code),T.start(us,ts,E.flag(True{})),T.start(W.SetAt{7n,W.Flag{True{}},us},ts,W.EmptyStack{}),m,n,p,i,
              U.after(K.mode(m),xs,ts,i,U.keep(True{})),keep(True{},us,ts,m,n),
              after(True{},q,a,xs,ts,i,k,W.SetAt{7n,W.Flag{True{}},us},m,same,length,kept,here,{==},{==})),
            +ts => +length => N.then(before(),J.prefix(noted_seven()),A.after(8n,code),T.start(us,ts,E.flag(False{})),T.start(W.SetAt{7n,W.Flag{False{}},us},ts,W.EmptyStack{}),m,n,p,i,
              X.Flagged{False{},ts},keep(False{},us,ts,m,n),
              skips(A.after(1n,body(q,xs)),a,xs,ts,i,k,W.SetAt{7n,W.Flag{False{}},us},m,n,kept,{==},{==})))))))

def item(+from: Nat,+q: C.Kit,+child: W.Code,+xs: U.Rows()) -> W.Code:
  A.after(from,C.inner(q,child,turns(q,xs)))

def follow(+d: Nat,+q: C.Kit,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,ys),+kept: H.Kept(a,xs,i,k,ls),
           +here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},ih: Below(d,child,a,xs,m)) ->
  N.Meets(before(),item(98n,q,child,xs),T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    U.follow(K.mode(m),xs,ys,i,k,+zs => +k => U.run(d,K.mode(m),xs,zs,k))):
  H.growing(before(),q,item(104n,q,child,xs),a,xs,ys,i,k,ls,m,+zs => U.after(K.mode(m),xs,zs,i,+ts => U.element(K.mode(m),xs,ts,k)),
    +zs => U.also(U.run(d,K.mode(m),xs,zs,k),+ts => U.after(K.mode(m),xs,ts,i,U.keep(True{})),U.keep(False{})),same,kept,length,
    +ws => +zs => +kept => +length => array(q,child,a,xs,zs,i,k,ws,m,same,length,kept,here),
    +ws => +zs => +kept => +length => record(d,q,child,a,xs,zs,i,k,ws,m,same,length,kept,here,ih))

# What the locals hold before the type of the tail field is known.
def Known(+a: R.ABI,+xs: U.Rows(),+i: Nat,+ls: W.Locals) -> Data:
  {H.regs(W.SetAt{12n,W.Long{0n},ls}) == H.want(a,xs,i,0n) : H.Regs}

def typed(+k: Nat,r: H.Regs) -> H.Regs:
  match r:
    case H.Regs{a,b,c,d,_,f}: H.Regs{a,b,c,d,W.Long{k},f}

def learned(+a: R.ABI,+xs: U.Rows(),+i: Nat,+j: Nat,+k: Nat,+ls: W.Locals,ok: Known(a,xs,i,ls)) -> H.Kept(a,xs,i,k,T.tail_locals(R.owner(a,xs),j,k,ls)):
  %ok : {typed(k,H.regs(W.SetAt{12n,W.Long{0n},ls})) == typed(k,_) : H.Regs}
  {==}

def is_own(+a: R.ABI,+xs: U.Rows(),+i: Nat,+ls: W.Locals,ok: Known(a,xs,i,ls)) -> {W.get(ls,0n) == R.owner(a,xs) : W.Slot}:
  H.is_own(a,xs,i,0n,W.SetAt{12n,W.Long{0n},ls},ok)

def is_key(+a: R.ABI,+xs: U.Rows(),+i: Nat,+ls: W.Locals,ok: Known(a,xs,i,ls)) -> {W.get(ls,1n) == W.Long{i} : W.Slot}:
  H.is_key(a,xs,i,0n,W.SetAt{12n,W.Long{0n},ls},ok)

def is_flag(+a: R.ABI,+xs: U.Rows(),+i: Nat,+ls: W.Locals,ok: Known(a,xs,i,ls)) -> {W.get(ls,3n) == W.Flag{False{}} : W.Slot}:
  H.is_flag(a,xs,i,0n,W.SetAt{12n,W.Long{0n},ls},ok)

def is_at(+a: R.ABI,+xs: U.Rows(),+i: Nat,+ls: W.Locals,ok: Known(a,xs,i,ls)) -> {W.get(ls,5n) == T.row(R.owner(a,xs),i) : W.Slot}:
  H.is_at(a,xs,i,0n,W.SetAt{12n,W.Long{0n},ls},ok)

def present(+here: Bool,+r: X.Reply,ok: {here == True{} : Bool}) -> {Bool.pick(X.Reply,here,r,X.Failed{}) == r : X.Reply}:
  %Equal.sym(Bool,here,True{},ok) : {Bool.pick(X.Reply,_,r,X.Failed{}) == r : X.Reply}
  {==}

def tailed(+d: Nat,+q: C.Kit,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,ys),+known: Known(a,xs,i,ls),
           +here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},ih: Below(d,child,a,xs,m)) ->
  N.Meets(before(),item(47n,q,child,xs),T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    U.record(K.mode(m),xs,ys,i,+zs => +k => U.run(d,K.mode(m),xs,zs,k))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +j = S.cell(S.row_at(ys,i),16n)
  +k = T.stored(xs,j)
  +b = Nat.cmp(j,S.rows(xs))
  +r = U.follow(K.mode(m),xs,ys,i,k,+zs => +k => U.run(d,K.mode(m),xs,zs,k))
  +out = Bool.pick(X.Reply,Cmp.is_lt(b),r,X.Failed{})
  +ws = T.tail_locals(p,j,k,ls)
  +g = T.start(ws,ys,W.EmptyStack{})
  %Equal.sym(X.Reply,U.record(K.mode(m),xs,ys,i,+zs => +k => U.run(d,K.mode(m),xs,zs,k)),out,present(Nat.is_lt(i,S.rows(ys)),out,H.smaller(a,ys,i,length,here))) :
    N.Meets(before(),item(47n,q,child,xs),T.start(ls,ys,W.EmptyStack{}),m,n,p,i,_)
  N.then(before(),J.prefix(T.piece(47n,17n)),item(64n,q,child,xs),T.start(ls,ys,W.EmptyStack{}),T.start(T.tables(p,ls),ys,W.EmptyStack{}),m,n,p,i,out,
    T.opened(a,xs,ys,ls,m,n,is_own(a,xs,i,ls,known)),
    N.then(before(),J.prefix(T.piece(64n,34n)),item(98n,q,child,xs),T.start(T.tables(p,ls),ys,W.EmptyStack{}),L.bounded(b,g),m,n,p,i,out,
      T.found(a,xs,ys,i,ls,m,n,is_at(a,xs,i,ls,known)),
      N.bounded(before(),item(98n,q,child,xs),b,g,m,n,p,i,r,
        follow(d,q,child,a,xs,ys,i,k,ws,m,same,length,learned(a,xs,i,j,k,ls,known),here,ih))))

def exits(+c: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+known: Known(a,xs,i,ls)) ->
  N.Meets(before(),c,W.Jump{0n,ls,R.state(ys)},m,n,R.owner(a,xs),i,X.Flagged{False{},ys}):
  E.out(N.Top{},W.End{},c,ls,ys,m,n,R.owner(a,xs),i,X.Flagged{False{},ys},
    N.live(ls,R.owner(a,xs),i,ys,False{},is_own(a,xs,i,ls,known),is_key(a,xs,i,ls,known),is_flag(a,xs,i,ls,known)))

# Class 2 means that the record has a tail of unknown size.
def compared() -> W.Code:
  A.take(3n,A.after(44n,C.search()),W.End{})

def compare(+w: Nat,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat) ->
  {F.path(W.limited(compared(),T.start(ls,ys,W.Push{W.Long{w},W.EmptyStack{}}),m,n)) == T.leave(Nat.is_ne(w,2n),ls,ys) : W.Flow}:
  {==}

def two(+b: Bool,+c: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,-yes: @+zs: U.Rows() -> X.Reply,+length: K.Count(a,zs),+known: Known(a,xs,i,ls),
        next: @+zs: U.Rows() -> @+length: K.Count(a,zs) -> N.Meets(before(),c,T.start(ls,zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,yes(zs))) ->
  N.Meets(before(),c,T.leave(Bool.not(b),ls,zs),m,1n+S.rows(xs),R.owner(a,xs),i,U.also(X.Flagged{b,zs},yes,U.keep(False{}))):
  match b:
    case True{}: next(zs,length)
    case False{}: exits(c,a,xs,zs,i,ls,m,1n+S.rows(xs),known)

def weighed(+v: D.Reply,+c: W.Code,+a: R.ABI,+xs: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,-yes: @+zs: U.Rows() -> X.Reply,count: Q.Count(S.rows(R.initial(a)),U.heavy(v)),+known: Known(a,xs,i,ls),
            next: @+zs: U.Rows() -> @+length: K.Count(a,zs) -> N.Meets(before(),c,T.start(ls,zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,yes(zs))) ->
  N.Meets(before(),J.emit(J.prefix(compared()),c),R.bind(R.end(v),ls),m,1n+S.rows(xs),R.owner(a,xs),i,U.also(U.heavy(v),yes,U.keep(False{}))):
  match v:
    case D.Failed{}: N.trapped(before(),J.emit(J.prefix(compared()),c),m,1n+S.rows(xs),R.owner(a,xs),i)
    case D.Sized{+k,+zs}:
      N.then(before(),J.prefix(compared()),c,T.start(ls,zs,W.Push{W.Long{D.size(k)},W.EmptyStack{}}),T.leave(Nat.is_ne(D.size(k),2n),ls,zs),m,1n+S.rows(xs),R.owner(a,xs),i,
        U.also(X.Flagged{Nat.is_eq(D.size(k),2n),zs},yes,U.keep(False{})),compare(D.size(k),ls,zs,m,1n+S.rows(xs)),
        two(Nat.is_eq(D.size(k),2n),c,a,xs,zs,i,ls,m,yes,count,known,next))

def sizes(+q: C.Kit) -> W.Code:
  W.Call{G.cc_size_class_index(),2n,C.size(q),W.End{}}

def inspect(+d: Nat,+q: C.Kit,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,ys),+known: Known(a,xs,i,ls),
            +here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},ih: Below(d,child,a,xs,m)) ->
  N.Meets(before(),item(41n,q,child,xs),T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    U.inspect(K.mode(m),xs,ys,i,+zs => +k => U.run(d,K.mode(m),xs,zs,k))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +v = X.classify(xs,ys,i,S.Modulo{m})
  +f = T.start(ls,ys,T.ask(i,p))
  +r = U.also(U.heavy(v),+zs => U.record(K.mode(m),xs,zs,i,+zs => +k => U.run(d,K.mode(m),xs,zs,k)),U.keep(False{}))
  N.then(before(),J.prefix(T.pair(1n)),item(43n,q,child,xs),T.start(ls,ys,W.EmptyStack{}),f,m,n,p,i,r,
    T.operands(a,xs,i,1n,ls,ys,m,n,is_own(a,xs,i,ls,known),is_key(a,xs,i,ls,known)),
    N.then(before(),J.prefix(sizes(q)),item(44n,q,child,xs),f,R.bind(R.end(v),ls),m,n,p,i,r,
      E.call(a,xs,G.cc_size_class_index(),C.size(q),ys,i,ls,m,n,R.end(v),P.size(a,xs,q,same,ys,i,m,W.shared(ls),length)),
      weighed(v,item(47n,q,child,xs),a,xs,i,ls,m,+zs => U.record(K.mode(m),xs,zs,i,+zs => +k => U.run(d,K.mode(m),xs,zs,k)),
        Q.size(S.rows(R.initial(a)),K.mode(m),xs,i)(ys,length),known,
        +zs => +length => tailed(d,q,child,a,xs,zs,i,ls,m,same,length,known,here,ih))))

# The two signs and the root flag, in the order of the machine.
def signed(+s: Cmp,+c: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,-r: X.Reply,+known: Known(a,xs,i,ls),
           next: N.Meets(before(),c,T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,r)) ->
  N.Meets(before(),c,T.leave(Cmp.is_lt(s),ls,ys),m,1n+S.rows(xs),R.owner(a,xs),i,Bool.pick(X.Reply,Cmp.is_ge(s),r,X.Flagged{False{},ys})):
  match s:
    case LT{}: exits(c,a,xs,ys,i,ls,m,1n+S.rows(xs),known)
    case EQ{}: next
    case GT{}: next

def rooted() -> W.Code:
  A.take(1n,A.after(14n,C.search()),W.End{})

def root(+b: Bool,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat) ->
  {F.path(W.limited(rooted(),T.start(ls,ys,E.flag(b)),m,n)) == T.leave(b,ls,ys) : W.Flow}:
  {==}

def Later(+c: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+r: X.Reply) -> Type:
  N.Meets(before(),c,T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,r)

def flagged(+b: Bool,+c: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,-r: X.Reply,+known: Known(a,xs,i,ls),
            next: N.Meets(before(),c,T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,r)) ->
  N.Meets(before(),J.emit(J.prefix(rooted()),c),T.start(ls,ys,E.flag(b)),m,1n+S.rows(xs),R.owner(a,xs),i,Bool.pick(X.Reply,b,X.Flagged{False{},ys},r)):
  N.then(before(),J.prefix(rooted()),c,T.start(ls,ys,E.flag(b)),T.leave(b,ls,ys),m,1n+S.rows(xs),R.owner(a,xs),i,Bool.pick(X.Reply,b,X.Flagged{False{},ys},r),
    root(b,ls,ys,m,1n+S.rows(xs)),
    N.pick(before(),c,b,W.Jump{0n,ls,R.state(ys)},T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,X.Flagged{False{},ys},r,
      exits(c,a,xs,ys,i,ls,m,1n+S.rows(xs),known),next))

def inspected(+d: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat) -> X.Reply:
  U.inspect(K.mode(m),xs,ys,i,+zs => +k => U.run(d,K.mode(m),xs,zs,k))

def ending(+d: Nat,+q: C.Kit,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,ys),+known: Known(a,xs,i,ls),
           +here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},ih: Below(d,child,a,xs,m)) ->
  Later(item(28n,q,child,xs),a,xs,ys,i,ls,m,Bool.pick(X.Reply,D.nonnegative(S.cell(S.row_at(ys,i),16n)),inspected(d,xs,ys,i,m),X.Flagged{False{},ys})):
  +s = Z.compare(S.cell(S.row_at(ys,i),16n),0n)
  +r = inspected(d,xs,ys,i,m)
  N.then(before(),J.prefix(T.piece(28n,13n)),item(41n,q,child,xs),T.start(ls,ys,W.EmptyStack{}),T.leave(Cmp.is_lt(s),ls,ys),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(X.Reply,Cmp.is_ge(s),r,X.Flagged{False{},ys}),T.ended(a,xs,ys,i,ls,m,1n+S.rows(xs),is_at(a,xs,i,ls,known)),
    signed(s,item(41n,q,child,xs),a,xs,ys,i,ls,m,r,known,inspect(d,q,child,a,xs,ys,i,ls,m,same,length,known,here,ih)))

def declared(+d: Nat,+q: C.Kit,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,ys),+known: Known(a,xs,i,ls),
             +here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},ih: Below(d,child,a,xs,m)) ->
  Later(item(15n,q,child,xs),a,xs,ys,i,ls,m,Bool.pick(X.Reply,D.nonnegative(S.cell(S.row_at(ys,i),3n)),
    Bool.pick(X.Reply,D.nonnegative(S.cell(S.row_at(ys,i),16n)),inspected(d,xs,ys,i,m),X.Flagged{False{},ys}),X.Flagged{False{},ys})):
  +s = Z.compare(S.cell(S.row_at(ys,i),3n),0n)
  +r = Bool.pick(X.Reply,D.nonnegative(S.cell(S.row_at(ys,i),16n)),inspected(d,xs,ys,i,m),X.Flagged{False{},ys})
  N.then(before(),J.prefix(T.piece(15n,13n)),item(28n,q,child,xs),T.start(ls,ys,W.EmptyStack{}),T.leave(Cmp.is_lt(s),ls,ys),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(X.Reply,Cmp.is_ge(s),r,X.Flagged{False{},ys}),T.declared(a,xs,ys,i,ls,m,1n+S.rows(xs),is_at(a,xs,i,ls,known)),
    signed(s,item(28n,q,child,xs),a,xs,ys,i,ls,m,r,known,ending(d,q,child,a,xs,ys,i,ls,m,same,length,known,here,ih)))

# The root predicate traps on a declaration outside the node table.
def screened(+s: Cmp,+v: Bool,+o: Bool,+t: Bool,+c: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+r: X.Reply,+known: Known(a,xs,i,ls),
             next: Later(c,a,xs,ys,i,ls,m,Bool.pick(X.Reply,Cmp.is_ge(s),Bool.pick(X.Reply,t,r,X.Flagged{False{},ys}),X.Flagged{False{},ys}))) ->
  N.Meets(before(),J.emit(J.prefix(rooted()),c),R.bind(SP.rule(ys,True{},Bool.and(True{},Cmp.is_ge(s)),v,o),ls),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(X.Reply,Cmp.is_ge(s),Bool.pick(X.Reply,v,Bool.pick(X.Reply,Bool.and(Bool.not(o),t),r,X.Flagged{False{},ys}),X.Failed{}),X.Flagged{False{},ys})):
  match s v o:
    case LT{} _ _: flagged(False{},c,a,xs,ys,i,ls,m,X.Flagged{False{},ys},known,next)
    case EQ{} False{} _: N.trapped(before(),J.emit(J.prefix(rooted()),c),m,1n+S.rows(xs),R.owner(a,xs),i)
    case GT{} False{} _: N.trapped(before(),J.emit(J.prefix(rooted()),c),m,1n+S.rows(xs),R.owner(a,xs),i)
    case EQ{} True{} True{}: flagged(True{},c,a,xs,ys,i,ls,m,Bool.pick(X.Reply,t,r,X.Flagged{False{},ys}),known,next)
    case GT{} True{} True{}: flagged(True{},c,a,xs,ys,i,ls,m,Bool.pick(X.Reply,t,r,X.Flagged{False{},ys}),known,next)
    case EQ{} True{} False{}: flagged(False{},c,a,xs,ys,i,ls,m,Bool.pick(X.Reply,t,r,X.Flagged{False{},ys}),known,next)
    case GT{} True{} False{}: flagged(False{},c,a,xs,ys,i,ls,m,Bool.pick(X.Reply,t,r,X.Flagged{False{},ys}),known,next)

def roots() -> W.Code:
  W.Call{G.root_struct_type_index(),2n,G.root_struct_type_body(),W.End{}}

# The predicate itself has no loop, so the visit limit does not matter.
def predicate(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,length: K.Count(a,ys),here: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {R.finish(W.limited(G.root_struct_type_body(),R.start(PP.params(False{},R.owner(a,xs),i,ls),ys),m,1n+S.rows(xs))) == SP.test(xs,ys,i,True{}) : W.Flow}:
  +e = R.start(PP.params(False{},R.owner(a,xs),i,ls),ys)
  +c = G.root_struct_type_body()
  %Equal.sym(W.Flow,W.limited(c,e,m,1n+S.rows(xs)),W.exec(c,e,m),GL.same(c,e,m,1n+S.rows(xs),{==})) : {R.finish(_) == SP.test(xs,ys,i,True{}) : W.Flow}
  %here : {R.finish(W.exec(c,e,m)) == SP.test(xs,ys,i,_) : W.Flow}
  SP.simulate(a,xs,ys,i,ls,m,length,sign)

def is_record(+ys: U.Rows(),+i: Nat) -> Bool:
  Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n)

def chosen(+d: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat) -> X.Reply:
  Bool.pick(X.Reply,Nat.is_lt(S.cell(S.row_at(ys,i),3n),S.rows(xs)),
    Bool.pick(X.Reply,U.candidate(xs,S.row_at(ys,i)),inspected(d,xs,ys,i,m),X.Flagged{False{},ys}),X.Failed{})

def asked(+d: Nat,+q: C.Kit,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,ys),+known: Known(a,xs,i,ls),
          +here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},+sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},eight: {is_record(ys,i) == True{} : Bool},ih: Below(d,child,a,xs,m)) ->
  Later(item(11n,q,child,xs),a,xs,ys,i,ls,m,Bool.pick(X.Reply,D.nonnegative(S.cell(S.row_at(ys,i),3n)),chosen(d,xs,ys,i,m),X.Flagged{False{},ys})):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +dd = S.cell(S.row_at(ys,i),3n)
  +s = Z.compare(dd,0n)
  +v = Nat.is_lt(dd,S.rows(xs))
  +o = D.root(S.row_at(xs,dd))
  +t = D.nonnegative(S.cell(S.row_at(ys,i),16n))
  +f = T.start(ls,ys,T.ask(i,p))
  +c = item(14n,q,child,xs)
  +r = Bool.pick(X.Reply,Cmp.is_ge(s),chosen(d,xs,ys,i,m),X.Flagged{False{},ys})
  +g = R.bind(SP.test(xs,ys,i,True{}),ls)
  N.then(before(),J.prefix(T.pair(1n)),item(13n,q,child,xs),T.start(ls,ys,W.EmptyStack{}),f,m,n,p,i,r,
    T.operands(a,xs,i,1n,ls,ys,m,n,is_own(a,xs,i,ls,known),is_key(a,xs,i,ls,known)),
    N.then(before(),J.prefix(roots()),c,f,g,m,n,p,i,r,
      E.call(a,xs,G.root_struct_type_index(),G.root_struct_type_body(),ys,i,ls,m,n,SP.test(xs,ys,i,True{}),
        predicate(a,xs,ys,i,W.shared(ls),m,length,H.smaller(a,ys,i,length,here),sign)),
      (%Equal.sym(Bool,is_record(ys,i),True{},eight) :
          N.Meets(before(),c,R.bind(SP.rule(ys,True{},Bool.and(_,Cmp.is_ge(s)),v,o),ls),m,n,p,i,r)
        screened(s,v,o,t,item(15n,q,child,xs),a,xs,ys,i,ls,m,inspected(d,xs,ys,i,m),known,
          declared(d,q,child,a,xs,ys,i,ls,m,same,length,known,here,ih)))))

def kinded(+b: Bool,+d: Nat,+q: C.Kit,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,ys),+known: Known(a,xs,i,ls),
           +here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},+sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},eight: {is_record(ys,i) == b : Bool},ih: Below(d,child,a,xs,m)) ->
  N.Meets(before(),item(11n,q,child,xs),T.leave(Bool.not(b),ls,ys),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(X.Reply,Bool.and(b,D.nonnegative(S.cell(S.row_at(ys,i),3n))),chosen(d,xs,ys,i,m),X.Flagged{False{},ys})):
  match b:
    case True{}: asked(d,q,child,a,xs,ys,i,ls,m,same,length,known,here,sign,eight,ih)
    case False{}: exits(item(11n,q,child,xs),a,xs,ys,i,ls,m,1n+S.rows(xs),known)

def searched(+d: Nat,+q: C.Kit,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),+length: K.Count(a,ys),+known: Known(a,xs,i,ls),
             +here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},+sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},ih: Below(d,child,a,xs,m)) ->
  N.Meets(before(),C.inner(q,child,turns(q,xs)),T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    U.choose(K.mode(m),xs,ys,i,+zs => +k => U.run(d,K.mode(m),xs,zs,k))):
  +r = U.choose(K.mode(m),xs,ys,i,+zs => +k => U.run(d,K.mode(m),xs,zs,k))
  N.then(before(),J.prefix(T.piece(0n,11n)),item(11n,q,child,xs),T.start(ls,ys,W.EmptyStack{}),T.leave(Bool.not(is_record(ys,i)),ls,ys),m,1n+S.rows(xs),R.owner(a,xs),i,r,
    T.kind(a,xs,ys,i,ls,m,1n+S.rows(xs),is_at(a,xs,i,ls,known)),
    kinded(is_record(ys,i),d,q,child,a,xs,ys,i,ls,m,same,length,known,here,sign,{==},ih))
