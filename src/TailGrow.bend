import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./GuardPublish.bend as Pub
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as M
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeLive.bend as V
import ./SizeReturn.bend as R
import ./StageRule.bend as Y
import ./SizeProbe.bend as H
import ./StorageSlot.bend as L
import ./Target.bend as G
import ./TailCall.bend as K
import ./TailCode.bend as C
import ./TailCount.bend as Q
import ./TailFlow.bend as N
import ./TailReply.bend as P
import ./TailRule.bend as U
import ./TailSteps.bend as E
import ./TailTests.bend as T
import ./Wasm.bend as W

# What the locals hold once the type of the tail field is known: receiver,
# key, answer, row of the record and stored type. No caller frame is left.
type Regs is Data:
  Regs{own: W.Slot,key: W.Slot,flag: W.Slot,row: W.Slot,kind: W.Slot,base: W.Locals}

def regs(+ls: W.Locals) -> Regs:
  Regs{W.get(ls,0n),W.get(ls,1n),W.get(ls,3n),W.get(ls,5n),W.get(ls,12n),W.shared(ls)}

def Kept(+a: R.ABI,+xs: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals) -> Data:
  {regs(ls) == Regs{R.owner(a,xs),W.Long{i},W.Flag{False{}},T.row(R.owner(a,xs),i),W.Long{k},W.BaseLocals{}} : Regs}

def own(r: Regs) -> W.Slot:
  match r:
    case Regs{x,_,_,_,_,_}: x

def key(r: Regs) -> W.Slot:
  match r:
    case Regs{_,x,_,_,_,_}: x

def flag(r: Regs) -> W.Slot:
  match r:
    case Regs{_,_,x,_,_,_}: x

def at(r: Regs) -> W.Slot:
  match r:
    case Regs{_,_,_,x,_,_}: x

def kind(r: Regs) -> W.Slot:
  match r:
    case Regs{_,_,_,_,x,_}: x

def base(r: Regs) -> W.Locals:
  match r:
    case Regs{_,_,_,_,_,x}: x

def want(+a: R.ABI,+xs: U.Rows(),+i: Nat,+k: Nat) -> Regs:
  Regs{R.owner(a,xs),W.Long{i},W.Flag{False{}},T.row(R.owner(a,xs),i),W.Long{k},W.BaseLocals{}}

def is_own(+a: R.ABI,+xs: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,ok: Kept(a,xs,i,k,ls)) -> {W.get(ls,0n) == R.owner(a,xs) : W.Slot}:
  %ok : {W.get(ls,0n) == own(_) : W.Slot}
  {==}

def is_key(+a: R.ABI,+xs: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,ok: Kept(a,xs,i,k,ls)) -> {W.get(ls,1n) == W.Long{i} : W.Slot}:
  %ok : {W.get(ls,1n) == key(_) : W.Slot}
  {==}

def is_flag(+a: R.ABI,+xs: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,ok: Kept(a,xs,i,k,ls)) -> {W.get(ls,3n) == W.Flag{False{}} : W.Slot}:
  %ok : {W.get(ls,3n) == flag(_) : W.Slot}
  {==}

def is_at(+a: R.ABI,+xs: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,ok: Kept(a,xs,i,k,ls)) -> {W.get(ls,5n) == T.row(R.owner(a,xs),i) : W.Slot}:
  %ok : {W.get(ls,5n) == at(_) : W.Slot}
  {==}

def is_kind(+a: R.ABI,+xs: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,ok: Kept(a,xs,i,k,ls)) -> {W.get(ls,12n) == W.Long{k} : W.Slot}:
  %ok : {W.get(ls,12n) == kind(_) : W.Slot}
  {==}

def is_base(+a: R.ABI,+xs: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,ok: Kept(a,xs,i,k,ls)) -> {W.shared(ls) == W.BaseLocals{} : W.Locals}:
  %ok : {W.shared(ls) == base(_) : W.Locals}
  {==}

# From here to the end the code continues with one flag on the stack.
def Goes(-o: N.Outer,-t: W.Code,-b: Bool,-a: R.ABI,-xs: U.Rows(),-i: Nat,-k: Nat,-m: Nat,-n: Nat,-out: @+zs: U.Rows() -> X.Reply) -> Type:
  @+ws: W.Locals -> @+zs: U.Rows() -> @+kept: Kept(a,xs,i,k,ws) -> @+length: K.Count(a,zs) ->
    N.Meets(o,t,T.start(ws,zs,E.flag(b)),m,n,R.owner(a,xs),i,out(zs))

def item(+from: Nat,+k: C.Kit) -> W.Code:
  A.after(from,C.fill(C.search(),k,W.End{}))

def selves(+q: C.Kit,+t: W.Code) -> W.Code:
  A.take(1n,item(103n,q),t)

def modes(+q: C.Kit,+t: W.Code) -> W.Code:
  A.take(1n,item(102n,q),selves(q,t))

def kinds(+q: C.Kit,+t: W.Code) -> W.Code:
  A.take(4n,item(98n,q),modes(q,t))

def false() -> W.Code:
  W.Step{W.False32{},W.End{}}

def scan(+q: C.Kit) -> W.Code:
  W.Call{G.cc_self_run_index(),2n,C.run(q),W.Step{W.Eqz32{},W.End{}}}

# The guarded scan is entered without a caller frame.
def fresh(+a: R.ABI,+xs: U.Rows(),+q: C.Kit,+zs: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,+same: K.Linked(a,xs,q),
          bare: {W.shared(ls) == W.BaseLocals{} : W.Locals},+length: K.Count(a,zs)) ->
  {R.finish(W.limited(C.run(q),R.start(H.params(False{},R.owner(a,xs),j,W.shared(ls)),zs),m,1n+S.rows(xs))) == Pub.end(U.self(K.mode(m),xs,zs,j)) : W.Flow}:
  %Equal.sym(W.Locals,W.shared(ls),W.BaseLocals{},bare) :
    {R.finish(W.limited(C.run(q),R.start(H.params(False{},R.owner(a,xs),j,_),zs),m,1n+S.rows(xs))) == Pub.end(U.self(K.mode(m),xs,zs,j)) : W.Flow}
  P.run(a,xs,q,same,zs,j,m,length)

# A call of the guarded scan, then its negated answer.
def asked(+o: N.Outer,+q: C.Kit,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,
          -yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply,+same: K.Linked(a,xs,q),+kept: Kept(a,xs,i,k,ls),+length: K.Count(a,ys),
          one: Goes(o,t,True{},a,xs,i,k,m,1n+S.rows(xs),yes),two: Goes(o,t,False{},a,xs,i,k,m,1n+S.rows(xs),no)) ->
  N.Meets(N.Inside{t,o},J.emit(J.prefix(T.pair(12n)),scan(q)),T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    U.also(U.self(K.mode(m),xs,ys,k),no,yes)):
  +n : Nat = 1n+S.rows(xs)
  +p = R.owner(a,xs)
  +r = U.self(K.mode(m),xs,ys,k)
  +v = G.cc_self_run_index()
  +call : J.Prefix = J.prefix(W.Call{v,2n,C.run(q),W.End{}})
  +tail : W.Code = W.Step{W.Eqz32{},W.End{}}
  N.then(N.Inside{t,o},J.prefix(T.pair(12n)),scan(q),T.start(ls,ys,W.EmptyStack{}),T.start(ls,ys,T.ask(k,p)),m,n,p,i,U.also(r,no,yes),
    T.operands(a,xs,k,12n,ls,ys,m,n,is_own(a,xs,i,k,ls,kept),is_kind(a,xs,i,k,ls,kept)),
    N.then(N.Inside{t,o},call,tail,T.start(ls,ys,T.ask(k,p)),R.bind(Pub.end(r),ls),m,n,p,i,U.also(r,no,yes),
      E.call(a,xs,v,C.run(q),ys,k,ls,m,n,Pub.end(r),fresh(a,xs,q,ys,k,ls,m,same,is_base(a,xs,i,k,ls,kept),length)),
      E.split(a,N.Inside{t,o},tail,ls,r,no,yes,m,n,p,i,Q.self(S.rows(R.initial(a)),K.mode(m),xs,k)(ys,length),
        +zs => +length => two(ls,zs,kept,length),+zs => +length => one(ls,zs,kept,length))))

def scanned(+o: N.Outer,+q: C.Kit,+t: W.Code,+g: Bool,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,
            -yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply,+same: K.Linked(a,xs,q),+kept: Kept(a,xs,i,k,ls),+length: K.Count(a,ys),
            one: Goes(o,t,True{},a,xs,i,k,m,1n+S.rows(xs),yes),two: Goes(o,t,False{},a,xs,i,k,m,1n+S.rows(xs),no)) ->
  N.Meets(o,selves(q,t),T.start(ls,ys,E.flag(g)),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(X.Reply,g,U.also(U.self(K.mode(m),xs,ys,k),no,yes),no(ys))):
  match g:
    case True{}:
      E.fork(o,J.emit(J.prefix(T.pair(12n)),scan(q)),false(),t,True{},ls,ys,m,1n+S.rows(xs),R.owner(a,xs),i,U.also(U.self(K.mode(m),xs,ys,k),no,yes),
        asked(o,q,t,a,xs,ys,i,k,ls,m,yes,no,same,kept,length,one,two))
    case False{}:
      E.fork(o,J.emit(J.prefix(T.pair(12n)),scan(q)),false(),t,False{},ls,ys,m,1n+S.rows(xs),R.owner(a,xs),i,no(ys),two(ls,ys,kept,length))

def smaller(+a: R.ABI,+ys: U.Rows(),+k: Nat,length: K.Count(a,ys),ok: {Nat.is_lt(k,S.rows(R.initial(a))) == True{} : Bool}) -> {Nat.is_lt(k,S.rows(ys)) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(ys),S.rows(R.initial(a)),length) : {Nat.is_lt(k,_) == True{} : Bool}
  ok

# The type is a growing array when its kind and one of its two modes agree.
# Local 13 and local 6 hold the type table after each load.
def loaded(+site: Nat,+c: W.Code,+o: N.Outer,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+v: W.Slot,
           -r: X.Reply,+kept: Kept(a,xs,i,k,ls),+length: K.Count(a,ys),
           last: {F.path(W.limited(c,T.on_base(R.owner(a,xs),T.types_locals(R.owner(a,xs),ls),ys),m,n)) == T.cell(a,ys,T.types_locals(R.owner(a,xs),ls),k,v) : W.Flow},
           next: @+ok: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool} -> N.Meets(o,t,T.start(T.types_locals(R.owner(a,xs),ls),ys,W.Push{v,W.EmptyStack{}}),m,n,R.owner(a,xs),i,r)) ->
  N.Meets(o,J.emit(J.prefix(J.emit(J.prefix(A.take(17n,T.load(site),W.End{})),J.emit(J.prefix(T.tested(site)),c))),t),T.start(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,
    Bool.pick(X.Reply,Nat.is_lt(k,S.rows(ys)),r,X.Failed{})):
  +ws = T.types_locals(R.owner(a,xs),ls)
  +bad : X.Reply = X.Failed{}
  +whole = J.emit(J.prefix(A.take(17n,T.load(site),W.End{})),J.emit(J.prefix(T.tested(site)),c))
  +g = T.start(ws,ys,W.Push{v,W.EmptyStack{}})
  %Equal.sym(Nat,S.rows(ys),S.rows(R.initial(a)),length) :
    {N.finish(o,W.limited(J.emit(J.prefix(whole),t),T.start(ls,ys,W.EmptyStack{}),m,n),m,n) == M.goal(R.owner(a,xs),i,Bool.pick(X.Reply,Nat.is_lt(k,_),r,X.Failed{})) : V.View}
  N.then(o,J.prefix(whole),t,T.start(ls,ys,W.EmptyStack{}),L.bounded(Nat.cmp(k,S.rows(R.initial(a))),g),m,n,R.owner(a,xs),i,Bool.pick(X.Reply,Nat.is_lt(k,S.rows(R.initial(a))),r,X.Failed{}),
    (%Equal.sym(W.Code,J.emit(J.prefix(whole),W.End{}),whole,N.restored(whole)) :
        {F.path(W.limited(_,T.start(ls,ys,W.EmptyStack{}),m,n)) == L.bounded(Nat.cmp(k,S.rows(R.initial(a))),g) : W.Flow}
      T.fetched(site,c,a,xs,ys,k,ls,v,m,n,is_own(a,xs,i,k,ls,kept),is_kind(a,xs,i,k,ls,kept),last)),
    N.within(o,t,Nat.cmp(k,S.rows(R.initial(a))),g,m,n,R.owner(a,xs),i,r,+ok => next(smaller(a,ys,k,length,ok))))

def spread(+b: Bool,+c: Bool,+g: Bool,+ys: U.Rows(),+r: X.Reply,-yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply) ->
  {U.also(Bool.pick(X.Reply,b,Bool.pick(X.Reply,c,Bool.pick(X.Reply,g,U.flip(r),X.Flagged{False{},ys}),X.Failed{}),X.Flagged{False{},ys}),yes,no) ==
   Bool.pick(X.Reply,b,Bool.pick(X.Reply,c,Bool.pick(X.Reply,g,U.also(r,no,yes),no(ys)),X.Failed{}),no(ys)) : X.Reply}:
  match b c g r:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} False{} _: {==}
    case True{} True{} True{} X.Failed{}: {==}
    case True{} True{} True{} X.Flagged{True{},zs}: {==}
    case True{} True{} True{} X.Flagged{False{},zs}: {==}


# A test that is known to pass leaves only its first branch.
def passed(-o: N.Outer,-c: W.Code,-f: W.Flow,-m: Nat,-n: Nat,-p: W.Slot,-i: Nat,-r: X.Reply,+b: Bool,ok: {b == True{} : Bool},
           go: N.Meets(o,c,f,m,n,p,i,Bool.pick(X.Reply,b,r,X.Failed{}))) -> N.Meets(o,c,f,m,n,p,i,r):
  %ok : N.Meets(o,c,f,m,n,p,i,Bool.pick(X.Reply,_,r,X.Failed{}))
  go

def three(+k: Nat,ys: U.Rows()) -> Bool:
  Nat.is_eq(S.cell(S.row_at(ys,k),9n),3n)

def four(+k: Nat,ys: U.Rows()) -> Bool:
  Nat.is_eq(S.cell(S.row_at(ys,k),9n),4n)

def second(+o: N.Outer,+q: C.Kit,+t: W.Code,+x: Bool,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,
           -yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply,+same: K.Linked(a,xs,q),+kept: Kept(a,xs,i,k,ls),+length: K.Count(a,ys),
           ok: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool},
           one: Goes(o,t,True{},a,xs,i,k,m,1n+S.rows(xs),yes),two: Goes(o,t,False{},a,xs,i,k,m,1n+S.rows(xs),no)) ->
  N.Meets(N.Inside{selves(q,t),o},A.after(41n,T.modes()),T.start(ls,ys,E.flag(x)),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(X.Reply,Bool.or(x,four(k,ys)),U.also(U.self(K.mode(m),xs,ys,k),no,yes),no(ys))):
  match x:
    case True{}:
      E.fork(N.Inside{selves(q,t),o},T.arm(A.after(41n,T.modes())),T.others(),W.End{},True{},ls,ys,m,1n+S.rows(xs),R.owner(a,xs),i,
        U.also(U.self(K.mode(m),xs,ys,k),no,yes),scanned(o,q,t,True{},a,xs,ys,i,k,ls,m,yes,no,same,kept,length,one,two))
    case False{}:
      E.fork(N.Inside{selves(q,t),o},T.arm(A.after(41n,T.modes())),T.others(),W.End{},False{},ls,ys,m,1n+S.rows(xs),R.owner(a,xs),i,
        Bool.pick(X.Reply,four(k,ys),U.also(U.self(K.mode(m),xs,ys,k),no,yes),no(ys)),
        passed(N.Inside{W.End{},N.Inside{selves(q,t),o}},T.others(),T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
          Bool.pick(X.Reply,four(k,ys),U.also(U.self(K.mode(m),xs,ys,k),no,yes),no(ys)),Nat.is_lt(k,S.rows(ys)),ok,
          loaded(2n,A.after(25n,T.others()),N.Inside{W.End{},N.Inside{selves(q,t),o}},W.End{},a,xs,ys,i,k,ls,m,1n+S.rows(xs),W.Flag{four(k,ys)},
            Bool.pick(X.Reply,four(k,ys),U.also(U.self(K.mode(m),xs,ys,k),no,yes),no(ys)),kept,length,
            T.at_other(a,xs,ys,k,T.types_locals(R.owner(a,xs),ls),m,1n+S.rows(xs),is_kind(a,xs,i,k,ls,kept)),
            +ok => scanned(o,q,t,four(k,ys),a,xs,ys,i,k,T.types_locals(R.owner(a,xs),ls),m,yes,no,same,kept,length,one,two))))

def modal(+k: Nat,+ys: U.Rows()) -> Bool:
  Bool.or(three(k,ys),four(k,ys))

def first(+o: N.Outer,+q: C.Kit,+t: W.Code,+g: Bool,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,
          -yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply,+same: K.Linked(a,xs,q),+kept: Kept(a,xs,i,k,ls),+length: K.Count(a,ys),
          +ok: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool},
          one: Goes(o,t,True{},a,xs,i,k,m,1n+S.rows(xs),yes),two: Goes(o,t,False{},a,xs,i,k,m,1n+S.rows(xs),no)) ->
  N.Meets(o,modes(q,t),T.start(ls,ys,E.flag(g)),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(X.Reply,Bool.and(g,modal(k,ys)),U.also(U.self(K.mode(m),xs,ys,k),no,yes),no(ys))):
  match g:
    case False{}:
      E.fork(o,T.modes(),false(),selves(q,t),False{},ls,ys,m,1n+S.rows(xs),R.owner(a,xs),i,no(ys),
        scanned(o,q,t,False{},a,xs,ys,i,k,ls,m,yes,no,same,kept,length,one,two))
    case True{}:
      E.fork(o,T.modes(),false(),selves(q,t),True{},ls,ys,m,1n+S.rows(xs),R.owner(a,xs),i,
        Bool.pick(X.Reply,modal(k,ys),U.also(U.self(K.mode(m),xs,ys,k),no,yes),no(ys)),
        passed(N.Inside{selves(q,t),o},T.modes(),T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
          Bool.pick(X.Reply,modal(k,ys),U.also(U.self(K.mode(m),xs,ys,k),no,yes),no(ys)),Nat.is_lt(k,S.rows(ys)),ok,
          loaded(1n,A.take(16n,A.after(25n,T.modes()),W.End{}),N.Inside{selves(q,t),o},A.after(41n,T.modes()),a,xs,ys,i,k,ls,m,1n+S.rows(xs),W.Flag{three(k,ys)},
            Bool.pick(X.Reply,modal(k,ys),U.also(U.self(K.mode(m),xs,ys,k),no,yes),no(ys)),kept,length,
            T.at_mode(a,xs,ys,k,T.types_locals(R.owner(a,xs),ls),m,1n+S.rows(xs),is_kind(a,xs,i,k,ls,kept)),
            +ok => second(o,q,t,three(k,ys),a,xs,ys,i,k,T.types_locals(R.owner(a,xs),ls),m,yes,no,same,kept,length,ok,one,two))))

# A negative type names no row, so the first load is skipped.
def chosen(+o: N.Outer,+q: C.Kit,+t: W.Code,+b: Bool,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,
           -yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply,+same: K.Linked(a,xs,q),+kept: Kept(a,xs,i,k,ls),+length: K.Count(a,ys),
           one: Goes(o,t,True{},a,xs,i,k,m,1n+S.rows(xs),yes),two: Goes(o,t,False{},a,xs,i,k,m,1n+S.rows(xs),no)) ->
  N.Meets(o,W.If32{T.kinds(),false(),modes(q,t)},T.start(ls,ys,E.flag(b)),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(X.Reply,b,Bool.pick(X.Reply,Nat.is_lt(k,S.rows(ys)),
      Bool.pick(X.Reply,Y.growing(S.row_at(ys,k)),U.also(U.self(K.mode(m),xs,ys,k),no,yes),no(ys)),X.Failed{}),no(ys))):
  match b:
    case False{}:
      E.fork(o,T.kinds(),false(),modes(q,t),False{},ls,ys,m,1n+S.rows(xs),R.owner(a,xs),i,no(ys),
        E.fork(o,T.modes(),false(),selves(q,t),False{},ls,ys,m,1n+S.rows(xs),R.owner(a,xs),i,no(ys),
          scanned(o,q,t,False{},a,xs,ys,i,k,ls,m,yes,no,same,kept,length,one,two)))
    case True{}:
      E.fork(o,T.kinds(),false(),modes(q,t),True{},ls,ys,m,1n+S.rows(xs),R.owner(a,xs),i,
        Bool.pick(X.Reply,Nat.is_lt(k,S.rows(ys)),Bool.pick(X.Reply,Y.growing(S.row_at(ys,k)),U.also(U.self(K.mode(m),xs,ys,k),no,yes),no(ys)),X.Failed{}),
        loaded(0n,A.after(25n,T.kinds()),N.Inside{modes(q,t),o},W.End{},a,xs,ys,i,k,ls,m,1n+S.rows(xs),W.Flag{Nat.is_eq(S.cell(S.row_at(ys,k),0n),5n)},
          Bool.pick(X.Reply,Y.growing(S.row_at(ys,k)),U.also(U.self(K.mode(m),xs,ys,k),no,yes),no(ys)),kept,length,
          T.at_kind(a,xs,ys,k,T.types_locals(R.owner(a,xs),ls),m,1n+S.rows(xs),is_kind(a,xs,i,k,ls,kept)),
          +ok => first(o,q,t,Nat.is_eq(S.cell(S.row_at(ys,k),0n),5n),a,xs,ys,i,k,T.types_locals(R.owner(a,xs),ls),m,yes,no,same,kept,length,ok,one,two)))

def signed() -> W.Code:
  W.Step{W.Get{12n},W.Step{W.Const64{0n},W.Step{W.GeS64{},W.End{}}}}

def sign(+k: Nat,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,at: {W.get(ls,12n) == W.Long{k} : W.Slot}) ->
  {F.path(W.limited(signed(),T.start(ls,ys,W.EmptyStack{}),m,n)) == T.start(ls,ys,E.flag(D.nonnegative(k))) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,12n),W.Long{k},at) : {F.path(T.read(signed(),ls,ys,_,m,n)) == T.start(ls,ys,E.flag(D.nonnegative(k))) : W.Flow}
  {==}

def growing(+o: N.Outer,+q: C.Kit,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,+ls: W.Locals,+m: Nat,
            -yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply,+same: K.Linked(a,xs,q),+kept: Kept(a,xs,i,k,ls),+length: K.Count(a,ys),
            one: Goes(o,t,True{},a,xs,i,k,m,1n+S.rows(xs),yes),two: Goes(o,t,False{},a,xs,i,k,m,1n+S.rows(xs),no)) ->
  N.Meets(o,kinds(q,t),T.start(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,U.also(U.growing(K.mode(m),xs,ys,k),yes,no)):
  +g = Y.growing(S.row_at(ys,k))
  +c = Nat.is_lt(k,S.rows(ys))
  +b = D.nonnegative(k)
  +r = U.self(K.mode(m),xs,ys,k)
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  %Equal.sym(X.Reply,U.also(U.growing(K.mode(m),xs,ys,k),yes,no),
    Bool.pick(X.Reply,b,Bool.pick(X.Reply,c,Bool.pick(X.Reply,g,U.also(r,no,yes),no(ys)),X.Failed{}),no(ys)),spread(b,c,g,ys,r,yes,no)) :
    N.Meets(o,kinds(q,t),T.start(ls,ys,W.EmptyStack{}),m,n,p,i,_)
  N.then(o,J.prefix(signed()),W.If32{T.kinds(),false(),modes(q,t)},T.start(ls,ys,W.EmptyStack{}),T.start(ls,ys,E.flag(b)),m,n,p,i,
    Bool.pick(X.Reply,b,Bool.pick(X.Reply,c,Bool.pick(X.Reply,g,U.also(r,no,yes),no(ys)),X.Failed{}),no(ys)),
    sign(k,ls,ys,m,n,is_kind(a,xs,i,k,ls,kept)),
    chosen(o,q,t,b,a,xs,ys,i,k,ls,m,yes,no,same,kept,length,one,two))
