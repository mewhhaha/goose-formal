import Base
import ./CodeJoin.bend as O
import ./FlatScanBegin.bend as A
import ./FlatScanBudget.bend as U
import ./FlatScanDeclare.bend as T
import ./FlatScanEntry.bend as E
import ./FlatScanFields.bend as L
import ./FlatScanKind.bend as B
import ./FlatScanMemo.bend as M
import ./FlatScanMiss.bend as N
import ./FlatScanQuery.bend as V
import ./FlatScanStop.bend as C
import ./GuardClassify.bend as H
import ./GuardDeclare.bend as J
import ./GuardQualify.bend as G
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as P
import ./MemoFlagProbe.bend as Q
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeLive.bend as Z
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Target.bend as Y
import ./Wasm.bend as W

# Trap propagation is checked on the same path that the caller uses
# for a successful size result. A trap cannot become a negative answer.
def aborted(+f: W.Flow,+p: W.Slot,+i: Nat,trap: {F.path(f) == W.Trap{} : W.Flow}) ->
  {Z.look(W.leave(f)) == P.goal(p,i,X.Failed{}) : Z.View}:
  Z.use(W.leave(f),W.Trap{},Z.SizeStop{},F.leave(f,W.Trap{},trap),{==})

def failed(+query: W.Code,+scan: W.Code,+ls: W.Locals,+ys: K.Rows(),+m: Nat,+n: Nat,
           +r: D.Reply,call: {F.path(W.limited(query,R.start(ls,ys),m,n)) == G.grade(ls,r) : W.Flow},
           result: {r == D.Failed{} : D.Reply}) ->
  {F.path(W.limited(B.branch(query,scan),B.bit(ls,ys,True{}),m,n)) == W.Trap{} : W.Flow}:
  +h = W.limited(query,R.start(ls,ys),m,n)
  +t = B.drop(scan)
  +f = W.leave(h)
  %Equal.sym(W.Flow,F.path(W.limited(t,f,m,n)),F.path(W.limited(t,G.grade(ls,r),m,n)),
      F.exec_at(t,f,m,n,G.grade(ls,r),G.outcome(ls,r,h,call))) : {_ == W.Trap{} : W.Flow}
  %Equal.sym(D.Reply,r,D.Failed{},result) : {F.path(W.limited(t,G.grade(ls,_),m,n)) == W.Trap{} : W.Flow}
  {==}

def classified(+a: R.ABI,+xs: K.Rows(),+i: Nat,+m: Nat,+n: Nat,
               +body: W.Code,+query: W.Code,+scan: W.Code,
               guard: V.Guard(a,xs,body,query,scan),
               inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
               eight: {B.kind(R.initial(a),i) == True{} : Bool},
               result: {H.answer(xs,R.initial(a),i,m) == D.Failed{} : D.Reply}) ->
  N.Know(R.owner(a,xs),R.initial(a),i,m,n,body,X.Failed{}):
  +ls => +owner => +key => +base =>
    +ys = R.initial(a)
    +p = R.owner(a,xs)
    +l = N.reset(ls)
    +t = B.ready(p,l)
    aborted(W.limited(body,R.start(l,ys),m,n),p,i,
      V.select(a,xs,i,l,m,n,body,query,scan,W.Trap{},guard,owner,key,inside,eight,
        call => failed(query,scan,t,ys,m,n,H.answer(xs,ys,i,m),call,result)))

def lower(+a: R.ABI,+xs: K.Rows(),+id: Nat,+m: Nat,
          +code: W.Code,+query: W.Code,+scan: W.Code,
          path: N.Bound(a,xs,id,m,code,X.Failed{}),
          guard: V.Guard(a,xs,B.decision(code),query,scan),
          inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
          eight: {B.kind(R.initial(a),S.bits64(id)) == True{} : Bool},
          result: {H.answer(xs,R.initial(a),S.bits64(id),m) == D.Failed{} : D.Reply}) ->
  N.End(xs,code,M.start(a,xs,id),m,X.Failed{}):
  N.apply(a,xs,id,m,code,X.Failed{},path,
    (Unit{},classified(a,xs,S.bits64(id),m,1n+S.rows(xs),B.decision(code),query,scan,guard,inside,eight,result)))

def size(+a: R.ABI,+xs: K.Rows(),+id: Nat,+m: Nat,+child: W.Code,
         valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool},
         +inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
         cache: {Q.cached(6n,R.initial(a),S.bits64(id)) == None{} : Maybe<&2,D.Class>},
         eight: {B.kind(R.initial(a),S.bits64(id)) == True{} : Bool},
         result: {H.answer(xs,R.initial(a),S.bits64(id),m) == D.Failed{} : D.Reply}) ->
  N.End(xs,E.link(xs,R.initial(a),child),M.start(a,xs,id),m,X.Failed{}):
  +ys = R.initial(a)
  +code = E.link(xs,ys,child)
  lower(a,xs,id,m,code,B.size(code),B.fields(code),
    N.projected(a,xs,id,m,child,Y.code_second(),Y.code(),X.Failed{},{==},valid,inside,cache),
    (B.actual(xs,ys,child),V.shape(a,xs,child)),inside,eight,result)

# A class-one reply needs a valid declaration before the loop can
# be entered. Keep its tail abstract while selecting the failed load.
def halted(+body: W.Code,+scan: W.Code,+m: Nat,+n: Nat,+f: W.Flow,+ok: Bool,
           shape: {body == C.block(scan) : W.Code},invalid: {ok == False{} : Bool}) ->
  {F.path(W.limited(body,Bool.pick(W.Flow,ok,f,W.Trap{}),m,n)) == W.Trap{} : W.Flow}:
  %Equal.sym(Bool,ok,False{},invalid) :
    {F.path(W.limited(body,Bool.pick(W.Flow,_,f,W.Trap{}),m,n)) == W.Trap{} : W.Flow}
  %Equal.sym(W.Code,body,C.block(scan),shape) : {F.path(W.limited(_,W.Trap{},m,n)) == W.Trap{} : W.Flow}
  {==}

def absent(+a: R.ABI,+xs: K.Rows(),+zs: K.Rows(),+i: Nat,+m: Nat,+n: Nat,
           +body: W.Code,+loop: W.Code,+scan: W.Code,
           front: {body == O.emit(O.prefix(T.code()),loop) : W.Code},
           stop: {loop == C.block(scan) : W.Code},
           inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
           invalid: {Nat.is_lt(J.declaration(zs,i),S.rows(xs)) == False{} : Bool}) ->
  L.Outcome(a,xs,zs,i,m,n,body,X.Failed{}):
  +ls => +owner => +key => +base =>
    +p = R.owner(a,xs)
    +t = B.ready(p,N.reset(ls))
    +f = R.start(t,zs)
    +d = J.declaration(zs,i)
    +g = T.target(xs,zs,T.tables(p,t),d)
    +out = F.path(W.limited(loop,g,m,n))
    aborted(W.limited(body,f,m,n),p,i,Equal.trans(W.Flow,F.path(W.limited(body,f,m,n)),out,W.Trap{},
      A.following(body,loop,f,g,m,n,front,T.entered(a,xs,zs,i,t,m,n,owner,key,inside)),
      halted(loop,scan,m,n,R.start(A.ready(a,xs,zs,i,t),zs),Nat.is_lt(d,S.rows(xs)),stop,invalid)))

def missing(+a: R.ABI,+xs: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,
            +code: W.Code,+query: W.Code,+body: W.Code,+loop: W.Code,+scan: W.Code,
            path: N.Bound(a,xs,id,m,code,X.Failed{}),
            guard: V.Guard(a,xs,B.decision(code),query,body),
            front: {body == O.emit(O.prefix(T.code()),loop) : W.Code},
            stop: {loop == C.block(scan) : W.Code},
            +inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
            eight: {B.kind(R.initial(a),S.bits64(id)) == True{} : Bool},
            result: {H.answer(xs,R.initial(a),S.bits64(id),m) == D.Sized{D.Class1{},zs} : D.Reply},
            invalid: {Nat.is_lt(J.declaration(zs,S.bits64(id)),S.rows(xs)) == False{} : Bool}) ->
  N.End(xs,code,M.start(a,xs,id),m,X.Failed{}):
  L.compiled(a,xs,zs,id,m,code,query,body,X.Failed{},path,guard,inside,eight,result,
    absent(a,xs,zs,S.bits64(id),m,1n+S.rows(xs),body,loop,scan,front,stop,inside,invalid),Unit{})

def declaration(+a: R.ABI,+xs: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,+child: W.Code,
                valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool},
                +inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
                cache: {Q.cached(6n,R.initial(a),S.bits64(id)) == None{} : Maybe<&2,D.Class>},
                eight: {B.kind(R.initial(a),S.bits64(id)) == True{} : Bool},
                result: {H.answer(xs,R.initial(a),S.bits64(id),m) == D.Sized{D.Class1{},zs} : D.Reply},
                invalid: {Nat.is_lt(J.declaration(zs,S.bits64(id)),S.rows(xs)) == False{} : Bool}) ->
  N.End(xs,E.link(xs,R.initial(a),child),M.start(a,xs,id),m,X.Failed{}):
  +ys = R.initial(a)
  +code = E.link(xs,ys,child)
  missing(a,xs,zs,id,m,code,B.size(code),B.fields(code),A.loop(code),U.scan(code),
    N.projected(a,xs,id,m,child,Y.code_second(),Y.code(),X.Failed{},{==},valid,inside,cache),
    (B.actual(xs,ys,child),V.shape(a,xs,child)),A.shape(xs,ys,child),C.shape(xs,ys,child),
    inside,eight,result,invalid)
