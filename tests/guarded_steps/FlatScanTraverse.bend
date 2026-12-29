import Base
import ./CodeJoin.bend as CJ
import ./CodeSplit.bend as A
import ./FlatScanArmCount.bend as J
import ./FlatScanBegin.bend as B
import ./FlatScanBudget.bend as L
import ./FlatScanDeclare.bend as HJ
import ./FlatScanEntry.bend as E
import ./FlatScanFields.bend as F
import ./FlatScanKind.bend as K
import ./FlatScanMemo.bend as MM
import ./FlatScanMiss.bend as M
import ./FlatScanOuter.bend as O
import ./FlatScanQuery.bend as V
import ./FlatScanReach.bend as P
import ./FlatScanRestarted.bend as D
import ./FlatScanRule.bend as Z
import ./FlatScanStable.bend as T
import ./FlatScanStop.bend as U
import ./GuardClassify.bend as H
import ./GuardDeclare.bend as G
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as N
import ./MemoFlagProbe.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as C
import ./SizeReturn.bend as R
import ./TailRule.bend as Y
import ./Target.bend as UQ
import ./Wasm.bend as W

def first(xs: Y.Rows(),zs: Y.Rows(),i: Nat) -> Nat:
  G.first(xs,G.declaration(zs,i))

def action(mode: Y.Mode,+xs: Y.Rows(),+zs: Y.Rows(),i: Nat) -> Z.Action:
  Z.walk(1n+S.rows(xs),mode,xs,zs,first(xs,zs,i),False{})

# Only a reached, nonnegative field demands the proof of its suffix.
# The code uses the original table lengths to schedule its calls.
def Pending(+a: R.ABI,+xs: Y.Rows(),+zs: Y.Rows(),+i: Nat,+m: Nat,+child: W.Code,mode: Y.Mode) -> Type:
  +n : Nat = 1n+S.rows(xs)
  +tail = A.after(4n,O.ops(xs,R.initial(a),UQ.code(),UQ.target2816(),UQ.queries(),child))
  P.Pending(n,tail,mode,R.owner(a,xs),xs,i,m,n,zs,first(xs,zs,i),False{})

def live(+a: R.ABI,+xs: Y.Rows(),+zs: Y.Rows(),+i: Nat,+ls: W.Locals,
         owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
         key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         base: {W.shared(ls) == W.BaseLocals{} : W.Locals}) ->
  D.Live(B.ready(a,xs,zs,i,K.ready(R.owner(a,xs),M.reset(ls))),R.owner(a,xs),i,first(xs,zs,i),False{},True{}):
  (owner,key,{==},{==},{==},{==},base)

# A successful declaration load starts the budgeted loop with
# both flags freshly initialized. Connect the selected visit to the
# post-loop result even for a trap or an exhausted restart budget.
def fields(+a: R.ABI,+xs: Y.Rows(),+zs: Y.Rows(),+i: Nat,+m: Nat,+mode: Y.Mode,
           +body: W.Code,+loop: W.Code,+scan: W.Code,+ops: W.Code,
           front: {body == CJ.emit(CJ.prefix(HJ.code()),loop) : W.Code},
           stop: {loop == U.block(scan) : W.Code},
           bound: {scan == W.restarts(1n+S.rows(xs),ops) : W.Code},
           head: {A.take(5n,ops,W.End{}) == O.gate(W.End{}) : W.Code},
           inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
           actual: {Nat.is_lt(G.declaration(zs,i),S.rows(xs)) == True{} : Bool},
           reached: P.Pending(1n+S.rows(xs),A.after(4n,ops),mode,R.owner(a,xs),xs,i,m,1n+S.rows(xs),
                              zs,first(xs,zs,i),False{})) ->
  F.Outcome(a,xs,zs,i,m,1n+S.rows(xs),body,T.answer(action(mode,xs,zs,i))):
  +ls => +owner => +key => +base =>
    +p = R.owner(a,xs)
    +n : Nat = 1n+S.rows(xs)
    +t = K.ready(p,M.reset(ls))
    +l = B.ready(a,xs,zs,i,t)
    +f = F.run(a,xs,zs,ls,m,n,body)
    +g = W.limited(loop,R.start(l,zs),m,n)
    +out = N.goal(p,i,T.answer(action(mode,xs,zs,i)))
    F.leave(f,g,out,B.start(a,xs,zs,i,t,m,n,body,loop,front,owner,key,inside,actual),
      U.run(m,n,p,i,action(mode,xs,zs,i),l,zs,loop,scan,stop,
        P.execute(n,ops,mode,p,xs,i,m,n,zs,first(xs,zs,i),False{},l,scan,bound,head,
          live(a,xs,zs,i,ls,owner,key,base),reached)))

def count(+a: R.ABI,+zs: Y.Rows(),+r: Z.Action,
          len: {S.rows(zs) == S.rows(R.initial(a)) : Nat},kept: J.Kept(S.rows(zs),r)) ->
  N.length(a,T.answer(r)):
  match r:
    case Z.Fault{}: Unit{}
    case Z.More{j,b,ys}: Unit{}
    case Z.Finished{j,b,ok,+ys}: Equal.trans(Nat,S.rows(ys),S.rows(zs),S.rows(R.initial(a)),kept,len)

def commit(+i: Nat,+r: Z.Action) ->
  {N.commit(6n,i,T.answer(r)) == Z.finish(i,r) : X.Reply}:
  match r:
    case Z.Fault{}: {==}
    case Z.More{j,b,ys}: {==}
    case Z.Finished{j,+b,+ok,+ys}: M.write(ys,i,Bool.and(ok,b))

def lower(+a: R.ABI,+xs: Y.Rows(),+zs: Y.Rows(),+id: Nat,+m: Nat,+mode: Y.Mode,
          +code: W.Code,+query: W.Code,+body: W.Code,+loop: W.Code,+scan: W.Code,+ops: W.Code,
          path: M.Bound(a,xs,id,m,code,T.answer(action(mode,xs,zs,S.bits64(id)))),
          guard: V.Guard(a,xs,K.decision(code),query,body),
          front: {body == CJ.emit(CJ.prefix(HJ.code()),loop) : W.Code},
          stop: {loop == U.block(scan) : W.Code},
          bound: {scan == W.restarts(1n+S.rows(xs),ops) : W.Code},
          head: {A.take(5n,ops,W.End{}) == O.gate(W.End{}) : W.Code},
          +inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
          eight: {K.kind(R.initial(a),S.bits64(id)) == True{} : Bool},
          +result: {H.answer(xs,R.initial(a),S.bits64(id),m) == C.Sized{C.Class1{},zs} : C.Reply},
          actual: {Nat.is_lt(G.declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool},
          reached: P.Pending(1n+S.rows(xs),A.after(4n,ops),mode,R.owner(a,xs),xs,S.bits64(id),m,1n+S.rows(xs),
                             zs,first(xs,zs,S.bits64(id)),False{})) ->
  M.End(xs,code,MM.start(a,xs,id),m,Z.finish(S.bits64(id),action(mode,xs,zs,S.bits64(id)))):
  +i = S.bits64(id)
  +r = action(mode,xs,zs,i)
  +len = V.length(xs,R.initial(a),zs,i,m,C.Class1{},result)
  +kept = J.walk(1n+S.rows(xs),mode,xs)(zs,first(xs,zs,i),False{})
  %commit(i,r) : M.End(xs,code,MM.start(a,xs,id),m,_)
  F.compiled(a,xs,zs,id,m,code,query,body,T.answer(r),path,guard,inside,eight,result,
    fields(a,xs,zs,i,m,mode,body,loop,scan,ops,front,stop,bound,head,inside,actual,reached),
    count(a,zs,r,len,kept))

def execute(+a: R.ABI,+xs: Y.Rows(),+zs: Y.Rows(),+id: Nat,+m: Nat,+child: W.Code,+mode: Y.Mode,
            valid: {X.outside(S.bits64(id),R.initial(a)) == False{} : Bool},
            +inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
            cache: {Q.cached(6n,R.initial(a),S.bits64(id)) == None{} : Maybe<&2,C.Class>},
            eight: {K.kind(R.initial(a),S.bits64(id)) == True{} : Bool},
            +result: {H.answer(xs,R.initial(a),S.bits64(id),m) == C.Sized{C.Class1{},zs} : C.Reply},
            actual: {Nat.is_lt(G.declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool},
            reached: Pending(a,xs,zs,S.bits64(id),m,child,mode)) ->
  M.End(xs,E.link(xs,R.initial(a),child),MM.start(a,xs,id),m,Z.finish(S.bits64(id),action(mode,xs,zs,S.bits64(id)))):
  +ys = R.initial(a)
  +code = E.link(xs,ys,child)
  +ops = O.ops(xs,ys,UQ.code(),UQ.target2816(),UQ.queries(),child)
  +r = T.answer(action(mode,xs,zs,S.bits64(id)))
  lower(a,xs,zs,id,m,mode,code,K.size(code),K.fields(code),B.loop(code),L.scan(code),ops,
    M.projected(a,xs,id,m,child,UQ.code_second(),UQ.code(),r,{==},valid,inside,cache),
    (K.actual(xs,ys,child),V.shape(a,xs,child)),B.shape(xs,ys,child),U.shape(xs,ys,child),
    L.actual(xs,ys,child),{==},inside,eight,result,actual,reached)
