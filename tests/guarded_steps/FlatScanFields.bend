import Base
import ./FlatScanKind.bend as B
import ./FlatScanMemo.bend as M
import ./FlatScanMiss.bend as N
import ./FlatScanQuery.bend as V
import ./GuardClassify.bend as H
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as P
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeLive.bend as L
import ./SizeReturn.bend as R
import ./TailRule.bend as Y
import ./Wasm.bend as W

# Keep the original program and ABI, but use the table returned by
# the classifier. Its size-cache writes can affect a later field.
def run(+a: R.ABI,+xs: Y.Rows(),zs: Y.Rows(),ls: W.Locals,m: Nat,n: Nat,scan: W.Code) -> W.Flow:
  +locals = B.ready(R.owner(a,xs),N.reset(ls))
  W.limited(scan,R.start(locals,zs),m,n)

def Outcome(+a: R.ABI,+xs: Y.Rows(),+zs: Y.Rows(),+i: Nat,+m: Nat,+n: Nat,+scan: W.Code,+r: X.Reply) -> Type:
  @+ls: W.Locals ->
  @+rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot} ->
  @+key: {W.get(ls,1n) == W.Long{i} : W.Slot} ->
  @+base: {W.shared(ls) == W.BaseLocals{} : W.Locals} ->
  {L.look(W.leave(run(a,xs,zs,ls,m,n,scan))) == P.goal(R.owner(a,xs),i,r) : L.View}

def leave(+f: W.Flow,+g: W.Flow,+v: L.View,
          selected: {F.path(f) == F.path(g) : W.Flow},end: {L.look(W.leave(g)) == v : L.View}) ->
  {L.look(W.leave(f)) == v : L.View}:
  +x = F.path(W.leave(f))
  +y = F.path(W.leave(F.path(g)))
  +z = F.path(W.leave(g))
  L.use(W.leave(f),W.leave(g),v,Equal.trans(W.Flow,x,y,z,F.leave(f,F.path(g),selected),
    Equal.sym(W.Flow,z,y,F.leaving(g))),end)

def decision(+a: R.ABI,+xs: Y.Rows(),+zs: Y.Rows(),+i: Nat,+m: Nat,+n: Nat,
             +body: W.Code,+query: W.Code,+scan: W.Code,+r: X.Reply,
             guard: V.Guard(a,xs,body,query,scan),
             inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
             eight: {B.kind(R.initial(a),i) == True{} : Bool},
             result: {H.answer(xs,R.initial(a),i,m) == D.Sized{D.Class1{},zs} : D.Reply},
             fields: Outcome(a,xs,zs,i,m,n,scan,r)) ->
  N.Know(R.owner(a,xs),R.initial(a),i,m,n,body,r):
  +ls => +rec => +key => +base =>
    +ys = R.initial(a)
    +l = N.reset(ls)
    +t = B.ready(R.owner(a,xs),l)
    +f = W.limited(body,R.start(l,ys),m,n)
    +g = run(a,xs,zs,ls,m,n,scan)
    leave(f,g,P.goal(R.owner(a,xs),i,r),
      V.select(a,xs,i,l,m,n,body,query,scan,F.path(g),guard,rec,key,inside,eight,
        call => V.enter(query,scan,t,ys,zs,m,n,H.answer(xs,ys,i,m),call,result)),
      fields(ls,rec,key,base))

# The remaining obligation is execution of the field code. This
# composition covers the real caller before it and the setter after it,
# including trap propagation and the final read of the result local.
def compiled(+a: R.ABI,+xs: Y.Rows(),+zs: Y.Rows(),+id: Nat,+m: Nat,
             +code: W.Code,+query: W.Code,+scan: W.Code,+r: X.Reply,
             path: N.Bound(a,xs,id,m,code,r),
             guard: V.Guard(a,xs,B.decision(code),query,scan),
             inside: {Nat.is_lt(S.bits64(id),S.rows(R.initial(a))) == True{} : Bool},
             eight: {B.kind(R.initial(a),S.bits64(id)) == True{} : Bool},
             result: {H.answer(xs,R.initial(a),S.bits64(id),m) == D.Sized{D.Class1{},zs} : D.Reply},
             fields: Outcome(a,xs,zs,S.bits64(id),m,1n+S.rows(xs),scan,r),length: P.length(a,r)) ->
  N.End(xs,code,M.start(a,xs,id),m,P.commit(6n,S.bits64(id),r)):
  N.apply(a,xs,id,m,code,r,path,
    (length,decision(a,xs,zs,S.bits64(id),m,1n+S.rows(xs),B.decision(code),query,scan,r,
      guard,inside,eight,result,fields)))
