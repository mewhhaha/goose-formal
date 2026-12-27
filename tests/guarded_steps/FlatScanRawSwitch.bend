import Base
import ./CodeSplit.bend as A
import ./FlatScanPath.bend as P
import ./FlatScanRawIndex.bend as I
import ./FlatScanRawKind.bend as Y
import ./FlatScanRawMove.bend as J
import ./FlatScanRawPrefix.bend as B
import ./FlatScanRawRoute.bend as G
import ./FlatScanRawSplit.bend as L
import ./FlatScanRule.bend as Z
import ./FlatScanTarget.bend as Q
import ./FlatScanVisit.bend as V
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def back(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+j: Nat) -> W.Flow:
  +st = R.state(ys)
  Bool.pick(W.Flow,D.active(P.row(xs,j)),W.Jump{0n,I.row(a,xs,ls,j),st},W.Jump{0n,J.moved(a,xs,ls,j),st})

def reply(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+j: Nat,ref: W.Flow) -> W.Flow:
  G.pick(V.enter(xs,ys,j),W.Jump{1n,ls,R.state(ys)},back(a,xs,ys,ls,j),Y.stop(I.row(a,xs,ls,j),ys),ref)

def conditional(+c: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+j: Nat,+m: Nat,+n: Nat,
                +ref: W.Flow,chosen: {L.run(B.decision(c),R.start(I.row(a,xs,ls,j),ys),m,n) ==
                  Y.choose(S.row_at(ys,I.key(xs,j)),W.Jump{0n,I.row(a,xs,ls,j),R.state(ys)},
                    Y.stop(I.row(a,xs,ls,j),ys),ref) : W.Flow}) ->
  {B.selected(c,a,xs,ys,ls,j,m,n) == reply(a,xs,ys,ls,j,ref) : W.Flow}:
  +at = Nat.is_lt(S.link(True{},j),S.rows(xs))
  +on = D.active(P.row(xs,j))
  +k = I.key(xs,j)
  +inside = Nat.is_lt(k,S.rows(ys))
  +t = S.row_at(ys,k)
  +r = I.row(a,xs,ls,j)
  +end : W.Flow = W.Jump{1n,ls,R.state(ys)}
  +next : W.Flow = W.Jump{0n,r,R.state(ys)}
  +pad : W.Flow = W.Jump{0n,J.moved(a,xs,ls,j),R.state(ys)}
  +stop = Y.stop(r,ys)
  +out = reply(a,xs,ys,ls,j,ref)
  +direct = L.run(B.decision(c),R.start(r,ys),m,n)
  +route = G.pick(Z.kind(t),end,next,stop,ref)
  %Equal.sym(W.Flow,direct,route,Equal.trans(W.Flow,direct,Y.choose(t,next,stop,ref),route,
    chosen,G.choose(t,end,next,stop,ref))) :
    {Bool.pick(W.Flow,at,Bool.pick(W.Flow,on,Bool.pick(W.Flow,inside,_,W.Trap{}),pad),W.Trap{}) == out : W.Flow}
  G.select(at,on,inside,Z.kind(t),end,next,pad,stop,ref)

def active(+c: W.Code,a: R.ABI,+xs: K.Rows(),ys: K.Rows(),ls: W.Locals,j: Nat,m: Nat,n: Nat) -> W.Flow:
  Y.active(c,I.row(a,xs,ls,j),ys,m,n)

def execute(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
            +ls: W.Locals,+j: Nat,+m: Nat,+n: Nat,
            owner: {W.get(ls,0n) == P.owner(a,xs) : W.Slot},
            cur: {W.get(ls,5n) == W.Full32{j} : W.Slot},
            +alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot},
            same: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {L.run(A.after(4n,Q.ops(im,fx,wd,fr)),R.start(ls,ys),m,n) ==
   reply(a,xs,ys,ls,j,active(Q.ops(im,fx,wd,fr),a,xs,ys,ls,j,m,n)) : W.Flow}:
  +c = Q.ops(im,fx,wd,fr)
  +body = A.after(4n,c)
  +go = active(c,a,xs,ys,ls,j,m,n)
  Equal.trans(W.Flow,L.run(body,R.start(ls,ys),m,n),B.selected(body,a,xs,ys,ls,j,m,n),reply(a,xs,ys,ls,j,go),
    B.execute(body,a,xs,ys,ls,j,m,n,same,B.proved(im,fx,wd,fr,a,xs,ys,ls,j,m,n,owner,cur,alias)),
    conditional(body,a,xs,ys,ls,j,m,n,go,Y.seen(im,fx,wd,fr,a,xs,ys,ls,m,n,j,alias)))
