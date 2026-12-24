import Base
import ./FrameEnum.bend as E
import ./FrameLinked.bend as B
import ./FrameRule.bend as Q
import ./FrameWhole.bend as V
import ./RegionCache.bend as C
import ./RegionLoop.bend as RL
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeProbe.bend as PP
import ./SizeReturn.bend as R
import ./TailCall.bend as K
import ./TailRule.bend as U
import ./Target.bend as G
import ./Wasm.bend as W

# The linker, the recursion and both bodies meet here as variables,
# because comparing the linked programs themselves would unfold every search.
def coupled(+c: W.Code,+o: W.Code,+b: W.Code,+h: W.Code,+t: W.Code,+v: W.Immediate,+w: W.Immediate,+ids: List<&2,W.Immediate>,+ls: W.Locals,+m: Nat,+xs: U.Rows(),+ys: U.Rows(),+r: C.Reply,
            same: {W.layered(c,[v],ids,1n+S.rows(ys),1n+S.rows(xs)) == b : W.Code},other: {W.layered(o,[v],ids,1n+S.rows(ys),1n+S.rows(xs)) == h : W.Code},
            linked: {W.descend_pair(1n+S.rows(ys),1n+S.rows(xs),v,w,h,b) == t : W.Code},
            ok: {R.finish(W.limited(t,R.start(ls,ys),m,1n+S.rows(xs))) == RL.end(r) : W.Flow}) ->
  {W.pair_query(c,ls,m,v,w,o,ids,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == C.value(xs,r) : S.Value}:
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +want = C.value(xs,r)
  +input : S.Value = S.Good{D.record(xs,ys)}
  %Equal.sym(W.Code,W.layered(c,[v],ids,d,n),b,same) :
    {W.revision_result(W.limited(W.descend_pair(d,n,v,w,W.layered(o,[v],ids,d,n),_),R.start(ls,ys),m,n),5n,input) == want : S.Value}
  %Equal.sym(W.Code,W.layered(o,[v],ids,d,n),h,other) :
    {W.revision_result(W.limited(W.descend_pair(d,n,v,w,_,b),R.start(ls,ys),m,n),5n,input) == want : S.Value}
  %Equal.sym(W.Code,W.descend_pair(d,n,v,w,h,b),t,linked) :
    {W.revision_result(W.limited(_,R.start(ls,ys),m,n),5n,input) == want : S.Value}
  V.publish(W.limited(t,R.start(ls,ys),m,n),r,xs,ys,ok)

def descended(+d: Nat,+n: Nat,+k: B.Kit) -> {W.descend_pair(d,1n+n,G.recursion(),G.helper(),B.help(k),B.open(k)) == B.linked(d,n,k) : W.Code}:
  {==}

def linking(+d: Nat,+n: Nat) -> {W.layered(G.code(),[G.recursion()],G.queries(),d,1n+n) == B.open(B.kit(d,n)) : W.Code}:
  B.opened(d,n)

def helping(+d: Nat,+n: Nat) -> {W.layered(G.callee2817(),[G.recursion()],G.queries(),d,1n+n) == B.help(B.kit(d,n)) : W.Code}:
  B.helped(d,n)

def closed(+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat,+c: W.Code,+o: W.Code,+v: W.Immediate,+w: W.Immediate,+ids: List<&2,W.Immediate>,+b: W.Code,+h: W.Code,+ls: W.Locals,
           +same: E.Linked(a,xs,k),length: K.Count(a,ys),
           entry: {ls == PP.params(True{},R.owner(a,xs),i,W.BaseLocals{}) : W.Locals},
           joined: {W.layered(c,[v],ids,1n+S.rows(ys),1n+S.rows(xs)) == b : W.Code},
           helped: {W.layered(o,[v],ids,1n+S.rows(ys),1n+S.rows(xs)) == h : W.Code},
           down: {W.descend_pair(1n+S.rows(ys),1n+S.rows(xs),v,w,h,b) == B.linked(1n+S.rows(ys),S.rows(xs),k) : W.Code}) ->
  {W.pair_query(c,ls,m,v,w,o,ids,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == Q.result(K.mode(m),xs,ys,i) : S.Value}:
  +d : Nat = 1n+S.rows(ys)
  +t = B.linked(d,S.rows(xs),k)
  +r = Q.run(S.schedule(d,1n+S.rows(xs)),K.mode(m),Q.Owner{},xs,ys,D.At{i},0n)
  coupled(c,o,b,h,t,v,w,ids,ls,m,xs,ys,r,joined,helped,down,
    (%Equal.sym(W.Locals,ls,PP.params(True{},R.owner(a,xs),i,W.BaseLocals{}),entry) :
        {R.finish(W.limited(t,R.start(_,ys),m,1n+S.rows(xs))) == RL.end(r) : W.Flow}
      V.linked(d,k,a,xs,ys,i,m,same,length)))

def compiled(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.pair_query(G.code(),G.inputs(xs,ys,i,r,l,h,e,g),m,G.recursion(),G.helper(),G.callee2817(),G.queries(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == Q.result(K.mode(m),xs,ys,S.bits64(i)) : S.Value}:
  +a : R.ABI = R.Header{r,l,h,e,g,ys}
  +d : Nat = 1n+S.rows(ys)
  +n = S.rows(xs)
  +k = B.kit(d,n)
  closed(k,a,xs,ys,S.bits64(i),m,G.code(),G.callee2817(),G.recursion(),G.helper(),G.queries(),B.open(k),B.help(k),G.inputs(xs,ys,i,r,l,h,e,g),
    {==},{==},V.entry(xs,ys,i,r,l,h,e,g),linking(d,n),helping(d,n),descended(d,n,k))
