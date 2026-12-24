import Base
import ./ComponentRoot.bend as P
import ./FrameEnum.bend as E
import ./FrameHelper.bend as H
import ./FrameInduction.bend as I
import ./FrameLinked.bend as B
import ./FrameRule.bend as Q
import ./FrameText.bend as X
import ./FrameTurns.bend as T
import ./FrameWhole.bend as V
import ./RegionCache.bend as C
import ./RegionLoop.bend as RL
import ./Semantics.bend as S
import ./SizeProbe.bend as PP
import ./SizeReturn.bend as R
import ./TailCall.bend as K
import ./TailRule.bend as U
import ./Target.bend as G
import ./Wasm.bend as W

# The query below the checked function, at any depth.
def searched(+depth: Nat,+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+m: Nat,+same: E.Linked(a,xs,k)) ->
  T.Answers(B.linked(depth,S.rows(xs),k),a,xs,m,T.child(S.schedule(depth,1n+S.rows(xs)),m,xs)):
  +s = S.schedule(depth,1n+S.rows(xs))
  %B.descent(depth,S.rows(xs),k) : T.Answers(_,a,xs,m,T.child(s,m,xs))
  I.induction(s,I.Every{False{}},k,a,xs,m,same,I.schedule(depth,S.rows(xs)))

# The checked function is the helper of the pair, run from outside.
def ran(+depth: Nat,+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat,+same: E.Linked(a,xs,k),+length: K.Count(a,ys)) ->
  {R.finish(W.limited(X.helper(B.linked(depth,S.rows(xs),k)),R.start(PP.params(True{},R.owner(a,xs),i,W.BaseLocals{}),ys),m,1n+S.rows(xs))) ==
   RL.end(Q.component(ys,i,T.child(S.schedule(depth,1n+S.rows(xs)),m,xs)(ys,i))) : W.Flow}:
  +s = S.schedule(depth,1n+S.rows(xs))
  H.ran(B.linked(depth,S.rows(xs),k),a,xs,ys,i,PP.params(True{},R.owner(a,xs),i,W.BaseLocals{}),m,s,length,{==},{==},{==},
    I.counts(s,a,xs,m),searched(depth,k,a,xs,m,same))

# As in FrameWasm, the linked programs meet as variables.
def coupled(+c: W.Code,+q: W.Code,+b: W.Code,+h: W.Code,+t: W.Code,+u: W.Code,+v: W.Immediate,+w: W.Immediate,+ids: List<&2,W.Immediate>,
            +ls: W.Locals,+m: Nat,+xs: U.Rows(),+ys: U.Rows(),+r: C.Reply,
            query: {W.layered(q,[v],ids,1n+S.rows(ys),1n+S.rows(xs)) == b : W.Code},own: {W.layered(c,[v],ids,1n+S.rows(ys),1n+S.rows(xs)) == h : W.Code},
            linked: {W.descend_pair(1n+S.rows(ys),1n+S.rows(xs),v,w,h,b) == t : W.Code},
            outer: {W.relink(h,v,t,1n+S.rows(xs)) == u : W.Code},
            ok: {R.finish(W.limited(u,R.start(ls,ys),m,1n+S.rows(xs))) == RL.end(r) : W.Flow}) ->
  {W.enter_pair(c,ls,m,v,w,q,c,ids,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == C.value(xs,r) : S.Value}:
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +want = C.value(xs,r)
  +input : S.Value = S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))
  %Equal.sym(W.Code,W.layered(q,[v],ids,d,n),b,query) :
    {W.revision_result(W.limited(W.relink(W.layered(c,[v],ids,d,n),v,W.descend_pair(d,n,v,w,W.layered(c,[v],ids,d,n),_),n),R.start(ls,ys),m,n),5n,input) == want : S.Value}
  %Equal.sym(W.Code,W.layered(c,[v],ids,d,n),h,own) :
    {W.revision_result(W.limited(W.relink(_,v,W.descend_pair(d,n,v,w,_,b),n),R.start(ls,ys),m,n),5n,input) == want : S.Value}
  %Equal.sym(W.Code,W.descend_pair(d,n,v,w,h,b),t,linked) :
    {W.revision_result(W.limited(W.relink(h,v,_,n),R.start(ls,ys),m,n),5n,input) == want : S.Value}
  %Equal.sym(W.Code,W.relink(h,v,t,n),u,outer) :
    {W.revision_result(W.limited(_,R.start(ls,ys),m,n),5n,input) == want : S.Value}
  V.publish(W.limited(u,R.start(ls,ys),m,n),r,xs,ys,ok)

def opened(+d: Nat,+n: Nat) -> {W.layered(G.cc_frame_size_body(),[G.cc_frame_size_index()],G.queries(),d,1n+n) == B.open(B.kit(d,n)) : W.Code}:
  B.opened(d,n)

def helped(+d: Nat,+n: Nat) -> {W.layered(G.code(),[G.cc_frame_size_index()],G.queries(),d,1n+n) == B.help(B.kit(d,n)) : W.Code}:
  B.helped(d,n)

def descended(+d: Nat,+n: Nat,+k: B.Kit) ->
  {W.descend_pair(d,1n+n,G.cc_frame_size_index(),G.helper(),B.help(k),B.open(k)) == B.linked(d,n,k) : W.Code}:
  {==}

def outer(+k: B.Kit,+t: W.Code,+n: Nat) -> {W.relink(B.help(k),G.cc_frame_size_index(),t,n) == X.helper(t) : W.Code}:
  {==}

def closed(+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat,+c: W.Code,+q: W.Code,+v: W.Immediate,+w: W.Immediate,+ids: List<&2,W.Immediate>,
           +b: W.Code,+h: W.Code,+ls: W.Locals,+same: E.Linked(a,xs,k),length: K.Count(a,ys),
           entry: {ls == PP.params(True{},R.owner(a,xs),i,W.BaseLocals{}) : W.Locals},
           query: {W.layered(q,[v],ids,1n+S.rows(ys),1n+S.rows(xs)) == b : W.Code},
           own: {W.layered(c,[v],ids,1n+S.rows(ys),1n+S.rows(xs)) == h : W.Code},
           down: {W.descend_pair(1n+S.rows(ys),1n+S.rows(xs),v,w,h,b) == B.linked(1n+S.rows(ys),S.rows(xs),k) : W.Code},
           out: {W.relink(h,v,B.linked(1n+S.rows(ys),S.rows(xs),k),1n+S.rows(xs)) == X.helper(B.linked(1n+S.rows(ys),S.rows(xs),k)) : W.Code}) ->
  {W.enter_pair(c,ls,m,v,w,q,c,ids,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == P.result(K.mode(m),xs,ys,i) : S.Value}:
  +d : Nat = 1n+S.rows(ys)
  +t = B.linked(d,S.rows(xs),k)
  +r = Q.component(ys,i,T.child(S.schedule(d,1n+S.rows(xs)),m,xs)(ys,i))
  coupled(c,q,b,h,t,X.helper(t),v,w,ids,ls,m,xs,ys,r,query,own,down,out,
    (%Equal.sym(W.Locals,ls,PP.params(True{},R.owner(a,xs),i,W.BaseLocals{}),entry) :
        {R.finish(W.limited(X.helper(t),R.start(_,ys),m,1n+S.rows(xs))) == RL.end(r) : W.Flow}
      ran(d,k,a,xs,ys,i,m,same,length)))

def compiled(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.enter_pair(G.code(),G.inputs(xs,ys,i,r,l,h,e,g),m,G.cc_frame_size_index(),G.helper(),G.cc_frame_size_body(),G.code(),G.queries(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == P.result(K.mode(m),xs,ys,S.bits64(i)) : S.Value}:
  +a : R.ABI = R.Header{r,l,h,e,g,ys}
  +d : Nat = 1n+S.rows(ys)
  +n = S.rows(xs)
  +k = B.kit(d,n)
  closed(k,a,xs,ys,S.bits64(i),m,G.code(),G.cc_frame_size_body(),G.cc_frame_size_index(),G.helper(),G.queries(),B.open(k),B.help(k),G.inputs(xs,ys,i,r,l,h,e,g),
    {==},{==},V.entry(xs,ys,i,r,l,h,e,g),opened(d,n),helped(d,n),descended(d,n,k),outer(k,B.linked(d,n,k),1n+n))
