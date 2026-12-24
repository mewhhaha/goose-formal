import Base
import ./GuardPublish.bend as Pub
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeProbe.bend as PP
import ./SizeReturn.bend as R
import ./TailBody.bend as B
import ./TailCall.bend as K
import ./TailCode.bend as C
import ./TailLink.bend as J
import ./TailRule.bend as U
import ./TailSearch.bend as F
import ./Target.bend as T
import ./Wasm.bend as W

# One level of the linked recursion runs the whole body.
def step(+top: Bool,+d: Nat,+q: C.Kit,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,same: K.Linked(a,xs,q),length: K.Count(a,ys),
         bare: {W.shared(ls) == W.BaseLocals{} : W.Locals},ih: F.Below(d,C.linked(d,S.rows(xs),q),a,xs,m)) ->
  {R.finish(W.limited(C.linked(1n+d,S.rows(xs),q),R.start(PP.params(top,R.owner(a,xs),i,ls),ys),m,1n+S.rows(xs))) ==
   Pub.end(U.run(1n+d,K.mode(m),xs,ys,i)) : W.Flow}:
  +child = C.linked(d,S.rows(xs),q)
  +n : Nat = 1n+S.rows(xs)
  +start = R.start(PP.params(top,R.owner(a,xs),i,ls),ys)
  +r = Pub.end(U.run(1n+d,K.mode(m),xs,ys,i))
  %Equal.sym(W.Code,C.linked(1n+d,S.rows(xs),q),C.whole(q,child,F.turns(q,xs)),C.relink(q,n,child)) :
    {R.finish(W.limited(_,start,m,n)) == r : W.Flow}
  B.whole(top,d,q,child,a,xs,ys,i,ls,m,same,length,bare,ih)

# Its nested calls run the level below.
def level(+d: Nat,+q: C.Kit,+a: R.ABI,+xs: U.Rows(),+m: Nat,+same: K.Linked(a,xs,q)) -> F.Below(d,C.linked(d,S.rows(xs),q),a,xs,m):
  match d:
    case 0n: +ys => +i => +ls => +bare => +length => {==}
    case 1n++d:
      +ys => +i => +ls => +bare => +length => step(False{},d,q,a,xs,ys,i,ls,m,same,length,bare,level(d,q,a,xs,m,same))

def outcome(+r: X.Reply,+xs: U.Rows(),ys: U.Rows()) -> {R.observe(Pub.end(r),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,rows}: {==}

def publish(+f: W.Flow,+r: X.Reply,+xs: U.Rows(),+ys: U.Rows(),ok: {R.finish(f) == Pub.end(r) : W.Flow}) ->
  {W.revision_result(f,5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{D.record(xs,ys)}
  Equal.trans(S.Value,W.revision_result(f,5n,input),R.observe(R.finish(f),5n,input),X.value(xs,r),R.result(f,5n,input),
    (%Equal.sym(W.Flow,R.finish(f),Pub.end(r),ok) : {R.observe(_,5n,input) == X.value(xs,r) : S.Value}
      outcome(r,xs,ys)))

# The linker, the recursion and the body meet here as variables, because
# comparing the linked programs themselves would unfold every search.
def coupled(+c: W.Code,+b: W.Code,+t: W.Code,+v: W.Immediate,+ids: List<&2,W.Immediate>,+ls: W.Locals,+m: Nat,+xs: U.Rows(),+ys: U.Rows(),+r: X.Reply,
            same: {W.layered(c,[v],ids,1n+S.rows(ys),1n+S.rows(xs)) == b : W.Code},
            linked: {W.descend(1n+S.rows(ys),1n+S.rows(xs),v,b) == t : W.Code},
            ok: {R.finish(W.limited(t,R.start(ls,ys),m,1n+S.rows(xs))) == Pub.end(r) : W.Flow}) ->
  {W.tail_query(c,ls,m,v,ids,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == X.value(xs,r) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +want = X.value(xs,r)
  %Equal.sym(W.Code,W.layered(c,[v],ids,1n+S.rows(ys),n),b,same) :
    {W.revision_result(W.limited(W.descend(1n+S.rows(ys),n,v,_),R.start(ls,ys),m,n),5n,S.Good{D.record(xs,ys)}) == want : S.Value}
  %Equal.sym(W.Code,W.descend(1n+S.rows(ys),n,v,b),t,linked) :
    {W.revision_result(W.limited(_,R.start(ls,ys),m,n),5n,S.Good{D.record(xs,ys)}) == want : S.Value}
  publish(W.limited(t,R.start(ls,ys),m,n),r,xs,ys,ok)

def descended(+d: Nat,+n: Nat,+q: C.Kit) -> {W.descend(d,1n+n,T.recursion(),C.fill(C.source(),q,W.End{})) == C.linked(d,n,q) : W.Code}:
  {==}

def linking(+d: Nat,+n: Nat) -> {W.layered(T.code(),[T.recursion()],T.queries(),d,1n+n) == C.fill(C.source(),J.kit(d,n),W.End{}) : W.Code}:
  J.linked(d,n)

# The key arrives as a word of 64 bits.
def entry(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat) ->
  {T.inputs(xs,ys,i,r,l,h,e,g) == PP.params(True{},R.owner(R.Header{r,l,h,e,g,ys},xs),S.bits64(i),W.BaseLocals{}) : W.Locals}:
  {==}

def closed(+q: C.Kit,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat,+c: W.Code,+v: W.Immediate,+ids: List<&2,W.Immediate>,+b: W.Code,+ls: W.Locals,
           +same: K.Linked(a,xs,q),length: K.Count(a,ys),
           entry: {ls == PP.params(True{},R.owner(a,xs),i,W.BaseLocals{}) : W.Locals},
           joined: {W.layered(c,[v],ids,1n+S.rows(ys),1n+S.rows(xs)) == b : W.Code},
           linked: {W.descend(1n+S.rows(ys),1n+S.rows(xs),v,b) == C.linked(1n+S.rows(ys),S.rows(xs),q) : W.Code}) ->
  {W.tail_query(c,ls,m,v,ids,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == U.result(K.mode(m),xs,ys,i) : S.Value}:
  +d = S.rows(ys)
  +t = C.linked(1n+d,S.rows(xs),q)
  +r = U.run(1n+d,K.mode(m),xs,ys,i)
  coupled(c,b,t,v,ids,ls,m,xs,ys,r,joined,linked,
    (%Equal.sym(W.Locals,ls,PP.params(True{},R.owner(a,xs),i,W.BaseLocals{}),entry) :
        {R.finish(W.limited(t,R.start(_,ys),m,1n+S.rows(xs))) == Pub.end(r) : W.Flow}
      step(True{},d,q,a,xs,ys,i,W.BaseLocals{},m,same,length,{==},level(d,q,a,xs,m,same))))

def compiled(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.tail_query(T.code(),T.inputs(xs,ys,i,r,l,h,e,g),m,T.recursion(),T.queries(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == U.result(K.mode(m),xs,ys,S.bits64(i)) : S.Value}:
  +a : R.ABI = R.Header{r,l,h,e,g,ys}
  +q = J.kit(1n+S.rows(ys),S.rows(xs))
  closed(q,a,xs,ys,S.bits64(i),m,T.code(),T.recursion(),T.queries(),C.fill(C.source(),q,W.End{}),T.inputs(xs,ys,i,r,l,h,e,g),
    {==},{==},entry(xs,ys,i,r,l,h,e,g),linking(1n+S.rows(ys),S.rows(xs)),descended(1n+S.rows(ys),S.rows(xs),q))
