import Base
import ./GuardPublish.bend as Pub
import ./Semantics.bend as S
import ./SizeProbe.bend as PP
import ./SizeReturn.bend as R
import ./TailBody.bend as B
import ./TailCall.bend as K
import ./TailCode.bend as C
import ./TailRule.bend as U
import ./TailSearch.bend as F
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
