import Base
import ./CodeJoin.bend as J
import ./GuardPublish.bend as Pub
import ./ImageTypeRule.bend as X
import ./RelativeProbe.bend as LP
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeProbe.bend as P
import ./SizeReturn.bend as R
import ./MemoFlag.bend as M
import ./SizeLive.bend as L
import ./TailCall.bend as K
import ./TailCount.bend as Q
import ./TailFlow.bend as N
import ./TailRule.bend as U
import ./TailTests.bend as T
import ./Wasm.bend as W

# One lemma for each way in which the search moves between its blocks.
def flag(b: Bool) -> W.Stack:
  W.Push{W.Flag{b},W.EmptyStack{}}

def enter(+o: N.Outer,+b: W.Code,+t: W.Code,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: X.Reply,
          ok: N.Meets(N.Inside{t,o},b,T.start(ls,ys,W.EmptyStack{}),m,n,p,i,r)) ->
  N.Meets(o,W.Block{b,t},T.start(ls,ys,W.EmptyStack{}),m,n,p,i,r):
  ok

def out(+o: N.Outer,+t: W.Code,+c: W.Code,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: X.Reply,
        ok: N.Meets(o,t,T.start(ls,ys,W.EmptyStack{}),m,n,p,i,r)) ->
  N.Meets(N.Inside{t,o},c,W.Jump{0n,ls,R.state(ys)},m,n,p,i,r):
  %J.jump_at(c,m,0n,ls,R.state(ys),n) : {N.finish(N.Inside{t,o},_,m,n) == M.goal(p,i,r) : L.View}
  ok

def up(+o: N.Outer,+t: W.Code,+c: W.Code,+d: Nat,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: X.Reply,
       ok: N.Meets(o,t,W.Jump{d,ls,R.state(ys)},m,n,p,i,r)) ->
  N.Meets(N.Inside{t,o},c,W.Jump{1n+d,ls,R.state(ys)},m,n,p,i,r):
  %J.jump_at(c,m,1n+d,ls,R.state(ys),n) : {N.finish(N.Inside{t,o},_,m,n) == M.goal(p,i,r) : L.View}
  ok

def ends(+o: N.Outer,+t: W.Code,+ls: W.Locals,+s: W.Stack,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: X.Reply,
         ok: N.Meets(o,t,T.start(ls,ys,s),m,n,p,i,r)) ->
  N.Meets(N.Inside{t,o},W.End{},T.start(ls,ys,s),m,n,p,i,r):
  ok

def fork(+o: N.Outer,+x: W.Code,+y: W.Code,+t: W.Code,+b: Bool,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: X.Reply,
         ok: N.Meets(N.Inside{t,o},Bool.pick(W.Code,b,x,y),T.start(ls,ys,W.EmptyStack{}),m,n,p,i,r)) ->
  N.Meets(o,W.If32{x,y,t},T.start(ls,ys,flag(b)),m,n,p,i,r):
  match b:
    case True{}:
      +f = W.limited(x,T.start(ls,ys,W.EmptyStack{}),m,n)
      +g = W.limited(y,T.start(ls,ys,W.EmptyStack{}),m,n)
      %Equal.sym(L.View,N.finish(N.Inside{t,o},W.Fork{True{},f,g},m,n),N.finish(N.Inside{t,o},f,m,n),
        N.path(N.Inside{t,o},W.Fork{True{},f,g},f,m,n,{==})) : {_ == M.goal(p,i,r) : L.View}
      ok
    case False{}:
      +f = W.limited(x,T.start(ls,ys,W.EmptyStack{}),m,n)
      +g = W.limited(y,T.start(ls,ys,W.EmptyStack{}),m,n)
      %Equal.sym(L.View,N.finish(N.Inside{t,o},W.Fork{False{},f,g},m,n),N.finish(N.Inside{t,o},g,m,n),
        N.path(N.Inside{t,o},W.Fork{False{},f,g},g,m,n,{==})) : {_ == M.goal(p,i,r) : L.View}
      ok

# A call hands its two operands to the linked search and gives the caller
# its own locals back.
def call(+a: R.ABI,+xs: U.Rows(),+v: W.Immediate,+b: W.Code,+zs: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+q: W.Flow,
         ok: {R.finish(W.limited(b,R.start(P.params(False{},R.owner(a,xs),j,W.shared(ls)),zs),m,n)) == q : W.Flow}) ->
  {F.path(W.limited(W.Call{v,2n,b,W.End{}},T.start(ls,zs,W.Push{W.Long{j},W.Push{R.owner(a,xs),W.EmptyStack{}}}),m,n)) ==
   R.bind(q,ls) : W.Flow}:
  +f = W.limited(b,R.start(P.params(False{},R.owner(a,xs),j,W.shared(ls)),zs),m,n)
  %Equal.sym(W.Flow,W.limited(W.End{},W.resume(f,ls),m,n),W.resume(f,ls),F.end_limit(W.resume(f,ls),m,W.scratch(),n)) :
    {F.path(_) == R.bind(q,ls) : W.Flow}
  %ok : {F.path(W.resume(f,ls)) == R.bind(_,ls) : W.Flow}
  R.resume(f,ls)

def call_top(+a: R.ABI,+xs: U.Rows(),+v: W.Immediate,+b: W.Code,+zs: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+q: W.Flow,
         ok: {R.finish(W.limited(b,R.start(LP.params(False{},R.owner(a,xs),j,True{},W.shared(ls)),zs),m,n)) == q : W.Flow}) ->
  {F.path(W.limited(W.Call{v,3n,b,W.End{}},T.start(ls,zs,W.Push{W.Flag{True{}},W.Push{W.Long{j},W.Push{R.owner(a,xs),W.EmptyStack{}}}}),m,n)) ==
   R.bind(q,ls) : W.Flow}:
  +f = W.limited(b,R.start(LP.params(False{},R.owner(a,xs),j,True{},W.shared(ls)),zs),m,n)
  %Equal.sym(W.Flow,W.limited(W.End{},W.resume(f,ls),m,n),W.resume(f,ls),F.end_limit(W.resume(f,ls),m,W.scratch(),n)) :
    {F.path(_) == R.bind(q,ls) : W.Flow}
  %ok : {F.path(W.resume(f,ls)) == R.bind(_,ls) : W.Flow}
  R.resume(f,ls)

# Both answers of a nested search continue with the rows it leaves.
def split(+a: R.ABI,+o: N.Outer,+t: W.Code,+ls: W.Locals,+r: X.Reply,-yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply,
          +m: Nat,+n: Nat,+p: W.Slot,+i: Nat,count: Q.Count(S.rows(R.initial(a)),r),
          one: @+zs: U.Rows() -> @+length: K.Count(a,zs) -> N.Meets(o,t,T.start(ls,zs,flag(True{})),m,n,p,i,yes(zs)),
          two: @+zs: U.Rows() -> @+length: K.Count(a,zs) -> N.Meets(o,t,T.start(ls,zs,flag(False{})),m,n,p,i,no(zs))) ->
  N.Meets(o,t,R.bind(Pub.end(r),ls),m,n,p,i,U.also(r,yes,no)):
  match r:
    case X.Failed{}: N.trapped(o,t,m,n,p,i)
    case X.Flagged{True{},+zs}: one(zs,count)
    case X.Flagged{False{},+zs}: two(zs,count)
