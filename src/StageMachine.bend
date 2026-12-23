import Base
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./GuardPublish.bend as Pub
import ./RunMachineCode.bend as M
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeExit.bend as E
import ./SizeLoad.bend as H
import ./SizeReturn.bend as R
import ./StageCode.bend as B
import ./StageRule.bend as Rule
import ./Wasm.bend as W

def end(r: Rule.Reply) -> W.Flow:
  match r:
    case Rule.Failed{}: W.Trap{}
    case Rule.Staged{n,ys}: W.Run{W.BaseLocals{},R.value(n),R.state(ys)}

# Leaving a block keeps the selected path.
def block(+c: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(W.limited(c,W.leave(f),m,n)) == F.path(W.limited(c,W.leave(g),m,n)) : W.Flow}:
  Equal.trans(W.Flow,F.path(W.limited(c,W.leave(f),m,n)),F.path(W.limited(c,F.path(W.leave(g)),m,n)),
    F.path(W.limited(c,W.leave(g),m,n)),
    F.exec_at(c,W.leave(f),m,n,F.path(W.leave(g)),E.step(f,g,ok)),
    Equal.sym(W.Flow,F.path(W.limited(c,W.leave(g),m,n)),F.path(W.limited(c,F.path(W.leave(g)),m,n)),
      F.through_limit(c,W.leave(g),m,W.scratch(),n)))

def enter(+c: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,ok: {F.path(f) == g : W.Flow}) ->
  {F.path(W.limited(c,f,m,n)) == F.path(W.limited(c,g,m,n)) : W.Flow}:
  F.exec_at(c,f,m,n,g,ok)

def pictured(+f: W.Flow,+m: Nat,+n: Nat) -> W.Flow:
  W.limited(B.last(),W.leave(W.limited(B.exit(0n,0n),W.leave(W.limited(B.unless(2n,1n),f,m,n)),m,n)),m,n)

def picture_path(+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,ok: {F.path(f) == g : W.Flow}) ->
  {F.path(pictured(f,m,n)) == F.path(pictured(g,m,n)) : W.Flow}:
  +x = W.limited(B.unless(2n,1n),f,m,n)
  +y = W.limited(B.unless(2n,1n),g,m,n)
  block(B.last(),W.limited(B.exit(0n,0n),W.leave(x),m,n),W.limited(B.exit(0n,0n),W.leave(y),m,n),m,n,
    block(B.exit(0n,0n),x,y,m,n,enter(B.unless(2n,1n),f,g,m,n,ok)))

def picture_reply(+ls: W.Locals,+m: Nat,+n: Nat,+r: X.Reply) ->
  {R.finish(pictured(R.bind(Pub.end(r),ls),m,n)) == end(Rule.imaged(r)) : W.Flow}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},ys}: {==}
    case X.Flagged{False{},ys}: {==}

def resumed(+f: W.Flow,+ls: W.Locals,+r: X.Reply,ok: {R.finish(f) == Pub.end(r) : W.Flow}) ->
  {F.path(W.resume(f,ls)) == R.bind(Pub.end(r),ls) : W.Flow}:
  %ok : {F.path(W.resume(f,ls)) == R.bind(_,ls) : W.Flow}
  R.resume(f,ls)

def picture(+f: W.Flow,+ls: W.Locals,+m: Nat,+n: Nat,+r: X.Reply,
            ok: {R.finish(f) == Pub.end(r) : W.Flow}) ->
  {R.finish(pictured(W.resume(f,ls),m,n)) == end(Rule.imaged(r)) : W.Flow}:
  +g = R.bind(Pub.end(r),ls)
  R.use(pictured(W.resume(f,ls),m,n),pictured(g,m,n),end(Rule.imaged(r)),
    picture_path(W.resume(f,ls),g,m,n,resumed(f,ls,r,ok)),picture_reply(ls,m,n,r))

# Every exit of the growing arm skips the image call and its fallback.
def left(+image: W.Code,+f: W.Flow,+m: Nat,+n: Nat) -> W.Flow:
  W.limited(B.last(),W.leave(W.limited(B.picture(image),W.leave(
    W.limited(B.exit(1n,1n),W.leave(f),m,n)),m,n)),m,n)

def left_path(+image: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(left(image,f,m,n)) == F.path(left(image,g,m,n)) : W.Flow}:
  +x = W.limited(B.exit(1n,1n),W.leave(f),m,n)
  +y = W.limited(B.exit(1n,1n),W.leave(g),m,n)
  block(B.last(),W.limited(B.picture(image),W.leave(x),m,n),W.limited(B.picture(image),W.leave(y),m,n),m,n,
    block(B.picture(image),x,y,m,n,block(B.exit(1n,1n),f,g,m,n,ok)))

# Compare the size with zero, leave the test arm and take the branch.
def measured(+image: W.Code,+f: W.Flow,+m: Nat,+n: Nat) -> W.Flow:
  left(image,W.limited(B.unless(0n,2n),W.leave(W.limited(B.test(),f,m,n)),m,n),m,n)

def measure_path(+image: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,ok: {F.path(f) == g : W.Flow}) ->
  {F.path(measured(image,f,m,n)) == F.path(measured(image,g,m,n)) : W.Flow}:
  +x = W.limited(B.test(),f,m,n)
  +y = W.limited(B.test(),g,m,n)
  left_path(image,W.limited(B.unless(0n,2n),W.leave(x),m,n),W.limited(B.unless(0n,2n),W.leave(y),m,n),m,n,
    block(B.unless(0n,2n),x,y,m,n,enter(B.test(),f,g,m,n,ok)))

def measure_reply(+image: W.Code,+ls: W.Locals,+m: Nat,+n: Nat,+r: D.Reply) ->
  {R.finish(measured(image,R.bind(R.end(r),ls),m,n)) == end(Rule.graded(r)) : W.Flow}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{D.Class0{},ys}: {==}
    case D.Sized{D.Class1{},ys}: {==}
    case D.Sized{D.Class2{},ys}: {==}

def measure(+image: W.Code,+f: W.Flow,+ls: W.Locals,+m: Nat,+n: Nat,+r: D.Reply,
            ok: {R.finish(f) == R.end(r) : W.Flow}) ->
  {R.finish(measured(image,W.resume(f,ls),m,n)) == end(Rule.graded(r)) : W.Flow}:
  +g = R.bind(R.end(r),ls)
  R.use(measured(image,W.resume(f,ls),m,n),measured(image,g,m,n),end(Rule.graded(r)),
    measure_path(image,W.resume(f,ls),g,m,n,R.call(f,ls,r,ok)),measure_reply(image,ls,m,n,r))

# The caller's locals at each call, in the order of its stores.
def kinded(+p: W.Slot,+i: Nat,k: Nat) -> W.Locals:
  +h = H.header(p)
  args : W.Locals = W.SetAt{7n,W.Flag{False{}},W.SetAt{4n,W.Long{i},W.SetAt{6n,p,M.params(p,i)}}}
  W.SetAt{3n,W.Long{k},W.SetAt{5n,H.table(h),W.SetAt{6n,h,W.SetAt{8n,h,args}}}}

def mode(+p: W.Slot,+i: Nat,k: Nat) -> W.Locals:
  +h = H.header(p)
  W.SetAt{3n,H.table(h),W.SetAt{6n,h,kinded(p,i,k)}}

def modes(+p: W.Slot,+i: Nat,k: Nat) -> W.Locals:
  +h = H.header(p)
  W.SetAt{4n,W.Long{i},W.SetAt{3n,H.table(h),W.SetAt{6n,h,mode(p,i,k)}}}

def ready(both: Bool,+p: W.Slot,+i: Nat,+k: Nat) -> W.Locals:
  match both:
    case True{}: modes(p,i,k)
    case False{}: mode(p,i,k)

def again(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = H.header(p)
  W.SetAt{3n,H.table(h),W.SetAt{6n,h,ls}}

# Resume after the self query with the element load still to come.
def grown(+size: W.Code,+image: W.Code,+f: W.Flow,+m: Nat,+n: Nat) -> W.Flow:
  left(image,W.limited(B.rest(size),f,m,n),m,n)

def grow_path(+size: W.Code,+image: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,ok: {F.path(f) == g : W.Flow}) ->
  {F.path(grown(size,image,f,m,n)) == F.path(grown(size,image,g,m,n)) : W.Flow}:
  left_path(image,W.limited(B.rest(size),f,m,n),W.limited(B.rest(size),g,m,n),m,n,
    enter(B.rest(size),f,g,m,n,ok))

# Bounds come from the immutable header. The key and the state come from
# the rows returned by the self query.
def reread(+size: W.Code,+image: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
           +i: Nat,+k: Nat,+both: Bool,+m: Nat,+n: Nat) ->
  {R.finish(grown(size,image,R.bind(Pub.end(X.Flagged{False{},zs}),ready(both,R.owner(a,xs),i,k)),m,n)) ==
   M.load(Nat.is_ge(i,S.rows(R.initial(a))),Nat.is_lt(i,S.rows(R.initial(a))),
     R.finish(measured(image,W.resume(M.child(size,R.owner(a,xs),S.cell(S.row_at(zs,i),1n),zs,m,n),
       again(R.owner(a,xs),ready(both,R.owner(a,xs),i,k))),m,n))) : W.Flow}:
  match both:
    case True{}: {==}
    case False{}: {==}
