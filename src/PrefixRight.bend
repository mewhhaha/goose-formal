import Base
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CallPath.bend as H
import ./ImageTypeRule.bend as X
import ./MemoFlagPublish.bend as P
import ./SizeReturn.bend as R
import ./PrefixCode.bend as C
import ./PrefixFlow.bend as V
import ./PrefixLeft.bend as L

# Only the false left branch invokes the recursive prefix query. Its
# input is the table returned by the last child actually executed.
def NeedsPrefix(z: W.Code,p: W.Slot,k: Nat,ls: W.Locals,m: Nat,r: X.Reply,u: X.Reply) -> Type:
  match r:
    case X.Flagged{False{},ys}: L.Called(z,p,k,ls,ys,m,u)
    case _: Unit

def either(r: X.Reply,u: X.Reply) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{True{},ys}: X.Flagged{True{},ys}
    case X.Flagged{False{},ys}: u

def exit(xs: List<&2,List<&2,Nat>>,j: Nat,base: W.Locals,r: X.Reply) -> W.Flow:
  match r:
    case X.Failed{}: W.Trap{}
    case X.Flagged{True{},ys}: V.success(base,ys)
    case X.Flagged{False{},ys}: V.advance(xs,j,base,ys)

def keep(+f: W.Flow,+g: W.Flow,+m: Nat,ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(V.finish(f,m)) == F.path(V.finish(g,m)) : W.Flow}:
  H.block(V.next(),W.exec(V.hit(),W.leave(f),m),W.exec(V.hit(),W.leave(g),m),m,
    H.block(V.hit(),f,g,m,ok))

# The alias global is restored by the break arm only.
def restore(base: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat,v: W.Slot) -> W.Flow:
  +done : W.Locals = W.SetAt{3n,W.Flag{True{}},base}
  W.exec(V.next(),W.leave(W.exec(A.after(5n,V.hit()),W.push(v,done,W.EmptyStack{},R.state(ys)),m)),m)

def success(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+m: Nat,+ys: List<&2,List<&2,Nat>>,
            alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot}) ->
  {F.path(V.finish(R.start(V.ready(R.owner(a,xs),j,ls),ys),m)) == V.success(V.ready(R.owner(a,xs),j,ls),ys) : W.Flow}:
  +base = V.ready(R.owner(a,xs),j,ls)
  %Equal.sym(W.Slot,W.get(ls,6n),W.Flag{False{}},alias) :
    {F.path(restore(base,ys,m,_)) == V.success(base,ys) : W.Flow}
  {==}

def returned(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+m: Nat,+u: X.Reply,alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot}) ->
  {F.path(V.finish(W.exec(V.final_test(),R.bind(P.end(u),V.ready(R.owner(a,xs),j,ls)),m),m)) ==
   exit(xs,j,V.ready(R.owner(a,xs),j,ls),u) : W.Flow}:
  match u:
    case X.Failed{}: {==}
    case X.Flagged{True{},ys}: success(a,xs,j,ls,m,ys,alias)
    case X.Flagged{False{},ys}: {==}

def resume(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,
           +z: W.Code,+m: Nat,+r: X.Reply,+u: X.Reply,
            +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
            +alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},
            prefix: NeedsPrefix(z,R.owner(a,xs),V.key(xs,j),V.ready(R.owner(a,xs),j,ls),m,r,u)) ->
  {F.path(V.finish(W.exec(C.right(z),L.via(V.ready(R.owner(a,xs),j,ls),r),m),m)) ==
   exit(xs,j,V.ready(R.owner(a,xs),j,ls),either(r,u)) : W.Flow}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},ys}: success(a,xs,j,ls,m,ys,alias)
    case X.Flagged{False{},+ys}:
      +p = R.owner(a,xs)
      +base = V.ready(p,j,ls)
      +k = V.key(xs,j)
      +t = W.exec(C.right(z),R.start(base,ys),m)
      +v = V.call(z,V.final_test(),p,k,base,ys,m)
      +w = W.exec(V.final_test(),R.bind(P.end(u),base),m)
      +out = exit(xs,j,base,u)
      %Equal.sym(W.Flow,F.path(V.finish(t,m)),F.path(V.finish(v,m)),keep(t,v,m,V.prefix_call(a,xs,ys,j,ls,z,m,owner))) :
        {_ == out : W.Flow}
      %Equal.sym(W.Flow,F.path(V.finish(v,m)),F.path(V.finish(w,m)),
        keep(v,w,m,L.boolean(z,V.final_test(),p,k,base,ys,m,u,prefix))) : {_ == out : W.Flow}
      returned(a,xs,j,ls,m,u,alias)

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+f: W.Flow,
            +z: W.Code,+m: Nat,+r: X.Reply,+u: X.Reply,
            left: {F.path(W.leave(f)) == L.via(V.ready(R.owner(a,xs),j,ls),r) : W.Flow},
            +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
            +alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},
            prefix: NeedsPrefix(z,R.owner(a,xs),V.key(xs,j),V.ready(R.owner(a,xs),j,ls),m,r,u)) ->
  {F.path(V.rest(z,f,m)) == exit(xs,j,V.ready(R.owner(a,xs),j,ls),either(r,u)) : W.Flow}:
  +base = V.ready(R.owner(a,xs),j,ls)
  +b = L.via(base,r)
  +v = W.exec(C.right(z),W.leave(f),m)
  +w = W.exec(C.right(z),b,m)
  %Equal.sym(W.Flow,F.path(V.finish(v,m)),F.path(V.finish(w,m)),
    keep(v,w,m,F.exec(C.right(z),W.leave(f),m,b,left))) :
    {_ == exit(xs,j,base,either(r,u)) : W.Flow}
  resume(a,xs,j,ls,z,m,r,u,owner,alias,prefix)
