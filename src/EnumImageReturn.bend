import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./ImageTypeRule.bend as X
import ./ImageTypePublish.bend as Pub
import ./ImageTypeChild.bend as Child
import ./ImageTypeDispatch.bend as Tag
import ./LayoutChildren.bend as Q
import ./CallPath.bend as P
import ./EnumImageCode.bend as B

# Leaving the if and the block preserves the selected return flag and
# the whole revised table. A trap cannot become a normal return.
def after(+f: W.Flow,+g: W.Flow,+m: Nat,ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(B.post(f,m)) == F.path(B.post(g,m)) : W.Flow}:
  P.block(B.last(),W.exec(B.tail(),W.leave(f),m),W.exec(B.tail(),W.leave(g),m),m,P.block(B.tail(),f,g,m,ok))

def ret(+f: W.Flow,+ls: W.Locals,+m: Nat,+r: X.Reply,
        ok: {F.path(f) == R.bind(Pub.end(r),ls) : W.Flow}) ->
  {R.finish(B.post(f,m)) == Pub.end(r) : W.Flow}:
  match r:
    case X.Failed{}:
      R.use(B.post(f,m),B.post(W.Trap{},m),W.Trap{},after(f,W.Trap{},m,ok),{==})
    case X.Flagged{+b,+ys}:
      +v = Pub.end(X.Flagged{b,ys})
      +g = R.bind(v,ls)
      R.use(B.post(f,m),B.post(g,m),v,after(f,g,m,ok),{==})

def child(+body: W.Code,+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat) -> W.Flow:
  W.exec(body,R.start(K.params(False{},p,i,W.shared(ls)),ys),m)

def resume(+body: W.Code,+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,
           +r: X.Reply,ok: {R.finish(child(body,p,i,ys,ls,m)) == Pub.end(r) : W.Flow}) ->
  {F.path(W.exec(W.End{},Q.invoke(body,p,i,ys,ls,m),m)) == R.bind(Pub.end(r),ls) : W.Flow}:
  +f = child(body,p,i,ys,ls,m)
  +g = Q.invoke(body,p,i,ys,ls,m)
  %ok : {F.path(W.exec(W.End{},g,m)) == R.bind(_,ls) : W.Flow}
  %Equal.sym(W.Flow,W.exec(W.End{},g,m),g,F.end_in(g,m,W.scratch())) :
    {F.path(_) == R.bind(R.finish(f),ls) : W.Flow}
  R.resume(f,ls)

def finish(+body: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+ys: List<&2,List<&2,Nat>>,+m: Nat,
           +r: X.Reply,ok: {R.finish(W.exec(body,R.start(K.params(False{},R.owner(a,xs),i,W.BaseLocals{}),ys),m)) ==
                            Pub.end(r) : W.Flow}) ->
  {R.finish(B.post(B.invoke(body,R.owner(a,xs),i,ys,m),m)) == Pub.end(r) : W.Flow}:
  +p = R.owner(a,xs)
  +ls = B.ready(p,i,Tag.key(ys,i))
  +f = B.invoke(body,p,i,ys,m)
  +g = W.exec(W.End{},Q.invoke(body,p,i,ys,ls,m),m)
  ret(f,ls,m,r,(%Equal.sym(W.Flow,f,g,Child.load(B.target(),body,W.End{},a,xs,ys,i,ls,m,{==},{==})) :
    {F.path(_) == R.bind(Pub.end(r),ls) : W.Flow}
    resume(body,p,i,ys,ls,m,r,ok)))
