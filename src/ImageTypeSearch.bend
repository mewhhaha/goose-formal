import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./ImageRule.bend as I
import ./ImageTypeCode.bend as C
import ./ImageFrame.bend as Y
import ./ImageTypeReady.bend as E
import ./SizeStores.bend as Store

# An enum keeps a successful class immediately. Only the other
# accepted containers execute a field search.
def keep(+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+out: Maybe<&2,Bool>) ->
  {F.path(W.leave(Y.answer(ys,ls,out))) == Y.answer(ys,ls,out) : W.Flow}:
  match out:
    case None{}: {==}
    case Some{b}: {==}

def either(+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+en: Bool,+f: W.Flow,+out: Maybe<&2,Bool>,
           ok: {F.path(f) == Y.answer(ys,ls,out) : W.Flow}) ->
  {F.path(W.leave(W.Fork{en,Y.answer(ys,ls,Some{True{}}),f})) ==
    Y.answer(ys,ls,I.pick(en,Some{True{}},out)) : W.Flow}:
  match en:
    case True{}: {==}
    case False{}:
      +v = Y.answer(ys,ls,out)
      Equal.trans(W.Flow,F.path(W.leave(f)),F.path(W.leave(v)),v,F.leave(f,v,ok),keep(ys,ls,out))

def reached(+child: W.Code,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+k: Nat,+m: Nat,+out: Maybe<&2,Bool>,
            tag: {W.get(ls,9n) == W.Long{k} : W.Slot},
            ok: {F.path(W.exec(C.image(child),R.start(ls,ys),m)) == Y.answer(ys,ls,out) : W.Flow}) ->
  {F.path(W.exec(C.search(child),R.start(ls,ys),m)) ==
    Y.answer(ys,ls,I.pick(Nat.is_eq(k,9n),Some{True{}},out)) : W.Flow}:
  +en = Nat.is_eq(k,9n)
  +goal = Y.answer(ys,ls,I.pick(en,Some{True{}},out))
  +f = W.exec(C.image(child),R.start(ls,ys),m)
  +v = W.leave(W.Fork{en,Y.answer(ys,ls,Some{True{}}),f})
  %Equal.sym(W.Slot,W.get(ls,9n),W.Long{k},tag) :
    {F.path(Store.get(A.after(1n,C.search(child)),ls,ys,_,m)) == goal : W.Flow}
  %Equal.sym(W.Flow,W.exec(W.End{},v,m),v,F.end_in(v,m,W.scratch())) :
    {F.path(_) == goal : W.Flow}
  either(ys,ls,en,f,out,ok)

def tested(child: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  W.leave(W.exec(C.test(child),W.leave(f),m))

def pick(+child: W.Code,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+b: Bool,+out: Maybe<&2,Bool>,
         ok: {F.path(W.exec(C.search(child),R.start(ls,ys),m)) == Y.answer(ys,ls,out) : W.Flow}) ->
  {L.look(tested(child,Y.answer(ys,ls,Some{b}),m)) ==
   L.look(E.post(Y.answer(ys,ls,I.pick(b,out,Some{False{}})),m)) : L.View}:
  match b:
    case False{}: {==}
    case True{}:
      E.leave(A.after(7n,C.decision()),W.exec(C.search(child),R.start(ls,ys),m),Y.answer(ys,ls,out),m,ok)
