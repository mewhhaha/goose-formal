import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./ImageRule.bend as I
import ./ImageTypeCode.bend as C
import ./ImageFrame.bend as Y
import ./LayoutChildren.bend as Q
import ./Target.bend as T

# Resolve the operands in the caller's locals before the call. The
# suspended caller must resume with the result stack and updated rows.
def code(index: W.Immediate,child: W.Code,tail: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{1n},W.Call{index,2n,child,tail}}}

def run(c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,s: W.Stack,m: Nat) -> W.Flow:
  W.exec(c,W.push(v,ls,s,R.state(ys)),m)

def load(+idx: W.Immediate,+child: W.Code,+tail: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
         rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {W.exec(code(idx,child,tail),R.start(ls,ys),m) ==
   W.exec(tail,Q.invoke(child,R.owner(a,xs),i,ys,ls,m),m) : W.Flow}:
  +p = R.owner(a,xs)
  +op = code(idx,child,tail)
  +goal = W.exec(tail,Q.invoke(child,p,i,ys,ls,m),m)
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {run(A.after(1n,op),ls,ys,_,W.EmptyStack{},m) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {run(A.after(2n,op),ls,ys,_,W.Push{p,W.EmptyStack{}},m) == goal : W.Flow}
  {==}

def grade(ls: W.Locals,r: D.Reply) -> W.Flow:
  match r:
    case D.Failed{}: W.Trap{}
    case D.Sized{c,ys}: Y.answer(ys,ls,Some{Nat.is_eq(D.size(c),1n)})

def tail() -> W.Code:
  A.after(3n,C.size(W.End{}))

def graded(+ls: W.Locals,+m: Nat,+r: D.Reply) ->
  {F.path(W.exec(tail(),R.bind(R.end(r),ls),m)) == grade(ls,r) : W.Flow}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{c,ys}: {==}

def size_call(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +i: Nat,+ls: W.Locals,+m: Nat,+r: D.Reply,
              rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
              ok: {F.path(Q.invoke(child,R.owner(a,xs),i,ys,ls,m)) == R.bind(R.end(r),ls) : W.Flow}) ->
  {F.path(W.exec(C.size(child),R.start(ls,ys),m)) == grade(ls,r) : W.Flow}:
  +v = Q.invoke(child,R.owner(a,xs),i,ys,ls,m)
  +out = R.bind(R.end(r),ls)
  %Equal.sym(W.Flow,W.exec(C.size(child),R.start(ls,ys),m),W.exec(tail(),v,m),
    load(T.cc_size_class_index(),child,tail(),a,xs,ys,i,ls,m,rec,key)) :
    {F.path(_) == grade(ls,r) : W.Flow}
  Equal.trans(W.Flow,F.path(W.exec(tail(),v,m)),F.path(W.exec(tail(),out,m)),grade(ls,r),
    F.exec(tail(),v,m,out,ok),graded(ls,m,r))

def image_call(+child: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
               +i: Nat,+ls: W.Locals,+m: Nat,+d: Nat,
               rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
               count: {S.rows(ys) == d : Nat},
               ok: {F.path(Q.invoke(child,R.owner(a,xs),i,ys,ls,m)) ==
                 Y.answer(ys,ls,I.run(S.schedule(1n+d,1n+(1n+S.rows(xs))),xs,ys,D.At{i})) : W.Flow}) ->
  {F.path(W.exec(C.image(child),R.start(ls,ys),m)) == Y.answer(ys,ls,I.result(xs,ys,i)) : W.Flow}:
  +v = Q.invoke(child,R.owner(a,xs),i,ys,ls,m)
  +goal = Y.answer(ys,ls,I.result(xs,ys,i))
  %Equal.sym(W.Flow,W.exec(C.image(child),R.start(ls,ys),m),W.exec(W.End{},v,m),
    load(T.cc_image_fields_index(),child,W.End{},a,xs,ys,i,ls,m,rec,key)) :
    {F.path(_) == goal : W.Flow}
  %Equal.sym(W.Flow,W.exec(W.End{},v,m),v,F.end_in(v,m,W.scratch())) :
    {F.path(_) == goal : W.Flow}
  %Equal.sym(Nat,S.rows(ys),d,count) :
    {F.path(v) == Y.answer(ys,ls,I.run(S.schedule(1n+_,1n+(1n+S.rows(xs))),xs,ys,D.At{i})) : W.Flow}
  ok
