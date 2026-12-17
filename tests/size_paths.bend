import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T
import ./SelectedFlow.bend as F
import ./SizeClass.bend as D
import ./SizeCode.bend as C
import ./CodeSplit.bend as A

def eval(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  W.recursive(T.code(),T.word_inputs(xs,ys,i,0n,0n,0n,0n,0n),0n,T.recursion(),ys,5n,
    S.Good{D.record(xs,ys)},xs)

def tagged(i: Nat,bits: Nat) -> List<&2,Nat>:
  [3n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,i,bits]

def unchanged() ->
  {eval([],[tagged(0n,7n)],0n) == D.value([],D.Sized{D.Class2{},[tagged(0n,7n)]}) : S.Value}:
  {==}

def retained() ->
  {eval([],[tagged(0n,4n)],0n) == D.value([],D.Sized{D.Class0{},[tagged(0n,5n)]}) : S.Value}:
  {==}

def reset() ->
  {eval([],[tagged(1n,7n)],0n) == D.value([],D.Sized{D.Class0{},[tagged(0n,1n)]}) : S.Value}:
  {==}

def outside() -> {eval([],[],0n) == S.Fault{} : S.Value}:
  {==}

def missing() -> {eval([],[[8n]],0n) == S.Fault{} : S.Value}:
  {==}

# Observe one real loop iteration immediately after the max, so a
# failed call or a missing child store cannot hide behind a later fault.
def nodes() -> List<&2,List<&2,Nat>>:
  [[0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,1n]]

def pair(i: W.Slot,r: W.Slot,ys: List<&2,List<&2,Nat>>) -> S.Value:
  match i r:
    case W.Long{0n} W.Long{n}: S.Good{S.Pair{S.Word{n},S.Table{ys}}}
    case _ _: S.Fault{}

def parent(f: W.Flow) -> S.Value:
  match f:
    case W.Run{+ls,W.EmptyStack{},W.Revising{W.Saved{},ys,0n,W.Unknown{}}}:
      pair(W.get(ls,1n),W.get(ls,3n),ys)
    case _: S.Fault{}

def visit(+ys: List<&2,List<&2,Nat>>) -> S.Value:
  +ls = T.word_inputs(nodes(),ys,0n,0n,0n,0n,0n,0n)
  +frame : W.Locals = W.SetAt{4n,W.Long{0n},W.SetAt{3n,W.Long{0n},ls}}
  body = A.take(36n,C.body(C.linked(1n,2n)),W.End{})
  parent(F.path(W.exec(body,W.Run{frame,W.EmptyStack{},W.Revising{W.Saved{},ys,0n,W.Unknown{}}},0n)))

def child_hit() ->
  {visit([[8n],tagged(1n,7n)]) == S.Good{S.Pair{S.Word{2n},S.Table{[[8n],tagged(1n,7n)]}}} : S.Value}:
  {==}

def child_miss() ->
  {visit([[8n],tagged(0n,7n)]) == S.Good{S.Pair{S.Word{0n},S.Table{[[8n],tagged(1n,1n)]}}} : S.Value}:
  {==}
