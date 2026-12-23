import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./BINDINGS.bend as B
import ./IntervalSpec.bend as L
import ./IntervalFrame.bend as H
import ./IntervalSource.bend as Q
import ./IntervalAnswer.bend as Source
import ./IntervalWasm.bend as X

# The number of visits stays a name, since the literal would be unrolled.
def bounded(+n: Nat, +a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +m: Nat) ->
  {W.nested_loops(B.quote(),H.params(True{},H.owner(a,sets,xs),W.Long{i},W.Long{x},W.BaseLocals{}),m,n,0n,[]) == L.value(L.find(n,S.Modulo{m},sets,xs,i,x)) : S.Value}:
  match a:
    case B.Memory{r,d,e,first,columns,rest}:
      X.observed(X.whole(n,B.Memory{r,d,e,first,columns,rest},sets,xs,i,x,m,True{},W.BaseLocals{}),L.find(n,S.Modulo{m},sets,xs,i,x),
        X.answers(n,B.Memory{r,d,e,first,columns,rest},sets,xs,i,x,m,True{},W.BaseLocals{}))

def rounds(+n: Nat, +outer: Nat, +k: Nat, same: {n == outer : Nat}, pace: {n == k : Nat}, +a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +m: Nat) ->
  {W.nested_loops(B.quote(),H.params(True{},H.owner(a,sets,xs),W.Long{i},W.Long{x},W.BaseLocals{}),m,outer,0n,[]) == L.value(L.find(k,S.Modulo{m},sets,xs,i,x)) : S.Value}:
  %same : {W.nested_loops(B.quote(),H.params(True{},H.owner(a,sets,xs),W.Long{i},W.Long{x},W.BaseLocals{}),m,_,0n,[]) == L.value(L.find(k,S.Modulo{m},sets,xs,i,x)) : S.Value}
  %pace : {W.nested_loops(B.quote(),H.params(True{},H.owner(a,sets,xs),W.Long{i},W.Long{x},W.BaseLocals{}),m,n,0n,[]) == L.value(L.find(_,S.Modulo{m},sets,xs,i,x)) : S.Value}
  bounded(n,a,sets,xs,i,x,m)

# The statement of the goal, with the literal still a name.
def named(+outer: Nat, +same: {65n == outer : Nat}, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +r: Nat, +d: Nat, +e: Nat, +m: Nat) ->
  {W.nested_loops(T.code(),T.inputs(sets,xs,i,x,r,d,e),m,outer,0n,[]) == L.value(L.result(S.Modulo{m},sets,xs,i,x)) : S.Value}:
  rounds(outer,outer,S.paced(S.rows(xs),65n),{==},
    Equal.trans(Nat,outer,65n,S.paced(S.rows(xs),65n),Equal.sym(Nat,65n,outer,same),Equal.sym(Nat,S.paced(S.rows(xs),65n),65n,Q.paced(S.rows(xs),65n))),
    B.Memory{r,d,e,W.Unknown{},W.Unknown{},W.Unknown{}},sets,xs,S.bits64(i),S.bits64(x),m)

def T.execution(sets,xs,i,x,r,d,e,m):
  +sets = sets
  +xs = xs
  +i = i
  +x = x
  +m = m
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(sets,xs,i,x),S.Modulo{m}),L.value(L.result(S.Modulo{m},sets,xs,i,x)),Source.source(sets,xs,i,x,S.Modulo{m})) :
    {W.nested_loops(T.code(),T.inputs(sets,xs,i,x,r,d,e),m,65n,0n,[]) == _ : S.Value}
  named(65n,{==},sets,xs,i,x,r,d,e,m)
