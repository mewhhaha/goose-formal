import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Backedge.bend as Edge
import ./DecimalTrip.bend as Trip
import ./Iteration.bend as I
import ./NumberMachine.bend as E
import ./PROOF.bend as User
import ./Target.bend as Target
import ./Wasm.bend as W

# The reader's locals when control first reaches its loop header.
def entry(+xs: List<&2,Nat>, +ptr: Nat) -> W.Locals:
  +data : W.Slot = W.DirectSlice{ptr,S.count(xs),xs}
  W.SetAt{5n,W.Long{S.count(xs)},W.SetAt{8n,W.Pointer{ptr,xs},W.SetAt{5n,data,W.SetAt{4n,W.Long{0n},
    W.SetAt{3n,W.Long{0n},W.SetAt{0n,data,W.SetAt{1n,W.Frame{0n},W.BaseLocals{}}}}}}}}

def Target.execution(xs,ptr,m):
  +xs = xs
  +ptr = ptr
  +m = m
  +k = S.count(xs)
  +home : Trip.Home = Trip.Lent{}
  +ls = entry(xs,ptr)
  +ops = Edge.body(E.reader())
  +flow = W.rounds(k,ops,W.scheduled(k,ops,Trip.ready(xs,ptr,home,0n,0n,ls),Trip.holding(home,0n),m),m)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs),S.Modulo{m}),User.start(xs,S.Modulo{m}),User.evaluated(xs,S.Modulo{m})) :
    {W.span(Target.code(),Target.inputs(xs,ptr),m,0n) == _ : S.Value}
  %E.walk(k,xs,ptr,0n,0n,0n,ls,m,1n+k) :
    {W.span(Target.code(),Target.inputs(xs,ptr),m,0n) == _ : S.Value}
  %I.ended_with(flow,m,1n+k) :
    {W.span(Target.code(),Target.inputs(xs,ptr),m,0n) == E.finish(_,xs,ptr,m,1n+k) : S.Value}
  {==}
