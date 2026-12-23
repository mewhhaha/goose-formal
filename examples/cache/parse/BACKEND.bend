import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./DecimalTrip.bend as Trip
import ./DecimalMachine.bend as E
import ./DecimalScan.bend as D
import ./Iteration.bend as I
import ./PROOF.bend as User
import ./Target.bend as Target
import ./Backedge.bend as Edge
import ./Wasm.bend as W

# The locals when control first reaches the loop header.
def entry(+xs: List<&2,Nat>, +ptr: Nat, record: Nat, +v: Nat) -> W.Locals:
  +data : W.Slot = W.DirectSlice{ptr,S.count(xs),xs}
  W.SetAt{5n,W.Long{S.count(xs)},W.SetAt{8n,W.Pointer{ptr,xs},W.SetAt{5n,data,W.SetAt{4n,W.Long{0n},
    W.SetAt{3n,W.Long{v},W.SetAt{1n,W.Mutable{record,0n,Trip.cell(v)},
    W.SetAt{0n,data,W.BaseLocals{}}}}}}}}

def Target.execution(xs,pos,ptr,record,m):
  +xs = xs
  +pos = pos
  +ptr = ptr
  +record = record
  +m = m
  +v = S.bits64(pos)
  +k = S.count(xs)
  +home : Trip.Home = Trip.Shared{record,v}
  +ls = entry(xs,ptr,record,v)
  +ops = Edge.body(Target.code())
  +flow = W.rounds(k,ops,W.scheduled(k,ops,Trip.ready(xs,ptr,home,v,0n,ls),Trip.holding(home,v),m),m)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,pos),S.Modulo{m}),User.start(xs,pos,S.Modulo{m}),User.evaluated(xs,pos,S.Modulo{m})) :
    {W.span(Target.code(),Target.inputs(xs,pos,ptr,record),m,0n) == _ : S.Value}
  %E.walk(k,xs,ptr,record,v,v,v,0n,ls,m,1n+k) :
    {W.span(Target.code(),Target.inputs(xs,pos,ptr,record),m,0n) == _ : S.Value}
  %I.ended_with(flow,m,1n+k) :
    {W.span(Target.code(),Target.inputs(xs,pos,ptr,record),m,0n) == E.finish(_,m,1n+k) : S.Value}
  {==}
