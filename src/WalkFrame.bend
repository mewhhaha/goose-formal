import Base
import ./Semantics.bend as S
import ./Backedge.bend as E
import ./Wasm.bend as W

# The checker passes (program, cursor) in locals 0 and 2. Split the
# surrounding block at that call, skipping the earlier header loads.
# This just proposes a decomposition. Each caller proves that executing
# the unmodified code produces this exact state, including the saved SP.
def segment(code: W.Code, +body: Bool) -> W.Code:
  match code:
    case W.Step{W.Get{0n},W.Step{W.Get{2n},W.Call{index,2n,callee,tail}}}:
      Bool.pick(W.Code,body,callee,tail)
    case W.Step{op,tail}: segment(tail,body)
    case W.Call{index,n,callee,tail}: segment(tail,body)
    case W.If64{yes,no,tail}: segment(tail,body)
    case _: W.End{}

def part(code: W.Code, +body: Bool, +exit: Bool) -> W.Code:
  match code:
    case W.Step{op,tail}: part(tail,body,exit)
    case W.Block{inner,done}: Bool.pick(W.Code,exit,done,segment(inner,body))
    case _: W.End{}

def loop(code: W.Code) -> W.Code:
  E.body(part(code,True{},False{}))

def caller(+code: W.Code,f: W.Flow,+m: Nat,+limit: Nat) -> S.Value:
  end = W.limited(part(code,False{},False{}),f,m,limit)
  W.observe(W.limited(part(code,False{},True{}),W.leave(end),m,limit))
