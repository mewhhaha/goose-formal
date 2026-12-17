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
    case W.Block{W.Block{inner,next},done}: Bool.pick(W.Code,exit,done,segment(inner,body))
    case W.Block{inner,done}: Bool.pick(W.Code,exit,done,segment(inner,body))
    case _: W.End{}

def loop(code: W.Code) -> W.Code:
  E.body(part(code,True{},False{}))

def continuation(+code: W.Code,f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat) -> S.Value:
  match code:
    case W.Block{W.Block{inner,next},done}:
      # An early return can branch out of the outer block as well.
      end = W.limited_in(segment(inner,False{}),f,m,limit,budget)
      leave = W.limited_in(next,W.leave(end),m,limit,budget)
      W.observe(W.limited_in(done,W.leave(leave),m,limit,budget))
    case +other:
      end = W.limited_in(part(other,False{},False{}),f,m,limit,budget)
      W.observe(W.limited_in(part(other,False{},True{}),W.leave(end),m,limit,budget))

def caller(+code: W.Code,f: W.Flow,m: Nat,limit: Nat) -> S.Value:
  continuation(code,f,m,limit,W.allowance(code))

# Both walks save the stack pointer in local 5 and the cursor in local
# 3. Check their shared return sequence in the caller's scratch budget.
def finish(+code: W.Code,f: W.Flow,ls: W.Locals,+m: Nat,+limit: Nat) -> S.Value:
  +budget = W.allowance(code)
  no : W.Code = W.Step{W.Get{3n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
  done : W.Code = W.Step{W.Get{5n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  exit = W.limited_in(done,W.leave(W.limited_in(no,W.leave(f),m,limit,budget)),m,limit,budget)
  continuation(code,W.resume(exit,ls),m,limit,budget)
