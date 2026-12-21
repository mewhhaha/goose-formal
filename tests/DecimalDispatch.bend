import Base
import ./CodeSplit.bend as A
import ./DecimalInitializer.bend as I
import ./DecimalMachine.bend as M
import ./Wasm.bend as W

# Optional diagnostic only. Remove when the reference learns this loop.
# Negative control on the actual body and setup. The 11-byte special
# case misses this loop, and the fallback selects the Trap arm for
# every budget and first flow. This is a limit of the proof interpreter.
def unsupported(+m: Nat,+limit: Nat,first: W.Flow) ->
  {W.bounded(A.block(0n,A.block(26n,M.writer())),I.ready(),I.state(I.filled()),first,m,limit) ==
   W.Fork{False{},W.Jump{0n,W.SetAt{8n,W.Long{0n},I.ready()},I.state(I.filled())},W.Trap{}} : W.Flow}:
  {==}
