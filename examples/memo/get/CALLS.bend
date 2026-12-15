import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Memo.bend as M
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S

# The three arguments are forwarded unchanged, so the caller's entry
# condition discharges the inserted check before decoding the result.
def forward(+guard: S.Value, +bits: S.Value, ok: {guard == S.bit(True{}) : S.Value}) ->
  {M.decode(S.choose(guard,bits,S.Fault{})) == M.decode(bits) : S.Value}:
  %Equal.sym(S.Value,guard,S.bit(True{}),ok) :
    {M.decode(S.choose(_,bits,S.Fault{})) == M.decode(bits) : S.Value}
  {==}

def Safety.calls(xs,id,predicate,allowed):
  +xs = xs
  +id = id
  +predicate = predicate
  forward(G.eval(Requires.entry(),C.inputs(xs,id,predicate),S.Exact{}),
    Model.callee0(S.put(5n,S.table(xs),S.blank()),S.word64(id),S.word64(predicate)),allowed)
