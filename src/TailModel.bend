import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./TailValue.bend as V

# One level of the model, with the descent and the memo shift opaque.
def unfold(+shift: Nat,+r: S.Value,+i: S.Value,-down: @+r: S.Value -> @+i: S.Value -> S.Value) ->
  {N.tail_level(shift,r,i,down) ==
   V.query(_ => +r => +i => M.fn712270(r,i,S.word(shift)),_ => +r => +i => M.fn21026(r,i),_ => +r => +i => M.fn712481(r,i),
     _ => +r => +i => M.fn713222(r,i),_ => down,
     _ => +r => +j => +row => V.flow(N.tail_visit(r,j,row),+q => +w => V.both(S.choose(S.first(q),S.bit(False{}),S.bit(True{})),w)),
     _ => +r => +i => M.fn716735(r,i,S.bit(True{})),_ => +r => +i => M.fn716735(r,i,S.bit(True{})),
     _ => +r => +i => +b => M.fn712340(r,i,S.word(shift),b),
     G.EmptyEnv{},r,i) : S.Value}:
  {==}
