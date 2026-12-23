import Base
import ./Capture.bend as C
import ./Emission.bend as N
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

# i64.const 9, i64.shl, and the i32 address addition after i32.wrap_i64
# or the i64 one with 64-bit addresses.
def scaled(wide: Bool) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,wide,[66n,9n,134n,124n],[66n,9n,134n,167n,106n])

# Both reads come before the bytes. The second event records the offset
# after the first instruction.
def addressed(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +base: Nat, +node: Nat, +wide: Bool) -> S.Atom:
  +first = S.concat(code,N.instruction(32n,base))
  +rows = N.logged(events,on,params,code,32n,base)
  N.record(N.logged(rows,on,params,first,32n,node),on,S.concat(S.concat(first,N.instruction(32n,node)),scaled(wide)),params)

law address:
  for +events: List<&2,List<&2,Nat>>
  for +on: Bool
  for +code: List<&2,Nat>
  for +params: Nat
  for +base: Nat
  for +node: Nat
  for +wide: Bool
  for ok: {G.eval(Requires.entry(),C.inputs(events,on,code,params,base,node,wide),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(events,on,code,params,base,node,wide) ==
   S.Good{addressed(events,on,code,params,S.bits64(base),S.bits64(node),wide)} : S.Value}
