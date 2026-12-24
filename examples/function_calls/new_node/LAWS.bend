import Base
import ./Capture.bend as C
import ./Emission.bend as N
import ./Goose.bend as G
import ./Model.bend as Model
import ./Parts.bend as P
import ./Requires.bend as Requires
import ./Semantics.bend as S

# local.get for each slot in order, each with its event when the slot is
# not a parameter and events are on, and then a call of the function
# with the given number.
def after(slots: List<&2,Nat>, +number: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat) -> S.Atom:
  match slots:
    case Nil{}: N.record(events,on,S.concat(code,16n <> P.unsigned(number)),params)
    case +slot <> rest: after(rest,number,N.logged(events,on,params,code,32n,slot),on,S.concat(code,N.instruction(32n,slot)),params)

# Checked code reads two more slots and calls another function.
law written:
  for +spans: Nat
  for +spc: Nat
  for +events: List<&2,List<&2,Nat>>
  for +on: Bool
  for +code: List<&2,Nat>
  for +params: Nat
  for +checked: Bool
  for +at: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(spans,spc,events,on,code,params,checked,at),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(spans,spc,events,on,code,params,checked,at) == S.Good{after(Bool.pick(List<&2,Nat>,checked,[0n,1n,at],[0n]),Bool.pick(Nat,checked,spc,spans),events,on,code,params)} : S.Value}
