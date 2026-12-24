import Base
import ./Allocation.bend as A
import ./Bits.bend as B
import ./Capture.bend as C
import ./Emission.bend as N
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

# i64 with 64-bit addresses, and i32 without.
def kind(wide: Bool) -> Nat:
  Bool.pick(Nat,wide,126n,127n)

def record(events: List<&2,List<&2,Nat>>, on: Bool, code: List<&2,Nat>, locals: List<&2,List<&2,Nat>>, params: Nat) -> S.Atom:
  S.Field{0n,S.Table{events},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{code,Nil{}},S.Field{3n,S.Table{locals},S.Field{25n,S.Word{params},S.EmptyRecord{}}}}}}

def logged(on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, tag: Nat, slot: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,on,S.extend_rows(events,[B.low(32n,S.count(code)),B.low(32n,slot),B.low(8n,tag)]),events)

# global.get 11 with its event, then a new local that keeps the value.
def marked(+on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, wide: Bool) -> S.Atom:
  +slot = A.slot(params,locals)
  +out = S.concat(code,[35n,11n])
  S.Pair{S.Word{slot},record(logged(on,logged(on,events,code,35n,11n),out,33n,slot),on,S.concat(out,N.instruction(33n,slot)),
    S.extend_rows(locals,[kind(wide)]),params)}

# Without regions, or with publications left out, nothing is written and
# the result is -1.
def result(active: Bool, +on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, wide: Bool) -> S.Atom:
  Bool.pick(S.Atom,active,marked(on,events,code,locals,params,wide),S.Pair{S.Limit{True{},0n},record(events,on,code,locals,params)})

law mark:
  for +regions: Bool
  for +omitted: Bool
  for +events: List<&2,List<&2,Nat>>
  for +on: Bool
  for +code: List<&2,Nat>
  for +locals: List<&2,List<&2,Nat>>
  for +params: Nat
  for +wide: Bool
  for ok: {G.eval(Requires.entry(),C.inputs(regions,omitted,events,on,code,locals,params,wide),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(regions,omitted,events,on,code,locals,params,wide) ==
   S.Good{result(Bool.and(regions,Bool.not(omitted)),on,events,code,locals,params,wide)} : S.Value}
