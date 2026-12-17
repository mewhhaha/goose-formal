import Base
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W
import ./ScanPatch.bend as P
import ./ScanMachine.bend as M

def words(+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+tag: Nat,+index: Nat,r: Nat,d: Nat,+m: Nat) ->
  {W.run(Target.code(),Target.word_inputs(xs,cap,at,b,tag,index,r,d),m) ==
   P.source(xs,cap,at,b,S.EmptyRecord{},tag,index,S.Modulo{m}) : S.Value}:
  M.same(xs,cap,at,b,S.EmptyRecord{},tag,index,m)

def Target.execution(xs,cap,at,b,tag,index,r,d,m):
  words(xs,cap,at,b,S.bits64(tag),S.bits64(index),r,d,m)
