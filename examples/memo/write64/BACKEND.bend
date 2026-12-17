import Base
import ./PackedMemo.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# Execute before substituting the ABI conversions. A wrong instruction
# can now be diagnosed on individual words instead of 64 nested bits.
def body(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +v: Nat, +frozen: Bool,
         record: Nat, data: Nat, header: Nat, +m: Nat) ->
  {S.put(5n,W.run_edits(Target.code(),Target.word_inputs(xs,i,p,v,frozen,record,data,header),m,xs),S.blank()) ==
   P.source(xs,i,p,v,frozen,S.Modulo{m}) : S.Value}:
  P.execution(frozen,P.Table{},xs,i,p,v,m)

def Target.execution(xs,id,p,v,frozen,record,data,header,m):
  body(xs,S.bits64(id),S.bits64(p),S.bits64(v),frozen,record,data,header,m)
