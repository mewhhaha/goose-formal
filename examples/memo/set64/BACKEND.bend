import Base
import ./PackedMemo.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# Execute before substituting the ABI conversions. A wrong instruction
# can now be diagnosed on individual words instead of 64 nested bits.
def body(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +v: Bool, +frozen: Bool,
         record: Nat, data: Nat, header: Nat, +m: Nat) ->
  {W.run_revised(Target.code(),Target.word_inputs(xs,i,p,v,frozen,record,data,header),m,xs,5n) ==
   P.pair(v,P.source(xs,i,p,P.payload(v),frozen,S.Modulo{m})) : S.Value}:
  match v:
    case True{}: P.execution(frozen,P.Flag{True{}},xs,i,p,3n,m)
    case False{}: P.execution(frozen,P.Flag{False{}},xs,i,p,1n,m)

def Target.execution(xs,id,p,v,frozen,record,data,header,m):
  match v:
    case True{}: body(xs,S.bits64(id),S.bits64(p),True{},frozen,record,data,header,m)
    case False{}: body(xs,S.bits64(id),S.bits64(p),False{},frozen,record,data,header,m)
