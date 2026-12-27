import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticSource.bend as A

def at(i: Nat, env: List<&2,S.Value>) -> S.Value:
  match i env:
    case _ Nil{}: S.Fault{}
    case 0n x <> t: x
    case 1n+n x <> t: at(n,t)

def absent(+i:Nat,+cells:W.WordWrites,bad:{Nat.is_lt(i,65n) == False{} : Bool}) ->
  {A.get(i,cells) == S.Fault{} : S.Value}:
  +v = S.word(S.cell(S.row_at(A.row(65n,0n,cells),i),0n))
  %Equal.sym(Bool,Nat.is_lt(i,65n),False{},bad) : {S.within(_,v) == S.Fault{} : S.Value}
  {==}
