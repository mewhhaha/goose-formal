import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./RootMachine.bend as R
import ./Wasm.bend as W
import ./Target.bend as Target

def fields(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat) -> W.Slot:
  W.Entry{164n,11n,W.Inline{W.Rows{a,4n,W.Growable{164n,W.Column{0n,0n,W.Dword{},W.Unknown{}}},xs}},
  W.Entry{188n,12n,W.Inline{W.Rows{b,4n,W.Growable{188n,W.Column{0n,0n,W.Dword{},W.Unknown{}}},ys}},W.Unknown{}}}

def Target.execution(xs,ys,value,root,record,a,b,m):
  +xs = xs
  +ys = ys
  +value = value
  +root = root
  +record = record
  +a = a
  +b = b
  +m = m
  +i = S.bits64(value)
  +j = S.difference(64n,S.difference(64n,0n,i),1n)
  +old = fields(xs,ys,a,b)
  +entry = Target.inputs(xs,ys,value,root,record,a,b)
  +nodes : W.Locals = W.SetAt{14n,W.Long{S.sum(64n,i,1n)},W.SetAt{3n,W.Mutable{record,164n,old},W.SetAt{3n,W.Mutable{record,164n,old},entry}}}
  +symbols : W.Locals = W.SetAt{15n,W.Long{S.sum(64n,j,1n)},W.SetAt{3n,W.Mutable{record,188n,old},W.SetAt{3n,W.Mutable{record,188n,old},W.SetAt{14n,W.Long{j},entry}}}}
  R.dispatch(xs,ys,i,j,B.low(32n,S.bits64(root)),nodes,symbols,m,Z.compare(i,0n))
