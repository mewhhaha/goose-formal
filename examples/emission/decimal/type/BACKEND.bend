import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalName.bend as N
import ./DecimalParts.bend as P
import ./Fields.bend as Fields
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def label() -> List<&2,Nat>:
  [103n,95n,116n]

def ended(+xs: List<&2,Nat>,+x: Nat,+header: Nat,+image: Nat,+m: Nat) -> W.Ended:
  +args = Target.inputs(xs,x,header,image)
  W.buffer_ended(Target.code(),W.get(args,0n),args,m)

# One run: the label is appended here and the number is left to its call.
def ran(+xs: List<&2,Nat>,+x: Nat,+header: Nat,+image: Nat,+m: Nat) ->
  {ended(xs,x,header,image,m) == N.ending(N.one(label(),x,header),Nil{}) : W.Ended}:
  {==}

def Target.execution(xs,x,header,image,m):
  +xs = xs
  +x = x
  +header = header
  +image = image
  +m = m
  +end = ended(xs,x,header,image,m)
  +answer : S.Atom = S.Buffer{xs,S.concat(label(),S.signed_digits(B.low(64n,x)))}
  +source = G.eval(C.tree(),C.inputs(xs,x),S.Modulo{m})
  %Equal.sym(S.Value,source,S.Good{answer},R.returned(C.tree(),C.inputs(xs,x),m,answer,L.emit(xs,x))) :
    {W.field_result_of(end,xs,m) == _ : S.Value}
  %Fields.empty(S.concat(label(),S.signed_digits(B.low(64n,x)))) : {W.field_result_of(end,xs,m) == P.result(xs,_) : S.Value}
  N.written(end,label(),x,header,Nil{},xs,m,ran(xs,x,header,image,m))
