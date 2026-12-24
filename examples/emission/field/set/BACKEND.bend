import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalCaller.bend as Caller
import ./DecimalField.bend as F
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Parts.bend as Parts
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def calls(+id: Nat,+header: Nat) -> F.Calls:
  F.Pending{B.low(64n,id),header,L.front(),F.NoneLeft{}}

# The word of the call is already reduced to 64 bits. The code joins
# the text from the left, the law from the right.
def meaning(+id: Nat,+header: Nat) -> {S.concat(F.text(calls(id,header)),L.last()) == L.text(id) : List<&2,Nat>}:
  +v = B.low(64n,id)
  +digits = S.signed_digits(v)
  %Equal.sym(Nat,B.low(64n,v),v,P.masked(64n,id)) :
    {S.concat(S.concat(L.front(),S.signed_digits(_)),L.last()) == L.text(id) : List<&2,Nat>}
  Equal.sym(List<&2,Nat>,L.text(id),S.concat(S.concat(L.front(),digits),L.last()),Parts.assoc(L.front(),digits,L.last()))

# One run: the literal is appended here and the number is left to its call, and
# then the equals sign is appended.
def ran(+xs: List<&2,Nat>,+id: Nat,+record: Nat,+data: Nat,+header: Nat,+image0: Nat,+image1: Nat,+m: Nat) ->
  {W.field_ended(Target.code(),Target.inputs(xs,id,record,data,header,image0,image1),m,68n) ==
   W.Ended{F.slots(Target.writer0(),calls(id,header)),P.result(Nil{},L.last())} : W.Ended}:
  {==}

def appended(+xs: List<&2,Nat>,+id: Nat,+record: Nat,+data: Nat,+header: Nat,+image0: Nat,+image1: Nat,+m: Nat) ->
  {W.field_writer(Target.code(),Target.inputs(xs,id,record,data,header,image0,image1),m,68n) ==
   P.result(xs,S.concat(F.text(calls(id,header)),L.last())) : S.Value}:
  F.finished(W.field_ended(Target.code(),Target.inputs(xs,id,record,data,header,image0,image1),m,68n),
    calls(id,header),Target.writer0(),L.last(),xs,m,ran(xs,id,record,data,header,image0,image1,m),Caller.written(calls(id,header),m))

def Target.execution(xs,id,record,data,header,image0,image1,m):
  +xs = xs
  +id = id
  +record = record
  +data = data
  +header = header
  +image0 = image0
  +image1 = image1
  +m = m
  +answer : S.Atom = S.Buffer{xs,L.text(id)}
  +source = G.eval(C.tree(),C.inputs(xs,id),S.Modulo{m})
  %Equal.sym(S.Value,source,S.Good{answer},R.returned(C.tree(),C.inputs(xs,id),m,answer,L.emit(xs,id))) :
    {W.field_writer(Target.code(),Target.inputs(xs,id,record,data,header,image0,image1),m,68n) == _ : S.Value}
  %meaning(id,header) :
    {W.field_writer(Target.code(),Target.inputs(xs,id,record,data,header,image0,image1),m,68n) == P.result(xs,_) : S.Value}
  appended(xs,id,record,data,header,image0,image1,m)
