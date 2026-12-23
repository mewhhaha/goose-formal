import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalCaller.bend as Caller
import ./DecimalField.bend as F
import ./DecimalParts.bend as P
import ./Fields.bend as Fields
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def calls(+slot: Nat,+header: Nat) -> F.Calls:
  F.Pending{B.low(64n,slot),header,L.base(),F.NoneLeft{}}

def slotted(+slot: Nat) -> List<&2,Nat>:
  S.concat(L.base(),S.signed_digits(B.low(64n,slot)))

# The word of the call is already reduced to 64 bits, and nothing
# follows the number.
def meaning(+slot: Nat,+header: Nat) -> {S.concat(F.text(calls(slot,header)),Nil{}) == slotted(slot) : List<&2,Nat>}:
  +v = B.low(64n,slot)
  %Equal.sym(List<&2,Nat>,S.concat(F.text(calls(slot,header)),Nil{}),F.text(calls(slot,header)),
     Fields.empty(F.text(calls(slot,header)))) : {_ == slotted(slot) : List<&2,Nat>}
  %Equal.sym(Nat,B.low(64n,v),v,P.masked(64n,slot)) :
    {S.concat(L.base(),S.signed_digits(_)) == slotted(slot) : List<&2,Nat>}
  {==}

# One run: the literal is appended here and the number is left to its call.
def ran(+xs: List<&2,Nat>,+slot: Nat,+record: Nat,+data: Nat,+header: Nat,+image: Nat,+m: Nat) ->
  {W.field_ended(Target.code(),Target.inputs(xs,slot,record,data,header,image),m,71n) ==
   W.Ended{F.slots(Target.writer0(),calls(slot,header)),P.result(Nil{},Nil{})} : W.Ended}:
  {==}

def appended(+xs: List<&2,Nat>,+slot: Nat,+record: Nat,+data: Nat,+header: Nat,+image: Nat,+m: Nat) ->
  {W.field_writer(Target.code(),Target.inputs(xs,slot,record,data,header,image),m,71n) ==
   P.result(xs,S.concat(F.text(calls(slot,header)),Nil{})) : S.Value}:
  F.finished(W.field_ended(Target.code(),Target.inputs(xs,slot,record,data,header,image),m,71n),
    calls(slot,header),Target.writer0(),Nil{},xs,m,ran(xs,slot,record,data,header,image,m),Caller.written(calls(slot,header),m))

def Target.execution(xs,slot,record,data,header,image,m):
  +xs = xs
  +slot = slot
  +record = record
  +data = data
  +header = header
  +image = image
  +m = m
  +answer : S.Atom = S.Buffer{xs,slotted(slot)}
  +source = G.eval(C.tree(),C.inputs(xs,slot),S.Modulo{m})
  %Equal.sym(S.Value,source,S.Good{answer},R.returned(C.tree(),C.inputs(xs,slot),m,answer,L.emit(xs,slot))) :
    {W.field_writer(Target.code(),Target.inputs(xs,slot,record,data,header,image),m,71n) == _ : S.Value}
  %meaning(slot,header) :
    {W.field_writer(Target.code(),Target.inputs(xs,slot,record,data,header,image),m,71n) == P.result(xs,_) : S.Value}
  appended(xs,slot,record,data,header,image,m)
