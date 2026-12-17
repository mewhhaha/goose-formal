import Base
import ./OperatorKey.bend as K
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S

def source(+xs: List<&2,List<&2,Nat>>, +op: Nat, +left: Nat, +right: Nat) ->
  {Model.run(xs,op,left,right) == K.program(0n,xs,op,left,right) : S.Value}:
  {==}

def L.buckets(xs,op,left,right):
  +xs = xs
  +op = op
  +left = left
  +right = right
  %Equal.sym(S.Value,Model.run(xs,op,left,right),K.program(0n,xs,op,left,right),source(xs,op,left,right)) :
    {_ == S.Good{K.result(0n,xs,op,left,right)} : S.Value}
  K.correct(0n,xs,op,left,right)

def Safety.total(xs,op,left,right):
  +xs = xs
  +op = op
  +left = left
  +right = right
  (K.result(0n,xs,op,left,right),L.buckets(xs,op,left,right))
