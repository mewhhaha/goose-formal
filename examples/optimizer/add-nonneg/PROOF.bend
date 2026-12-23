import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./SlotCalls.bend as N

import ./DownSweep.bend as DS
import ./RowBound.bend as H
import ./SlotAppend.bend as A
import ./SlotLaws.bend as P
import ./SlotSource.bend as Src

def translation(+xs: List<&2,List<&2,Nat>>, +n: Nat, +key: Nat) ->
  {M.run(xs,n,key) == G.eval(C.tree(),C.inputs(xs,n,key),S.Exact{}) : S.Value}:
  Src.translation(xs,n,key)

def L.add(xs,n,key,ok):
  +xs = xs
  +n = n
  +key = key
  +x = S.bits64(key)
  Equal.trans(S.Value,M.run(xs,n,key),A.body(xs,n,x,DS.start(xs,n,x,S.Exact{}),S.Exact{}),
    A.record(S.table(A.after(xs,n,x)),A.size(xs,n,x)),Src.exact(xs,n,key),P.result(xs,n,x,ok))

def L.recorded(xs,n,key,valid,space,ok):
  +xs = xs
  +n = n
  +key = key
  +ok = ok
  +x = S.bits64(key)
  +out = A.record(S.table(A.after(xs,n,x)),A.size(xs,n,x))
  %Equal.sym(S.Value,M.run(xs,n,key),out,L.add(xs,n,key,ok)) : {A.holds(_,x) == True{} : Bool}
  P.recorded(xs,n,x,valid,space,ok)

def L.kept(xs,n,key,i,below,ok):
  +xs = xs
  +n = n
  +key = key
  +i = i
  +ok = ok
  +x = S.bits64(key)
  +rows = A.after(xs,n,x)
  %Equal.sym(S.Value,M.run(xs,n,key),A.record(S.table(rows),A.size(xs,n,x)),L.add(xs,n,key,ok)) :
    {A.entry(_,i) == Some{S.row_at(xs,i)} : Maybe<&2,List<&2,Nat>>}
  %P.unchanged(A.negative(x),A.full(n),DS.any(n,xs,x),xs,n,x,i,H.less(i,n,below),ok) :
    {Some{S.row_at(rows,i)} == Some{_} : Maybe<&2,List<&2,Nat>>}
  {==}

def Safety.total(xs,n,key,ok):
  +xs = xs
  +n = n
  +key = key
  +x = S.bits64(key)
  +out = A.after(xs,n,x)
  (S.Field{1n,S.Table{out},S.Field{14n,S.Word{A.size(xs,n,x)},S.EmptyRecord{}}},L.add(xs,n,key,ok))

def Safety.satisfiable():
  ([[5n],[9n]],1n,7n,{==})

def Safety.calls(xs,n,key,ok):
  N.calls(xs,n,key,ok)
