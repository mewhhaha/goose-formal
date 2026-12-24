import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./LAWS.bend as L

import ./SlotAppend.bend as A
import ./SlotSafety.bend as F
import ./GuardRow.bend as Q
import ./GuardRowLaws.bend as P
import ./GuardRowSource.bend as Src

def translation(+xs: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +f: Nat, +r: Bool, +a: Nat, +s: Nat, +i: Bool) ->
  {M.run(xs,n,k,f,r,a,s,i) == G.eval(C.tree(),C.inputs(xs,n,k,f,r,a,s,i),S.Exact{}) : S.Value}:
  Src.translation(xs,n,k,f,r,a,s,i)

def allowed(+xs: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +f: Nat, +r: Bool, +a: Nat, +s: Nat, +i: Bool,
            ok: {G.eval(Req.entry(),C.inputs(xs,n,k,f,r,a,s,i),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {P.entry(L.guard(k,f,r,a,s,i),n,S.rows(xs)) == S.bit(True{}) : S.Value}:
  %Src.entered(n,S.bits64(k),S.bits64(a),S.bit(True{}),F.room(n,S.rows(xs))) : {_ == S.bit(True{}) : S.Value}
  ok

def L.add(xs,n,k,f,r,a,s,i,ok):
  +xs = xs
  +n = n
  +k = k
  +f = f
  +r = r
  +a = a
  +s = s
  +i = i
  +g = L.guard(k,f,r,a,s,i)
  Equal.trans(S.Value,M.run(xs,n,k,f,r,a,s,i),Q.result(xs,n,g,S.Exact{}),Q.record(S.table(Q.after(xs,n,g)),Q.size(xs,n,g)),
    Src.model(xs,n,k,f,r,a,s,i),P.result(xs,n,g,allowed(xs,n,k,f,r,a,s,i,ok)))

def L.recorded(xs,n,k,f,r,a,s,i,named,ok):
  +xs = xs
  +n = n
  +k = k
  +f = f
  +r = r
  +a = a
  +s = s
  +i = i
  +ok = ok
  +g = L.guard(k,f,r,a,s,i)
  %Equal.sym(S.Value,M.run(xs,n,k,f,r,a,s,i),Q.record(S.table(Q.after(xs,n,g)),Q.size(xs,n,g)),L.add(xs,n,k,f,r,a,s,i,ok)) :
    {Q.holds(_,g) == True{} : Bool}
  P.recorded(xs,n,g,named,allowed(xs,n,k,f,r,a,s,i,ok))

def L.kept(xs,n,k,f,r,a,s,i,j,below,ok):
  +xs = xs
  +n = n
  +k = k
  +f = f
  +r = r
  +a = a
  +s = s
  +i = i
  +j = j
  +ok = ok
  +g = L.guard(k,f,r,a,s,i)
  +rows = Q.after(xs,n,g)
  %Equal.sym(S.Value,M.run(xs,n,k,f,r,a,s,i),Q.record(S.table(rows),Q.size(xs,n,g)),L.add(xs,n,k,f,r,a,s,i,ok)) :
    {Q.entry(_,j) == Some{S.row_at(xs,j)} : Maybe<&2,List<&2,Nat>>}
  %P.unchanged(Q.absent(g,n),Q.known(xs,n,g),xs,n,Q.cells(g),j,below,allowed(xs,n,k,f,r,a,s,i,ok)) :
    {Some{S.row_at(rows,j)} == Some{_} : Maybe<&2,List<&2,Nat>>}
  {==}

def Safety.total(xs,n,k,f,r,a,s,i,ok):
  +xs = xs
  +n = n
  +k = k
  +f = f
  +r = r
  +a = a
  +s = s
  +i = i
  +g = L.guard(k,f,r,a,s,i)
  (S.Field{0n,S.Table{Q.after(xs,n,g)},S.Field{13n,S.Word{Q.size(xs,n,g)},S.EmptyRecord{}}},L.add(xs,n,k,f,r,a,s,i,ok))

def Safety.satisfiable():
  ([[1n,2n,0n,3n,4n,0n,0n],[5n,2n,0n,3n,4n,0n,0n]],1n,7n,2n,True{},3n,4n,False{},{==})
