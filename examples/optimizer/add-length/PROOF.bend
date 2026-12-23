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
import ./LengthRow.bend as Q
import ./LengthRowLaws.bend as P
import ./LengthRowSource.bend as Src

def translation(+xs: List<&2,List<&2,Nat>>, +n: Nat, +a: Nat, +f: Nat, +i: Bool, +b: Nat, +g: Nat, +j: Bool, +o: Bool, +s: Bool) ->
  {M.run(xs,n,a,f,i,b,g,j,o,s) == G.eval(C.tree(),C.inputs(xs,n,a,f,i,b,g,j,o,s),S.Exact{}) : S.Value}:
  Src.translation(xs,n,a,f,i,b,g,j,o,s)

def allowed(+xs: List<&2,List<&2,Nat>>, +n: Nat, +a: Nat, +f: Nat, +i: Bool, +b: Nat, +g: Nat, +j: Bool, +o: Bool, +s: Bool,
            ok: {G.eval(Req.entry(),C.inputs(xs,n,a,f,i,b,g,j,o,s),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {P.entry(L.relation(a,f,i,b,g,j,o,s),n,S.rows(xs)) == S.bit(True{}) : S.Value}:
  %Src.entry(A.negative(S.bits64(a)),A.negative(S.bits64(b)),Nat.is_eq(S.bits64(a),S.bits64(b)),Nat.is_eq(S.bits64(f),S.bits64(g))) :
    {S.choose(_,S.bit(True{}),F.room(n,S.rows(xs))) == S.bit(True{}) : S.Value}
  ok

def L.add(xs,n,a,f,i,b,g,j,o,s,ok):
  +xs = xs
  +n = n
  +a = a
  +f = f
  +i = i
  +b = b
  +g = g
  +j = j
  +o = o
  +s = s
  +l = L.relation(a,f,i,b,g,j,o,s)
  Equal.trans(S.Value,M.run(xs,n,a,f,i,b,g,j,o,s),Q.result(xs,n,l,S.Exact{}),Q.record(S.table(Q.after(xs,n,l)),Q.size(xs,n,l)),
    Src.model(xs,n,a,f,i,b,g,j,o,s),P.result(xs,n,l,allowed(xs,n,a,f,i,b,g,j,o,s,ok)))

def L.recorded(xs,n,a,f,i,b,g,j,o,s,named,ok):
  +xs = xs
  +n = n
  +a = a
  +f = f
  +i = i
  +b = b
  +g = g
  +j = j
  +o = o
  +s = s
  +ok = ok
  +l = L.relation(a,f,i,b,g,j,o,s)
  %Equal.sym(S.Value,M.run(xs,n,a,f,i,b,g,j,o,s),Q.record(S.table(Q.after(xs,n,l)),Q.size(xs,n,l)),L.add(xs,n,a,f,i,b,g,j,o,s,ok)) :
    {Q.holds(_,l) == True{} : Bool}
  P.recorded(xs,n,l,named,allowed(xs,n,a,f,i,b,g,j,o,s,ok))

def L.kept(xs,n,a,f,i,b,g,j,o,s,k,below,ok):
  +xs = xs
  +n = n
  +a = a
  +f = f
  +i = i
  +b = b
  +g = g
  +j = j
  +o = o
  +s = s
  +k = k
  +ok = ok
  +l = L.relation(a,f,i,b,g,j,o,s)
  +rows = Q.after(xs,n,l)
  %Equal.sym(S.Value,M.run(xs,n,a,f,i,b,g,j,o,s),Q.record(S.table(rows),Q.size(xs,n,l)),L.add(xs,n,a,f,i,b,g,j,o,s,ok)) :
    {Q.entry(_,k) == Some{S.row_at(xs,k)} : Maybe<&2,List<&2,Nat>>}
  %P.unchanged(Q.void(l),Bool.or(Q.known(xs,n,l),Q.full(n)),xs,n,Q.cells(l),k,below,allowed(xs,n,a,f,i,b,g,j,o,s,ok)) :
    {Some{S.row_at(rows,k)} == Some{_} : Maybe<&2,List<&2,Nat>>}
  {==}

def Safety.total(xs,n,a,f,i,b,g,j,o,s,ok):
  +xs = xs
  +n = n
  +a = a
  +f = f
  +i = i
  +b = b
  +g = g
  +j = j
  +o = o
  +s = s
  +l = L.relation(a,f,i,b,g,j,o,s)
  (S.Field{4n,S.Table{Q.after(xs,n,l)},S.Field{17n,S.Word{Q.size(xs,n,l)},S.EmptyRecord{}}},L.add(xs,n,a,f,i,b,g,j,o,s,ok))

def Safety.satisfiable():
  ([[1n,2n,0n,3n,4n,0n,1n,0n],[5n,2n,0n,3n,4n,0n,0n,0n]],1n,7n,2n,True{},3n,4n,False{},True{},False{},{==})
