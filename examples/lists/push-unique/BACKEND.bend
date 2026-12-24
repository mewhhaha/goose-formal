import Base
import ./ArraySearch.bend as A
import ./Capture.bend as C
import ./Goose.bend as G
import ./RowRange.bend as D
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def turn() -> W.Code:
  A.loop_of(Target.code())

def payload(+arr: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Growable{0n,W.Column{0n,0n,W.Dword{},W.Unknown{}}}

def fields(+arr: List<&2,List<&2,Nat>>, +data: Nat) -> W.Slot:
  W.Entry{0n,0n,W.Inline{W.Rows{data,4n,payload(arr),arr}},W.Unknown{}}

# The locals of the loop, without the ones that every visit sets.
def scope(+arr: List<&2,List<&2,Nat>>, +v: Nat, +record: Nat, +data: Nat) -> W.Locals:
  W.SetAt{3n,W.Unknown{},W.SetAt{2n,W.RowBase{data,4n,payload(arr),arr},W.SetAt{10n,W.Long{S.rows(arr)},W.SetAt{9n,W.Long{0n},
    W.SetAt{8n,W.Rows{data,4n,payload(arr),arr},W.SetAt{2n,W.Mutable{record,0n,fields(arr,data)},Target.inputs(arr,v,record,data)}}}}}}

def visits(n: Nat, +arr: List<&2,List<&2,Nat>>, +v: Nat, +record: Nat, +data: Nat, +m: Nat, +i: Nat) ->
  A.Visits(n,turn(),9n,scope(arr,v,record,data),W.Editing{W.Saved{},fields(arr,data)},m,False{},arr,v,i):
  match n:
    case 0n: Unit{}
    case 1n+k:
      (A.missed(Nat.cmp(i,S.rows(arr)),Nat.is_lt(i,S.rows(arr)),Nat.is_eq(S.cell(S.row_at(arr,i),0n),v),D.next(i)),
       visits(k,arr,v,record,data,m,D.next(i)))

def Target.execution(arr,v,record,data,m):
  +arr = arr
  +v = v
  +record = record
  +data = data
  +m = m
  +n = S.rows(arr)
  +keep = A.owner(arr)
  +push = A.owner(S.extend_cells(arr,[S.Scalar{v}]))
  +got = D.run(1n+n,S.Modulo{m},False{},0n,n,arr,A.unique(v))
  +ran = W.search_list(1n+n,turn(),9n,W.Long{0n},scope(arr,v,record,data),W.Editing{W.Saved{},fields(arr,data)},m)
  +read = A.walk(1n+n,False{},C.inputs(arr,v),S.word(0n),S.Modulo{m})
  %Equal.sym(S.Value,ran,got,A.searched(1n+n,turn(),9n,scope(arr,v,record,data),W.Editing{W.Saved{},fields(arr,data)},m,False{},arr,v,0n,
      visits(1n+n,arr,v,record,data,m,0n))) :
    {A.branch(_,keep,A.pushes(n,push)) == S.choose(read,keep,push) : S.Value}
  %Equal.sym(S.Value,read,got,A.walked(1n+n,False{},S.Modulo{m},arr,v,0n,C.inputs(arr,v),{==},{==})) :
    {A.branch(got,keep,A.pushes(n,push)) == S.choose(_,keep,push) : S.Value}
  A.taken(got,keep,push,n)
