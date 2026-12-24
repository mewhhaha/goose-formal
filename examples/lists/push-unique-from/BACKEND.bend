import Base
import ./ArraySearch.bend as A
import ./Capture.bend as C
import ./Goose.bend as G
import ./PROOF.bend as P
import ./RowRange.bend as D
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def turn() -> W.Code:
  A.loop_of(Target.code())

def payload() -> W.Slot:
  W.Growable{0n,W.Column{0n,0n,W.Word{},W.Unknown{}}}

def fields(+res: List<&2,List<&2,Nat>>, +data: Nat) -> W.Slot:
  W.Entry{0n,0n,W.Inline{W.Rows{data,8n,payload(),res}},W.Unknown{}}

# The locals of the loop, without the ones that every visit sets.
def scope(+res: List<&2,List<&2,Nat>>, +s: Nat, +v: Nat, +record: Nat, +data: Nat) -> W.Locals:
  W.SetAt{6n,W.Unknown{},W.SetAt{5n,W.Long{S.rows(res)},W.SetAt{7n,W.RowBase{data,8n,payload(),res},W.SetAt{5n,W.Rows{data,8n,payload(),res},
    W.SetAt{7n,W.Mutable{record,0n,fields(res,data)},W.SetAt{4n,W.Long{S.rows(res)},W.SetAt{7n,W.Mutable{record,0n,fields(res,data)},W.SetAt{3n,W.Long{s},
    W.SetAt{2n,W.Long{v},W.SetAt{1n,W.Long{s},W.SetAt{0n,W.Mutable{record,0n,fields(res,data)},W.BaseLocals{}}}}}}}}}}}}

def visits(n: Nat, +res: List<&2,List<&2,Nat>>, +s: Nat, +v: Nat, +record: Nat, +data: Nat, +m: Nat, +i: Nat) ->
  A.Visits(n,turn(),3n,scope(res,s,v,record,data),W.Editing{W.Saved{},fields(res,data)},m,True{},res,v,i):
  match n:
    case 0n: Unit{}
    case 1n+k:
      (A.guarded(D.compare(True{},i,S.rows(res)),Nat.cmp(i,S.rows(res)),Nat.is_eq(S.cell(S.row_at(res,i),0n),v),D.next(i)),
       visits(k,res,s,v,record,data,m,D.next(i)))


# The run for any two 64-bit patterns.
def ran(+res: List<&2,List<&2,Nat>>, +s: Nat, +v: Nat, +record: Nat, +data: Nat, +m: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(D.compare(True{},s,S.rows(res)))),A.pushes(S.rows(res),A.owner(S.extend_cells(res,[S.Scalar{v}]))),
     A.branch(W.search_list(1n+S.rows(res),turn(),3n,W.Long{s},scope(res,s,v,record,data),W.Editing{W.Saved{},fields(res,data)},m),
       A.owner(res),A.pushes(S.rows(res),A.owner(S.extend_cells(res,[S.Scalar{v}]))))) ==
   S.choose(A.walk(1n+S.rows(res),True{},P.patterns(s,v,res),S.word(s),S.Modulo{m}),A.owner(res),A.owner(S.extend_cells(res,[S.Scalar{v}]))) : S.Value}:
  +n = S.rows(res)
  +keep = A.owner(res)
  +push = A.owner(S.extend_cells(res,[S.Scalar{v}]))
  +past = S.bit(Cmp.is_ge(D.compare(True{},s,n)))
  +got = D.run(1n+n,S.Modulo{m},True{},s,n,res,A.unique(v))
  +found = W.search_list(1n+n,turn(),3n,W.Long{s},scope(res,s,v,record,data),W.Editing{W.Saved{},fields(res,data)},m)
  +read = A.walk(1n+n,True{},P.patterns(s,v,res),S.word(s),S.Modulo{m})
  %Equal.sym(S.Value,found,got,A.searched(1n+n,turn(),3n,scope(res,s,v,record,data),W.Editing{W.Saved{},fields(res,data)},m,True{},res,v,s,
      visits(1n+n,res,s,v,record,data,m,s))) :
    {S.choose(past,A.pushes(n,push),A.branch(_,keep,A.pushes(n,push))) == S.choose(read,keep,push) : S.Value}
  %Equal.sym(S.Value,read,got,A.walked(1n+n,True{},S.Modulo{m},res,v,s,P.patterns(s,v,res),{==},{==})) :
    {S.choose(past,A.pushes(n,push),A.branch(got,keep,A.pushes(n,push))) == S.choose(_,keep,push) : S.Value}
  A.rotated(D.compare(True{},s,n),Nat.is_lt(s,n),Nat.is_eq(S.cell(S.row_at(res,s),0n),v),
    D.run(n,S.Modulo{m},True{},D.next(s),n,res,A.unique(v)),keep,push,n)

def Target.execution(res,start,packed,record,data,m):
  ran(res,S.bits64(start),S.bits64(packed),record,data,m)
