import Base
import ./ArraySearch.bend as A
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as M
import ./Requires.bend as Req
import ./RowBound.bend as H
import ./RowMatch.bend as F
import ./RowRange.bend as D
import ./Safety.bend as Safety
import ./SearchCounter.bend as Q
import ./Semantics.bend as S

def searched(n: Nat, +xs: List<&2,List<&2,Nat>>, +v: Nat, +i: Nat) ->
  {M.search(n,A.owner(xs),S.word(v),S.word(i)) == D.run(n,S.Exact{},False{},i,S.rows(xs),xs,A.unique(v)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +p : S.Policy = S.Exact{}
      +j = D.next(i)
      +inc = D.increment(p,i)
      +more = M.search(k,A.owner(xs),S.word(v),S.word(j))
      +tail = D.run(k,p,False{},j,S.rows(xs),xs,A.unique(v))
      +out = D.enter(False{},i,S.rows(xs),xs,A.unique(v),S.seq(inc,tail))
      %A.named(A.owner(xs),S.word(v),i,S.bind(inc,+a => M.search(k,A.owner(xs),S.word(v),a))) : {_ == out : S.Value}
      %Equal.sym(S.Value,S.bind(inc,+a => M.search(k,A.owner(xs),S.word(v),a)),S.seq(inc,more),
        Q.advance(i,p,+a => M.search(k,A.owner(xs),S.word(v),a))) : {A.turn(False{},A.owner(xs),S.word(v),i,_) == out : S.Value}
      %Equal.sym(S.Value,more,tail,searched(k,xs,v,j)) : {A.turn(False{},A.owner(xs),S.word(v),i,S.seq(inc,_)) == out : S.Value}
      A.visited(False{},xs,v,i,S.seq(inc,tail))

def L.push_unique(arr,v,ok):
  +arr = arr
  +v = v
  +n = S.rows(arr)
  +got = F.first(n,0n,n,arr,A.unique(v))
  +keep = A.owner(arr)
  +push = A.owner(S.extend_cells(arr,[S.Scalar{v}]))
  %Equal.sym(S.Value,M.search(1n+n,A.owner(arr),S.word(v),S.word(0n)),D.run(1n+n,S.Exact{},False{},0n,n,arr,A.unique(v)),searched(1n+n,arr,v,0n)) :
    {S.choose(_,keep,push) == S.put(0n,S.table(L.pushed(arr,v)),S.blank()) : S.Value}
  %Equal.sym(S.Value,D.run(1n+n,S.Exact{},False{},0n,n,arr,A.unique(v)),S.Good{got},H.bounded(False{},0n,n,arr,A.unique(v),Unit{},A.fits(arr,ok))) :
    {S.choose(_,keep,push) == S.put(0n,S.table(L.pushed(arr,v)),S.blank()) : S.Value}
  A.decided(got,arr,S.extend_cells(arr,[S.Scalar{v}]),A.answered(n,0n,n,arr,v))

def Safety.total(arr,v,ok):
  +arr = arr
  +v = v
  (S.Field{0n,S.Table{L.pushed(arr,v)},S.EmptyRecord{}},L.push_unique(arr,v,ok))

def Safety.satisfiable():
  ([],0n,{==})

def translation(+arr: List<&2,List<&2,Nat>>, +v: Nat) ->
  {M.run(arr,v) == G.eval(C.tree(),C.inputs(arr,v),S.Exact{}) : S.Value}:
  +n = S.rows(arr)
  +keep = A.owner(arr)
  +push = A.owner(S.extend_cells(arr,[S.Scalar{v}]))
  +got = D.run(1n+n,S.Exact{},False{},0n,n,arr,A.unique(v))
  +model = M.search(1n+n,A.owner(arr),S.word(v),S.word(0n))
  +read = A.walk(1n+n,False{},C.inputs(arr,v),S.word(0n),S.Exact{})
  %Equal.sym(S.Value,model,got,searched(1n+n,arr,v,0n)) : {S.choose(_,keep,push) == S.choose(read,keep,push) : S.Value}
  %Equal.sym(S.Value,read,got,A.walked(1n+n,False{},S.Exact{},arr,v,0n,C.inputs(arr,v),{==},{==})) :
    {S.choose(got,keep,push) == S.choose(_,keep,push) : S.Value}
  {==}
