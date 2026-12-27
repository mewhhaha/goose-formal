import Base
import ./ArraySearch.bend as A
import ./Capture.bend as C
import ./Goose.bend as G
import ./PairSearch.bend as P
import ./Signed.bend as Z
import ./RowRange.bend as D
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def turn() -> W.Code:
  P.loop_of(Target.code())

def payload() -> W.Slot:
  W.Growable{0n,W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},W.Unknown{}}}}

def fields(xs: List<&2,List<&2,Nat>>, data: Nat) -> W.Slot:
  W.Entry{0n,0n,W.Inline{W.Rows{data,8n,payload(),xs}},W.Unknown{}}

def state(xs: List<&2,List<&2,Nat>>, data: Nat) -> W.State:
  W.Editing{W.Enlarge{W.Draft{16n,[]}},fields(xs,data)}

# Slots six and seven are assigned anew on every visit.
def scope(+xs: List<&2,List<&2,Nat>>, x: Nat, y: Nat, +record: Nat, +data: Nat) -> W.Locals:
  W.SetAt{7n,W.Unknown{},W.SetAt{6n,W.Unknown{},W.SetAt{5n,W.RowBase{data,8n,payload(),xs},
    W.SetAt{12n,W.Long{S.rows(xs)},W.SetAt{11n,W.Long{0n},W.SetAt{10n,W.Rows{data,8n,payload(),xs},
    W.SetAt{5n,W.Mutable{record,0n,fields(xs,data)},W.SetAt{4n,W.Frame{0n},W.SetAt{4n,W.Frame{16n},
    W.SetAt{3n,W.Frame{0n},Target.inputs(xs,x,y,record,data)}}}}}}}}}}

def visits(n: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat, +record: Nat, +data: Nat, +m: Nat, +i: Nat) ->
  P.Visits(n,turn(),11n,scope(xs,x,y,record,data),state(xs,data),m,xs,x,y,i):
  match n:
    case 0n: Unit{}
    case 1n+k:
      +row = S.row_at(xs,i)
      (P.missed(Nat.cmp(i,S.rows(xs)),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(S.cell(row,0n),x),Nat.is_eq(S.cell(row,1n),y),D.next(i)),
       visits(k,xs,x,y,record,data,m,D.next(i)))

# The compiled guard jumps to the search when the second ID is nonnegative.
def admitted(a: Cmp, b: Cmp, +keep: S.Value, +got: S.Value, +push: S.Value, +n: Nat) ->
  {S.choose(S.bit(Cmp.is_lt(a)),keep,S.choose(S.bit(Cmp.is_ge(b)),A.branch(got,keep,A.pushes(n,push)),keep)) ==
   S.choose(S.choose(S.bit(Cmp.is_lt(a)),S.bit(True{}),S.bit(Cmp.is_lt(b))),keep,S.choose(got,keep,push)) : S.Value}:
  match a b:
    case LT{} _: {==}
    case EQ{} LT{}: {==}
    case GT{} LT{}: {==}
    case EQ{} EQ{}: A.taken(got,keep,push,n)
    case EQ{} GT{}: A.taken(got,keep,push,n)
    case GT{} EQ{}: A.taken(got,keep,push,n)
    case GT{} GT{}: A.taken(got,keep,push,n)

def Target.execution(xs,x,y,record,data,m):
  +xs = xs
  +x = x
  +y = y
  +record = record
  +data = data
  +m = m
  +n = S.rows(xs)
  +keep = A.owner(xs)
  +push = A.owner(S.extend_cells(xs,[S.Scalar{x},S.Scalar{y}]))
  +a = Z.compare32(x,0n)
  +b = Z.compare32(y,0n)
  +got = D.run(1n+n,S.Modulo{m},False{},0n,n,xs,P.key(x,y))
  +ran = W.search_list(1n+n,turn(),11n,W.Long{0n},scope(xs,x,y,record,data),state(xs,data),m)
  +read = P.walk(1n+n,C.inputs(xs,x,y),S.word(0n),S.Modulo{m})
  %Equal.sym(S.Value,ran,got,P.searched(1n+n,turn(),11n,scope(xs,x,y,record,data),state(xs,data),m,xs,x,y,0n,
      visits(1n+n,xs,x,y,record,data,m,0n))) :
    {S.choose(S.bit(Cmp.is_lt(a)),keep,S.choose(S.bit(Cmp.is_ge(b)),A.branch(_,keep,A.pushes(n,push)),keep)) ==
     S.choose(S.choose(S.bit(Cmp.is_lt(a)),S.bit(True{}),S.bit(Cmp.is_lt(b))),keep,S.choose(read,keep,push)) : S.Value}
  %Equal.sym(S.Value,read,got,P.walked(1n+n,S.Modulo{m},xs,x,y,0n,C.inputs(xs,x,y),{==},{==},{==})) :
    {S.choose(S.bit(Cmp.is_lt(a)),keep,S.choose(S.bit(Cmp.is_ge(b)),A.branch(got,keep,A.pushes(n,push)),keep)) ==
     S.choose(S.choose(S.bit(Cmp.is_lt(a)),S.bit(True{}),S.bit(Cmp.is_lt(b))),keep,S.choose(_,keep,push)) : S.Value}
  admitted(a,b,keep,got,push,n)
