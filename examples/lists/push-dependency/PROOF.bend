import Base
import ./ArraySearch.bend as A
import ./Capture.bend as C
import ./Goose.bend as G
import ./PairSearch.bend as P
import ./RowChoice.bend as Ch
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Model.bend as M
import ./Requires.bend as Req
import ./RowBound.bend as H
import ./RowMatch.bend as F
import ./RowRange.bend as D
import ./Safety.bend as Safety
import ./Semantics.bend as S

def searched(n: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat, +i: Nat) ->
  {M.search(n,A.owner(xs),S.word(x),S.word(y),S.word(i)) == D.run(n,S.Exact{},False{},i,S.rows(xs),xs,P.key(x,y)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +p : S.Policy = S.Exact{}
      +j = D.next(i)
      +inc = D.increment(p,i)
      +more = M.search(k,A.owner(xs),S.word(x),S.word(y),S.word(j))
      +tail = D.run(k,p,False{},j,S.rows(xs),xs,P.key(x,y))
      +out = D.enter(False{},i,S.rows(xs),xs,P.key(x,y),S.seq(inc,tail))
      %P.named(A.owner(xs),S.word(x),S.word(y),i,S.bind(inc,+a => M.search(k,A.owner(xs),S.word(x),S.word(y),a))) : {_ == out : S.Value}
      %Equal.sym(S.Value,S.bind(inc,+a => M.search(k,A.owner(xs),S.word(x),S.word(y),a)),S.seq(inc,more),
        A.advance(i,p,+a => M.search(k,A.owner(xs),S.word(x),S.word(y),a))) : {P.turn(A.owner(xs),S.word(x),S.word(y),i,_) == out : S.Value}
      %Equal.sym(S.Value,more,tail,searched(k,xs,x,y,j)) : {P.turn(A.owner(xs),S.word(x),S.word(y),i,S.seq(inc,_)) == out : S.Value}
      P.visited(xs,x,y,i,S.seq(inc,tail))

def guard(a: Bool, b: Bool) -> S.Value:
  S.choose(S.bit(a),S.bit(True{}),S.bit(b))

def decided(+a: Bool, +b: Bool, +got: S.Atom,
            +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, flag: Ch.bit(got)) ->
  {S.choose(guard(a,b),A.owner(xs),S.choose(S.Good{got},A.owner(xs),A.owner(ys))) ==
   A.owner(Bool.pick(List<&2,List<&2,Nat>>,Bool.or(a,Bool.or(b,Ch.flag(got))),xs,ys)) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: A.decided(got,xs,ys,flag)

def L.push_dependency(xs,x,y,ok):
  +xs = xs
  +x = x
  +y = y
  +n = S.rows(xs)
  +a = Cmp.is_lt(Z.compare32(x,0n))
  +b = Cmp.is_lt(Z.compare32(y,0n))
  +got = F.first(n,0n,n,xs,P.key(x,y))
  +keep = A.owner(xs)
  +push = A.owner(S.extend_cells(xs,[S.Scalar{x},S.Scalar{y}]))
  +result = A.owner(L.pushed(xs,x,y))
  +walk = D.run(1n+n,S.Exact{},False{},0n,n,xs,P.key(x,y))
  %Equal.sym(S.Value,M.search(1n+n,keep,S.word(x),S.word(y),S.word(0n)),walk,searched(1n+n,xs,x,y,0n)) :
    {S.choose(guard(a,b),keep,S.choose(_,keep,push)) == result : S.Value}
  %Equal.sym(S.Value,walk,S.Good{got},H.bounded(False{},0n,n,xs,P.key(x,y),Unit{},A.fits(xs,ok))) :
    {S.choose(guard(a,b),keep,S.choose(_,keep,push)) == result : S.Value}
  decided(a,b,got,xs,S.extend_cells(xs,[S.Scalar{x},S.Scalar{y}]),Ch.predicate(n,0n,n,xs,0n,x,F.Equals{1n,y}))

def Safety.total(xs,x,y,ok):
  +xs = xs
  +x = x
  +y = y
  (S.Field{0n,S.Table{L.pushed(xs,x,y)},S.EmptyRecord{}},L.push_dependency(xs,x,y,ok))

def Safety.satisfiable():
  ([],0n,0n,{==})

def translation(+xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat) ->
  {M.run(xs,x,y) == G.eval(C.tree(),C.inputs(xs,x,y),S.Exact{}) : S.Value}:
  +n = S.rows(xs)
  +skip = guard(Cmp.is_lt(Z.compare32(x,0n)),Cmp.is_lt(Z.compare32(y,0n)))
  +keep = A.owner(xs)
  +push = A.owner(S.extend_cells(xs,[S.Scalar{x},S.Scalar{y}]))
  +got = D.run(1n+n,S.Exact{},False{},0n,n,xs,P.key(x,y))
  +model = M.search(1n+n,keep,S.word(x),S.word(y),S.word(0n))
  +env : G.Env = C.inputs(xs,x,y)
  +read = P.walk(1n+n,env,S.word(0n),S.Exact{})
  %Equal.sym(S.Value,model,got,searched(1n+n,xs,x,y,0n)) :
    {S.choose(skip,keep,S.choose(_,keep,push)) == S.choose(skip,keep,S.choose(read,keep,push)) : S.Value}
  %Equal.sym(S.Value,read,got,P.walked(1n+n,S.Exact{},xs,x,y,0n,env,{==},{==},{==})) :
    {S.choose(skip,keep,S.choose(got,keep,push)) == S.choose(skip,keep,S.choose(_,keep,push)) : S.Value}
  {==}
