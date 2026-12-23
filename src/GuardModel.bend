import Base
import ./BINDINGS.bend as N
import ./GuardCaller.bend as C
import ./GuardRule.bend as R
import ./SharedSize.bend as B
import ./GuardStart.bend as L
import ./GuardWalk.bend as W
import ./ImageRule.bend as I
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizePlan.bend as P

def seed(xs: List<&2,List<&2,Nat>>,+r: S.Value,+i: Nat,j: S.Value) -> S.Value:
  S.bind(j,+v => N.scan_walk(1n+S.rows(xs),r,S.word(i),
    S.apply(~S.pair,v,S.Good{S.Pair{S.Bit{False{}},S.Pair{S.Bit{False{}},S.Bit{True{}}}}})))

def scan(+xs: List<&2,List<&2,Nat>>,+i: Nat) -> C.Scan():
  pair => +r =>
    +d = S.apply(~S.column,S.member(r,5n),S.apply(~S.pair,S.word(i),S.word(3n)))
    seed(xs,r,i,S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,d,S.word(4n))))

def head(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+live: Bool,+inside: Bool,+j: Nat) ->
  {seed(xs,P.input(xs,ys),i,S.choose(S.bit(live),S.within(inside,S.word(j)),S.Fault{})) ==
   C.value(I.pick(live,I.pick(inside,R.walk(1n+S.rows(xs),xs,ys,i,S.link(True{},j),False{},False{}),None{}),None{})) : S.Value}:
  match live inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: W.model(1n+S.rows(xs),xs,ys,i,j,False{},False{})

def good(+xs: List<&2,List<&2,Nat>>,+i: Nat) -> C.Good(xs,i,scan(xs,i)):
  +ys =>
    +d = S.cell(S.row_at(ys,i),3n)
    +live = Nat.is_lt(i,S.rows(ys))
    +r = P.input(xs,ys)
    +v = L.first(xs,S.within(live,S.word(d)))
    +j = S.cell(S.row_at(xs,d),4n)
    +inside = Nat.is_lt(d,S.rows(xs))
    %Equal.sym(S.Value,v,S.choose(S.bit(live),S.within(inside,S.word(j)),S.Fault{}),L.row(xs,d,live)) :
      {seed(xs,r,i,_) == C.value(R.scan(xs,ys,i)) : S.Value}
    head(xs,ys,i,live,inside,j)

def query(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  N.width(P.input(xs,ys),S.word(i))

def body(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  C.run(False{},S.Exact{},xs,ys,i,query(xs,ys,i),scan(xs,i))

def projection(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.guard_model(P.input(xs,ys),S.word(i)) == body(xs,ys,i) : S.Value}:
  {==}

def raw(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.guard_model(P.input(xs,ys),S.word(i)) == R.result(S.Exact{},xs,ys,i) : S.Value}:
  Equal.trans(S.Value,N.guard_model(P.input(xs,ys),S.word(i)),body(xs,ys,i),R.result(S.Exact{},xs,ys,i),projection(xs,ys,i),
    C.normal(S.Exact{},xs,ys,i,query(xs,ys,i),scan(xs,i),
      B.classifies(1n+S.rows(ys),1n+S.rows(xs),xs,ys,i),good(xs,i)))

def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {N.guard_model(P.input(xs,ys),S.word64(id)) == R.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}:
  raw(xs,ys,S.bits64(id))
