import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Model.bend as M
import ./ReadMarks.bend as Marks
import ./RootKeys.bend as Keys
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def choose(+active: Bool, +a: Bool, +b: Bool, +marked: S.Atom, +old: S.Atom) ->
  {S.choose(S.bit(active),Marks.again(S.choose(S.choose(S.bit(a),S.bit(True{}),S.bit(b)),S.Good{marked},S.Good{old})),S.Good{old}) ==
   S.Good{Bool.pick(S.Atom,Bool.and(active,Bool.or(a,b)),marked,old)} : S.Value}:
  match active a b:
    case False{} _ _: {==}
    case True{} True{} _: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}

def branch(go: S.Value, +old: S.Atom, hit: Bool, row: List<&2,Nat>, +island: Nat, marked: S.Value) -> S.Value:
  S.choose(go,S.chain(S.within(hit,S.Good{S.Row{row}}),+v =>
    Marks.again(S.choose(S.binary(S.Or{},S.Exact{},
      S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v,1n)),S.word(island)),
      S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v,13n)),S.word(island))),marked,S.Good{old}))),S.Good{old})

def success(+xs: List<&2,List<&2,Nat>>, +island: Nat, +ys: List<&2,List<&2,Nat>>, +act: Nat, +dirty: Bool, +i: Nat,
        +valid: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},
        limits: {Bool.not(Z.high(32n,S.rows(xs))) == True{} : Bool} &
                {S.bit(Bool.not(Z.high(32n,S.rows(ys)))) == S.bit(True{}) : S.Value}) ->
  {M.run(xs,island,ys,act,dirty,i) == S.Good{L.final(xs,island,ys,act,dirty,i)} : S.Value}:
  (small,rest) = limits
  +n = S.rows(xs)
  +hit = Nat.is_lt(i,n)
  +row = S.row_at(xs,i)
  +marks = Bool.not(Z.high(32n,S.rows(ys)))
  +old = L.record(xs,island,ys,act,dirty)
  +out : S.Value = S.Good{L.final(xs,island,ys,act,dirty,i)}
  +change = Marks.write(S.Good{old},ys,n,i)
  +new = L.record(xs,island,S.replaced(L.ready(ys,n,i),i,0n,act),act,dirty)
  +go = L.active(act,dirty,i)
  +a = Cmp.is_gt(Z.compare32(act,0n))
  +b = Bool.not(dirty)
  +c = Cmp.is_gt(Z.compare(i,0n))
  %Equal.sym(S.Value,Marks.test(a,b,c),S.bit(go),Marks.tested(a,b,c)) : {branch(_,old,hit,row,island,change) == out : S.Value}
  %Equal.sym(Bool,hit,True{},valid) : {branch(S.bit(go),old,_,row,island,change) == out : S.Value}
  %Equal.sym(S.Value,change,S.Good{new},Marks.wrote(xs,island,ys,act,dirty,i,valid,small,Keys.holds(marks,rest))) :
    {branch(S.bit(go),old,True{},row,island,_) == out : S.Value}
  choose(go,Nat.is_eq(B.extend(31n,32n,S.cell(row,1n)),island),Nat.is_eq(B.extend(31n,32n,S.cell(row,13n)),island),new,old)

def entry(+xs: List<&2,List<&2,Nat>>, +island: Nat, +ys: List<&2,List<&2,Nat>>, +act: Nat, +dirty: Bool, +i: Nat,
          allowed: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} &
          {S.choose(S.bit(Bool.not(Z.high(32n,S.rows(xs)))),S.bit(Bool.not(Z.high(32n,S.rows(ys)))),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {M.run(xs,island,ys,act,dirty,i) == S.Good{L.final(xs,island,ys,act,dirty,i)} : S.Value}:
  (valid,limits) = allowed
  success(xs,island,ys,act,dirty,i,valid,Keys.split(Bool.not(Z.high(32n,S.rows(xs))),S.bit(Bool.not(Z.high(32n,S.rows(ys)))),limits))

def L.marked(xs,island,ys,act,dirty,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  entry(xs,island,ys,act,dirty,i,Keys.split(Nat.is_lt(i,S.rows(xs)),
    S.choose(S.bit(Bool.not(Z.high(32n,S.rows(xs)))),S.bit(Bool.not(Z.high(32n,S.rows(ys)))),S.bit(False{})),ok))

def Safety.total(xs,island,ys,act,dirty,i,ok):
  +xs = xs
  +island = island
  +ys = ys
  +act = act
  +dirty = dirty
  +i = i
  (L.final(xs,island,ys,act,dirty,i),L.marked(xs,island,ys,act,dirty,i,ok))

def Safety.satisfiable():
  ([[0n],[0n]],(0n,([],(1n,(False{},(1n,{==}))))))
