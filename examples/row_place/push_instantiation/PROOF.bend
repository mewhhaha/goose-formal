import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./RowPlace.bend as P

def translation(+xs: List<&2,List<&2,Nat>>, +n: Nat, +a: Nat, +b: Nat) ->
  {M.run(xs,n,a,b) == G.eval(C.tree(),C.inputs(xs,n,a,b),S.Exact{}) : S.Value}:
  +reuse = P.spare(n,S.rows(xs))
  +row : List<&2,Nat> = [S.bits64(a),S.bits64(b)]
  +cells : List<&2,S.Cell> = [S.Scalar{S.bits64(a)},S.Scalar{S.bits64(b)}]
  +v = S.put_row(xs,n,row)
  +w = S.table(S.extend_cells(xs,cells))
  +r = L.record(S.table(xs),S.word(n))
  +two = S.choose(S.bit(reuse),S.update(v,r,49n),S.update(w,r,49n))
  %P.branch(reuse,v,w,r,49n) : {P.raised(two,50n,S.Exact{}) == P.raised(_,50n,S.Exact{}) : S.Value}
  {==}

def counted(+t: List<&2,List<&2,Nat>>, +n: Nat,
            next: {S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)) == S.word(S.sum(64n,n,1n)) : S.Value}) ->
  {P.raised(L.record(S.table(t),S.word(n)),50n,S.Exact{}) == L.record(S.table(t),S.word(S.sum(64n,n,1n))) : S.Value}:
  %Equal.sym(S.Value,S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)),S.word(S.sum(64n,n,1n)),next) :
    {S.update(_,L.record(S.table(t),S.word(n)),50n) == L.record(S.table(t),S.word(S.sum(64n,n,1n))) : S.Value}
  {==}

def written(+order: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +n: Nat,
            next: {S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)) == S.word(S.sum(64n,n,1n)) : S.Value}) ->
  {P.raised(S.choose(S.bit(Cmp.is_lt(order)),S.update(S.within(Cmp.is_lt(order),S.table(ys)),L.record(S.table(xs),S.word(n)),49n),
     L.record(S.table(zs),S.word(n))),50n,S.Exact{}) ==
   L.record(S.table(Bool.pick(List<&2,List<&2,Nat>>,Cmp.is_lt(order),ys,zs)),S.word(S.sum(64n,n,1n))) : S.Value}:
  match order:
    case LT{}: counted(ys,n,next)
    case EQ{}: counted(zs,n,next)
    case GT{}: counted(zs,n,next)

def settled(+xs: List<&2,List<&2,Nat>>, +n: Nat, +a: Nat, +b: Nat, fits: P.Fits(n,S.rows(xs))) ->
  {M.run(xs,n,a,b) == L.record(S.table(P.placed(xs,n,[S.Scalar{S.bits64(a)},S.Scalar{S.bits64(b)}])),S.word(S.sum(64n,n,1n))) : S.Value}:
  (reuse,rest) = fits
  (safe,le) = rest
  +row : List<&2,Nat> = [S.bits64(a),S.bits64(b)]
  +cells : List<&2,S.Cell> = [S.Scalar{S.bits64(a)},S.Scalar{S.bits64(b)}]
  +order = Nat.cmp(n,S.rows(xs))
  +zs = S.extend_cells(xs,cells)
  +ys = P.over(xs,n,row)
  +out = L.record(S.table(Bool.pick(List<&2,List<&2,Nat>>,Cmp.is_lt(order),ys,zs)),S.word(S.sum(64n,n,1n)))
  +old = S.put_row(xs,n,row)
  %Equal.sym(S.Value,old,S.within(Cmp.is_lt(order),S.table(ys)),P.put(xs,n,S.bits64(a),[S.bits64(b)])) :
    {P.raised(S.choose(S.bit(P.spare(n,S.rows(xs))),S.update(_,L.record(S.table(xs),S.word(n)),49n),
       L.record(S.table(zs),S.word(n))),50n,S.Exact{}) == out : S.Value}
  %Equal.sym(Bool,P.spare(n,S.rows(xs)),Cmp.is_lt(order),reuse) :
    {P.raised(S.choose(S.bit(_),S.update(S.within(Cmp.is_lt(order),S.table(ys)),L.record(S.table(xs),S.word(n)),49n),
       L.record(S.table(zs),S.word(n))),50n,S.Exact{}) == out : S.Value}
  written(order,xs,ys,zs,n,P.increment(n,safe))

def L.push(xs,n,a,b,ok):
  +xs = xs
  +n = n
  settled(xs,n,a,b,P.fits(n,S.rows(xs),ok))

def Safety.total(xs,n,a,b,ok):
  +xs = xs
  +n = n
  +a = a
  +b = b
  (S.Field{49n,S.Table{P.placed(xs,n,[S.Scalar{S.bits64(a)},S.Scalar{S.bits64(b)}])},S.Field{50n,S.Word{S.sum(64n,n,1n)},S.EmptyRecord{}}},
   L.push(xs,n,a,b,ok))

def Safety.satisfiable():
  ([[5n,6n]],0n,7n,8n,{==})
