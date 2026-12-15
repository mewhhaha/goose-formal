import Base
import ./Bounds.bend as A
import ./ByteScan.bend as E
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./Token.bend as T
import ./Window.bend as V

def absent() -> V.Range:
  V.whole(Nil{})

def part(data: List<&2,Nat>, +row: List<&2,Nat>) -> V.Range:
  V.Part{T.start(row),Nat.sub(T.stop(row),T.start(row)),data}

def selected(data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> V.Range:
  Bool.pick(V.Range,T.missing(i,S.rows(xs)),absent(),part(data,S.row_at(xs,i)))

def same(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +i: Nat, ys: List<&2,Nat>) -> S.Value:
  S.within(T.valid(data,xs,i),S.bit(V.same(selected(data,xs,i),V.whole(ys))))

def take(data: List<&2,Nat>, +v: S.Value) -> S.Value:
  S.apply(~S.subview,S.view(data),S.apply(~S.pair,S.widen32(S.member(v,1n)),S.widen32(S.member(v,2n))))

def row(inside: Bool, r: List<&2,Nat>) -> S.Value:
  S.within(inside,S.Good{S.Row{r}})

def token(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  row(Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i))

def input(lo: Bool, hi: Bool, a: V.Range) ->
  E.Input(S.within(hi,S.within(lo,V.view(a)))):
  match lo hi:
    case True{} True{}:
      Unit{}
    case True{} False{}:
      Unit{}
    case False{} True{}:
      Unit{}
    case False{} False{}:
      Unit{}

def argument(+data: List<&2,Nat>, inside: Bool, +r: List<&2,Nat>) ->
  E.Input(take(data,row(inside,r))):
  match inside:
    case True{}:
      input(Nat.is_le(T.start(r),T.stop(r)),Nat.is_le(T.stop(r),S.count(data)),part(data,r))
    case False{}:
      Unit{}

def restore(lo: Nat, hi: Nat, ordered: A.Truth(Nat.is_le(lo,hi))) ->
  {Nat.add(lo,Nat.sub(hi,lo)) == hi : Nat}:
  match lo hi:
    case 0n 0n:
      {==}
    case 0n 1n+n:
      {==}
    case 1n+i 0n:
      match ordered:
    case 1n+i 1n+j:
      %restore(i,j,ordered) : {1n+Nat.add(i,Nat.sub(j,i)) == 1n+_ : Nat}
      {==}

def fit(+lo: Nat, +hi: Nat, +n: Nat, p: A.Truth(Nat.is_le(lo,hi)) & A.Truth(Nat.is_le(hi,n))) ->
  A.Truth(Nat.is_le(Nat.add(lo,Nat.sub(hi,lo)),n)):
  (order,bound) = p
  %Equal.sym(Nat,Nat.add(lo,Nat.sub(hi,lo)),hi,restore(lo,hi,order)) : A.Truth(Nat.is_le(_,n))
  bound

def valid(+data: List<&2,Nat>, +r: List<&2,Nat>, ok: A.Truth(T.fits(r,S.count(data)))) ->
  V.Valid(part(data,r)):
  fit(T.start(r),T.stop(r),S.count(data),
    Q.split(Nat.is_le(T.start(r),T.stop(r)),Nat.is_le(T.stop(r),S.count(data)),ok))

def bounded(+ok: Bool, +a: V.Range, +b: V.Range, proof: A.Truth(ok) -> V.Valid(a), fit: V.Valid(b)) ->
  {E.plain(S.within(ok,V.view(a)),V.view(b)) == S.within(ok,S.bit(V.same(a,b))) : S.Value}:
  match ok:
    case True{}:
      V.compare(a,b,proof(Unit{}),fit)
    case False{}:
      {==}

def compare(+data: List<&2,Nat>, +r: List<&2,Nat>, +b: V.Range, fit: V.Valid(b)) ->
  {E.plain(take(data,S.Good{S.Row{r}}),V.view(b)) ==
   S.within(T.fits(r,S.count(data)),S.bit(V.same(part(data,r),b))) : S.Value}:
  +a = part(data,r)
  +ok = T.fits(r,S.count(data))
  %Equal.sym(S.Value,take(data,S.Good{S.Row{r}}),S.within(ok,V.view(a)),
    T.range(Nat.is_le(T.start(r),T.stop(r)),Nat.is_le(T.stop(r),S.count(data)),V.view(a))) :
    {E.plain(_,V.view(b)) == S.within(ok,S.bit(V.same(a,b))) : S.Value}
  bounded(ok,a,b,p => valid(data,r,p),fit)

def paths(+neg: Bool, +past: Bool, +inside: Bool, +data: List<&2,Nat>, +r: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {S.choose(T.logic(neg,past),E.plain(S.view(Nil{}),S.view(ys)),
    S.seq(row(inside,r),E.plain(take(data,row(inside,r)),S.view(ys)))) ==
   S.within(Bool.or(Bool.or(neg,past),Bool.and(inside,T.fits(r,S.count(data)))),
     S.bit(V.same(Bool.pick(V.Range,Bool.or(neg,past),absent(),part(data,r)),V.whole(ys)))) : S.Value}:
  match neg past inside:
    case True{} _ _:
      V.compare(absent(),V.whole(ys),Unit{},V.valid(ys))
    case False{} True{} _:
      V.compare(absent(),V.whole(ys),Unit{},V.valid(ys))
    case False{} False{} False{}:
      {==}
    case False{} False{} True{}:
      compare(data,r,V.whole(ys),V.valid(ys))

def merge(+flag: S.Value, +r: S.Value, +invalid: S.Value, +valid: S.Value, +yes: S.Value, +no: S.Value,
          +result: S.Value, missing: {invalid == yes : S.Value}, existing: {valid == no : S.Value},
          finish: {S.choose(flag,yes,S.seq(r,no)) == result : S.Value}) ->
  {S.choose(flag,invalid,S.seq(r,valid)) == result : S.Value}:
  %Equal.sym(S.Value,invalid,yes,missing) : {S.choose(flag,_,S.seq(r,valid)) == result : S.Value}
  %Equal.sym(S.Value,valid,no,existing) : {S.choose(flag,yes,S.seq(r,_)) == result : S.Value}
  finish

def select(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +ys: List<&2,Nat>,
           +invalid: S.Value, +valid: S.Value, missing: {invalid == E.plain(S.view(Nil{}),S.view(ys)) : S.Value},
           existing: {valid == E.plain(take(data,token(xs,i)),S.view(ys)) : S.Value}) ->
  {S.choose(T.logic(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(xs)))),invalid,
    S.seq(token(xs,i),valid)) == same(data,xs,i,ys) : S.Value}:
  +a = Cmp.is_lt(Z.compare(i,0n))
  +b = Cmp.is_ge(Z.compare(i,S.rows(xs)))
  +r = token(xs,i)
  merge(T.logic(a,b),r,invalid,valid,E.plain(S.view(Nil{}),S.view(ys)),E.plain(take(data,r),S.view(ys)),
    same(data,xs,i,ys),missing,existing,paths(a,b,Nat.is_lt(i,S.rows(xs)),data,S.row_at(xs,i),ys))
