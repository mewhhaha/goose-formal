import Base
import ./ImageCallFrame.bend as A
import ./ImageTypeExpr.bend as E
import ./ImageTypeDispatch.bend as U
import ./SizePlan.bend as P
import ./ImageTypeRule.bend as X
import ./ImageTypeFields.bend as T
import ./ImageTypeCache.bend as K
import ./SizeClass.bend as D
import ./Semantics.bend as S

import ./SizeCheckWrite.bend as Write
import ./SizeMemo.bend as Memo
import ./SizeBounds.bend as Bounds
import ./MemoInsert.bend as Insert
import ./Bits.bend as Bits
import ./SizeQuery.bend as Query

def select(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool) ->
  {A.save(i,K.pair(xs,ys,Some{b})) ==
   S.chain(Write.put(P.input(xs,ys),i,2n,X.code(b)),+r => E.pair(S.bit(b),r)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def write(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+out: Maybe<&2,Bool>,
          +small: {Bounds.small(i) == True{} : Bool}) ->
  {A.save(i,K.pair(xs,ys,out)) == X.value(xs,X.write(ys,i,out)) : S.Value}:
  match out:
    case None{}: {==}
    case Some{+b}:
      +v = X.code(b)
      +inside = Nat.is_lt(i,S.rows(ys))
      +tag = S.cast32(S.Exact{},S.word(i))
      +target = X.value(xs,X.write(ys,i,Some{b}))
      %Equal.sym(S.Value,A.save(i,K.pair(xs,ys,Some{b})),
        S.chain(Write.put(P.input(xs,ys),i,2n,v),+r => E.pair(S.bit(b),r)),select(xs,ys,i,b)) :
        {_ == target : S.Value}
      %Equal.sym(S.Value,Write.put(P.input(xs,ys),i,2n,v),Insert.after(Memo.prepare(xs,ys,i,tag,inside),i,2n,v),
        Write.checked(xs,ys,i,2n,v,small)) :
        {S.chain(_,+r => E.pair(S.bit(b),r)) == target : S.Value}
      %Equal.sym(S.Value,tag,S.word(Bits.low(32n,i)),Memo.fits(S.Exact{},i,Bounds.width(i,small))) :
        {S.chain(Insert.after(Memo.prepare(xs,ys,i,_,inside),i,2n,v),+r => E.pair(S.bit(b),r)) == target : S.Value}
      K.finish(xs,ys,i,b,inside,{==})

def hit(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
        +h: Maybe<&2,D.Class>,search: E.Search(),small: {Bounds.small(i) == True{} : Bool},
        ok: T.Good(xs,i,U.goal(S.Exact{},xs,ys,i),search)) ->
  {A.select(i,P.input(xs,ys),Query.encode(h),S.word(U.key(ys,i)),S.bit(U.open(S.row_at(ys,i))),D.result(S.Exact{},xs,ys,i),search) ==
   X.value(xs,X.select(ys,h,X.miss(xs,ys,i,S.Exact{},S.row_at(ys,i)))) : S.Value}:
  match h:
    case Some{D.Class0{}}: {==}
    case Some{D.Class1{}}: {==}
    case Some{D.Class2{}}: {==}
    case None{}:
      +k = U.key(ys,i)
      T.pick(v => A.save(i,v),xs,ys,i,k,X.classify(xs,ys,i,S.Exact{}),Nat.is_eq(k,5n),U.open(S.row_at(ys,i)),search,
        +zs => +out => write(xs,zs,i,out,small),ok)
