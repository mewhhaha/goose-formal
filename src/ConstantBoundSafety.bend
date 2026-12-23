import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Threshold.bend as Th
import ./Residue.bend as R
import ./RowRange.bend as D
import ./RowBound.bend as H
import ./ConstantBound.bend as A

# If the limit fits the table, no read or index update can fail.
def stopped(order: Cmp, +i: Nat, +limit: Nat, inside: Bool, body: S.Value, +out: S.Value,
            cmp: {Nat.cmp(i,limit) == order : Cmp}, room: D.enough(0n,i,limit)) ->
  {S.choose(S.bit(Cmp.is_lt(order)),S.within(inside,body),out) == out : S.Value}:
  match order:
    case LT{}:
      below : {Nat.is_lt(i,limit) == True{} : Bool} =
        %Equal.sym(Cmp,Nat.cmp(i,limit),LT{},cmp) : {Cmp.is_lt(_) == True{} : Bool} {==}
      Empty.absurd({S.choose(S.bit(Cmp.is_lt(LT{})),S.within(inside,body),out) == out : S.Value},
        D.impossible(i,limit,H.less(i,limit,below),room))
    case EQ{}: {==}
    case GT{}: {==}

def step(order: Cmp, +body: S.Value, +next: Maybe<&2,Nat>, +best: Maybe<&2,Nat>,
         proof: {Cmp.is_lt(order) == True{} : Bool} -> {body == S.Good{A.answer(next)} : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(order)),body,S.Good{A.answer(best)}) ==
   S.Good{A.answer(Bool.pick(Maybe<&2,Nat>,Cmp.is_lt(order),next,best))} : S.Value}:
  match order:
    case LT{}: proof({==})
    case EQ{}: {==}
    case GT{}: {==}

def advance(+k: Nat, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +new: Maybe<&2,Nat>,
            +inside: {Nat.is_lt(i,limit) == True{} : Bool}, small: Z.Below(limit,Z.weight(63n)), bounded: Z.Below(limit,1n+S.rows(xs)),
            rec: Z.Below(1n+i,Z.weight(63n)) ->
              {A.fold(1n+k,S.Exact{},xs,limit,x,1n+i,new) == S.Good{A.answer(A.bounds(k,1n+i,limit,xs,x,new))} : S.Value}) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),S.seq(D.increment(S.Exact{},i),A.fold(1n+k,S.Exact{},xs,limit,x,D.next(i),new))) ==
   S.Good{A.answer(A.bounds(k,1n+i,limit,xs,x,new))} : S.Value}:
  +out : S.Value = S.Good{A.answer(A.bounds(k,1n+i,limit,xs,x,new))}
  +size = S.rows(xs)
  +inc = D.increment(S.Exact{},i)
  +fit = H.room(Z.weight(63n),i,limit,inside,small)
  +run = A.fold(1n+k,S.Exact{},xs,limit,x,D.next(i),new)
  %Equal.sym(Bool,Nat.is_lt(i,size),True{},R.smaller(i,size,Th.grow(i,limit,size,H.less(i,limit,inside),bounded))) :
    {S.within(_,S.seq(inc,run)) == out : S.Value}
  %Equal.sym(S.Value,inc,S.word(1n+i),H.one(i,fit)) : {S.seq(_,run) == out : S.Value}
  %Equal.sym(Nat,D.next(i),1n+i,D.incremented(i,H.less(1n+i,Z.weight(63n),fit))) :
    {A.fold(1n+k,S.Exact{},xs,limit,x,_,new) == out : S.Value}
  rec(H.less(1n+i,Z.weight(63n),fit))

def exact(n: Nat, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +best: Maybe<&2,Nat>,
          current: Z.Below(i,Z.weight(63n)), +small: {Nat.is_lt(limit,Z.weight(63n)) == True{} : Bool},
          +end: {Nat.is_lt(limit,1n+S.rows(xs)) == True{} : Bool}, bound: D.enough(n,i,limit)) ->
  {A.fold(1n+n,S.Exact{},xs,limit,x,i,best) == S.Good{A.answer(A.bounds(n,i,limit,xs,x,best))} : S.Value}:
  match n:
    case 0n:
      +new = A.update(x,S.row_at(xs,i),best)
      +body = S.seq(D.increment(S.Exact{},i),A.fold(0n,S.Exact{},xs,limit,x,D.next(i),new))
      +inside = Nat.is_lt(i,S.rows(xs))
      %Equal.sym(Cmp,Z.compare(i,limit),Nat.cmp(i,limit),D.same(True{},i,limit,current,H.less(limit,Z.weight(63n),small))) :
        {S.choose(S.bit(Cmp.is_lt(_)),S.within(inside,body),S.Good{A.answer(best)}) == S.Good{A.answer(best)} : S.Value}
      stopped(Nat.cmp(i,limit),i,limit,inside,body,S.Good{A.answer(best)},{==},bound)
    case 1n+ +k:
      +new = A.update(x,S.row_at(xs,i),best)
      +body = S.within(Nat.is_lt(i,S.rows(xs)),S.seq(D.increment(S.Exact{},i),A.fold(1n+k,S.Exact{},xs,limit,x,D.next(i),new)))
      %Equal.sym(Cmp,Z.compare(i,limit),Nat.cmp(i,limit),D.same(True{},i,limit,current,H.less(limit,Z.weight(63n),small))) :
        {S.choose(S.bit(Cmp.is_lt(_)),body,S.Good{A.answer(best)}) == S.Good{A.answer(A.bounds(1n+k,i,limit,xs,x,best))} : S.Value}
      step(Nat.cmp(i,limit),body,A.bounds(k,1n+i,limit,xs,x,new),best,
        +ok => advance(k,i,limit,xs,x,new,ok,H.less(limit,Z.weight(63n),small),H.less(limit,1n+S.rows(xs),end),
          p => exact(k,1n+i,limit,xs,x,new,p,small,end,D.forward(k,i,limit,bound))))

def chosen(b: Bool, +v: S.Value, +best: Maybe<&2,Nat>, ok: {v == S.Good{A.answer(best)} : S.Value}) ->
  {S.choose(S.bit(b),S.boundary(True{},0n),v) == S.Good{A.answer(Bool.pick(Maybe<&2,Nat>,b,None{},best))} : S.Value}:
  match b:
    case True{}: {==}
    case False{}: ok

def total(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, valid: D.admitted(limit,xs)) ->
  {A.result(S.Exact{},xs,limit,x) == S.Good{A.answer(A.smallest(xs,limit,x))} : S.Value}:
  (p,s) = valid
  +size = S.rows(xs)
  +end = R.smaller(limit,1n+size,s)
  chosen(A.absent(x,limit),A.fold(1n+size,S.Exact{},xs,limit,x,0n,None{}),A.bounds(size,0n,limit,xs,x,None{}),
    exact(size,0n,limit,xs,x,None{},Unit{},R.smaller(limit,Z.weight(63n),p),end,
      Th.grow(limit,1n+size,1n+Nat.add(size,0n),H.less(limit,1n+size,end),D.start(size,0n))))
