import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Residue.bend as R
import ./Refine.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Threshold.bend as T

# A chain follows a single column. A negative signed link ends it.
# The list contains the visited IDs, including the starting ID when
# nonnegative, but excludes the terminal sentinel.
def next(rows: List<&2,List<&2,Nat>>, key: Nat, narrow: Bool, i: Nat) -> Nat:
  S.link(narrow,S.cell(S.row_at(rows,i),key))

def Path(ids: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +i: Nat) -> Type:
  match ids:
    case Nil{}:
      {Cmp.is_lt(Z.compare(i,0n)) == True{} : Bool}
    case x <> tail:
      {x == i : Nat} &
      {Cmp.is_ge(Z.compare(i,0n)) == True{} : Bool} &
      {Nat.is_lt(i,S.rows(rows)) == True{} : Bool} &
      Path(tail,rows,key,narrow,next(rows,key,narrow,i))

def Route(n: Nat, rows: List<&2,List<&2,Nat>>, key: Nat, narrow: Bool, i: Nat) -> Type:
  (&ids:List<&2,Nat> -> Path(ids,rows,key,narrow,i) & Z.Below(S.count(ids),1n+n))

def Sorted(xs: List<&2,List<&2,Nat>>, start: Nat, key: Nat, narrow: Bool) -> Type:
  A.Truth(S.descending(xs,start,key,narrow))

def split(+b: Bool, +c: Bool, ok: A.Truth(Bool.and(b,c))) -> A.Truth(b) & A.Truth(c):
  match b:
    case False{}:
      match ok:
    case True{}:
      (Unit{},ok)

def duplicate(+b: Bool, ok: A.Truth(b)) -> A.Truth(b) & A.Truth(b):
  match b:
    case False{}:
      match ok:
    case True{}:
      (Unit{},Unit{})

def Head(+x: Nat, +n: Nat) -> Type:
  A.Truth(S.prior(x,n))

def earlier(xs: List<&2,List<&2,Nat>>, +base: Nat, +key: Nat, +narrow: Bool, i: Nat,
            sorted: Sorted(xs,base,key,narrow), inside: Z.Below(i,S.rows(xs))) ->
  Head(next(xs,key,narrow,i),Nat.add(i,base)):
  match xs i:
    case Nil{} +v:
      Empty.absurd(Head(next([],key,narrow,v),Nat.add(v,base)),B.impossible(v,inside))
    case +row <> +more 0n:
      Pair.fst(A.Truth(S.prior(S.link(narrow,S.cell(row,key)),base)),Sorted(more,1n+base,key,narrow),
        split(S.prior(S.link(narrow,S.cell(row,key)),base),S.descending(more,1n+base,key,narrow),sorted))
    case +row <> +more 1n+ +j:
      tail = Pair.snd(A.Truth(S.prior(S.link(narrow,S.cell(row,key)),base)),Sorted(more,1n+base,key,narrow),
        split(S.prior(S.link(narrow,S.cell(row,key)),base),S.descending(more,1n+base,key,narrow),sorted))
      %A.right_succ(j,base) : Head(next(more,key,narrow,j),_)
      earlier(more,1n+base,key,narrow,j,tail,inside)

def link(+xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +i: Nat,
         sorted: Sorted(xs,0n,key,narrow), inside: Z.Below(i,S.rows(xs))) ->
  Head(next(xs,key,narrow,i),i):
  %A.right_zero(i) : Head(next(xs,key,narrow,i),_)
  earlier(xs,0n,key,narrow,i,sorted,inside)

def smaller(+x: Nat, +y: Nat, ok: Z.Below(x,y)) -> {Nat.is_lt(x,y) == True{} : Bool}:
  %Equal.sym(Cmp,Nat.cmp(x,y),LT{},O.less(x,y,ok)) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def increase(neg: Bool, +x: Nat, +i: Nat, +n: Nat, ok: A.Truth(Bool.or(neg,Nat.is_lt(x,i))),
             bound: Z.Below(i,1n+n)) -> A.Truth(Bool.or(neg,Nat.is_lt(x,n))):
  match neg:
    case True{}:
      Unit{}
    case False{}:
      %Equal.sym(Bool,Nat.is_lt(x,n),True{},smaller(x,n,T.grow(x,i,n,R.below(x,i,ok),bound))) :
        A.Truth(_)
      Unit{}

def twice(-X: Type, -Y: Type, pair: X & X, use: X -> X -> Y) -> Y:
  (a,b) = pair
  use(a,b)

def cons(+n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +i: Nat,
         active: {Cmp.is_ge(Z.compare(i,0n)) == True{} : Bool}, here: Z.Below(i,S.rows(xs)),
         p: Route(n,xs,key,narrow,next(xs,key,narrow,i))) -> Route(1n+n,xs,key,narrow,i):
  (+tail, path, length) = p
  (i <> tail,({==},(active,(smaller(i,S.rows(xs),here),path))),length)

def visit(+n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +i: Nat,
          active: {Cmp.is_ge(Z.compare(i,0n)) == True{} : Bool},
          valid: Z.Below(i,1n+n), room: Z.Below(1n+n,1n+S.rows(xs)), all: Sorted(xs,0n,key,narrow),
          more: Sorted(xs,0n,key,narrow) -> Z.Below(n,1n+S.rows(xs)) ->
            Head(next(xs,key,narrow,i),n) -> Route(n,xs,key,narrow,next(xs,key,narrow,i))) ->
  Route(1n+n,xs,key,narrow,i):
  +size = S.rows(xs)
  +parent = next(xs,key,narrow,i)
  twice(Sorted(xs,0n,key,narrow),Route(1n+n,xs,key,narrow,i),duplicate(S.descending(xs,0n,key,narrow),all),a => b =>
    twice(Z.Below(1n+n,1n+size),Route(1n+n,xs,key,narrow,i),C.twice(1n+n,1n+size,room),p => q =>
      twice(Z.Below(i,1n+n),Route(1n+n,xs,key,narrow,i),C.twice(i,1n+n,valid),s => t =>
        twice(Z.Below(i,size),Route(1n+n,xs,key,narrow,i),C.twice(i,size,T.grow(i,1n+n,size,s,p)),u => v =>
          cons(n,xs,key,narrow,i,active,u,
            more(b,B.lower(n,1n+size,q),increase(Cmp.is_lt(Z.compare(parent,0n)),parent,i,n,
              link(xs,key,narrow,i,a,v),t)))))))

def inspect(-P: Type, +i: Nat, +n: Nat, order: Cmp,
            initial: A.Truth(Bool.or(Cmp.is_lt(order),Nat.is_lt(i,n))),
            stop: {Cmp.is_lt(order) == True{} : Bool} -> P,
            active: {Cmp.is_ge(order) == True{} : Bool} -> Z.Below(i,n) -> P) -> P:
  match order:
    case LT{}:
      stop({==})
    case EQ{}:
      active({==},R.below(i,n,initial))
    case GT{}:
      active({==},R.below(i,n,initial))

# A strict prefix contains at most one fewer row. Carry that bound
# separately from the table itself so the history can be arbitrary.
def route(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +i: Nat,
          all: Sorted(xs,0n,key,narrow), room: Z.Below(n,1n+S.rows(xs)), initial: Head(i,n)) ->
  Route(n,xs,key,narrow,i):
  match n:
    case 0n:
      inspect(Route(0n,xs,key,narrow,i),i,0n,Z.compare(i,0n),initial,
        neg => (Nil{},neg,Unit{}),
        yes => p => Empty.absurd(Route(0n,xs,key,narrow,i),B.impossible(i,p)))
    case 1n+ +k:
      inspect(Route(1n+k,xs,key,narrow,i),i,1n+k,Z.compare(i,0n),initial,
        neg => (Nil{},neg,Unit{}),
        yes => p => visit(k,xs,key,narrow,i,yes,p,room,all,
          rows => fits => start => route(k,xs,key,narrow,next(xs,key,narrow,i),rows,fits,start)))

def valid(+earlier: Bool, +neg: Bool, +inside: Bool) -> S.Value:
  S.choose(S.bit(earlier),S.choose(S.bit(neg),S.bit(True{}),S.bit(inside)),S.bit(False{}))

def Enabled(v: S.Value) -> Type:
  match v:
    case S.Good{S.Bit{b}}:
      A.Truth(b)
    case _:
      Empty

def accepted(+a: Bool, +b: Bool, +c: Bool, ok: {valid(a,b,c) == S.bit(True{}) : S.Value}) ->
  A.Truth(a) & A.Truth(Bool.or(b,c)):
  match a b:
    case True{} True{}:
      (Unit{},Unit{})
    case True{} False{}:
      (Unit{},%Equal.sym(S.Value,S.bit(c),S.bit(True{}),ok) : Enabled(_) Unit{})
    case False{} _:
      Empty.absurd(Empty & A.Truth(Bool.or(b,c)),
        %Equal.sym(S.Value,S.bit(False{}),S.bit(True{}),ok) : Enabled(_) Unit{})

def start(+xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +i: Nat,
          p: Sorted(xs,0n,key,narrow) & Head(i,S.rows(xs))) ->
  Route(S.rows(xs),xs,key,narrow,i):
  (all,ok) = p
  route(S.rows(xs),xs,key,narrow,i,all,R.self(S.rows(xs)),ok)

def condition(+xs: List<&2,List<&2,Nat>>, key: Nat, narrow: Bool, +i: Nat) -> S.Value:
  valid(S.descending(xs,0n,key,narrow),Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)))

law finite:
  for +xs: List<&2,List<&2,Nat>>
  for +key: Nat
  for +narrow: Bool
  for +i: Nat
  for ok: {condition(xs,key,narrow,i) == S.bit(True{}) : S.Value}
  Route(S.rows(xs),xs,key,narrow,i)

def finite(xs,key,narrow,i,ok):
  +xs = xs
  +key = key
  +narrow = narrow
  +i = i
  start(xs,key,narrow,i,accepted(S.descending(xs,0n,key,narrow),
    Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),ok))

def contains(ids: List<&2,Nat>, +target: Nat) -> Bool:
  match ids:
    case Nil{}:
      False{}
    case x <> tail:
      Bool.or(Nat.is_eq(x,target),contains(tail,target))

def negative(order: Cmp, ok: {Cmp.is_lt(order) == True{} : Bool}) ->
  {Cmp.is_ge(order) == False{} : Bool}:
  match order:
    case LT{}:
      {==}
    case EQ{}:
      %Equal.sym(Bool,False{},True{},ok) : {True{} == _ : Bool}
      {==}
    case GT{}:
      %Equal.sym(Bool,False{},True{},ok) : {True{} == _ : Bool}
      {==}

def join(-P: Type, -Q: Type, left: P & P, right: Q & Q) -> (P & Q) & (P & Q):
  (a,b) = left
  (c,d) = right
  ((a,c),(b,d))

def copy(ids: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +i: Nat,
         proof: Path(ids,xs,key,narrow,i)) -> Path(ids,xs,key,narrow,i) & Path(ids,xs,key,narrow,i):
  match ids:
    case Nil{}:
      F.duplicate(Bool,Cmp.is_lt(Z.compare(i,0n)),True{},proof)
    case +x <> +tail:
      (eq,active,inside,rest) = proof
      join({x == i : Nat},
        {Cmp.is_ge(Z.compare(i,0n)) == True{} : Bool} & {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} &
          Path(tail,xs,key,narrow,next(xs,key,narrow,i)), F.duplicate(Nat,x,i,eq),
        join({Cmp.is_ge(Z.compare(i,0n)) == True{} : Bool},
          {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} & Path(tail,xs,key,narrow,next(xs,key,narrow,i)),
          F.duplicate(Bool,Cmp.is_ge(Z.compare(i,0n)),True{},active),
          join({Nat.is_lt(i,S.rows(xs)) == True{} : Bool},Path(tail,xs,key,narrow,next(xs,key,narrow,i)),
            F.duplicate(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside),
            copy(tail,xs,key,narrow,next(xs,key,narrow,i),rest))))
