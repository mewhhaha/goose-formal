import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Cursor32.bend as D
import ./LinkedGuard.bend as J

# The checker and optimizer use i64 cursors and signed i32 Node
# fields. Follow left, checking each nonnegative type_id against types.
def valid(n: Nat, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat) -> Bool:
  S.guarded(n,xs,7n,True{},10n,True{},ys,S.DirectChild{},i)

def known(+ys: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare32(id,0n)),Nat.is_lt(D.wide(id),S.rows(ys)))

def reduce(+neg: Bool, +inside: Bool, ok: A.Truth(Bool.or(neg,Bool.and(inside,True{})))) ->
  A.Truth(Bool.or(neg,inside)):
  match neg inside:
    case True{} _: Unit{}
    case False{} True{}: Unit{}
    case False{} False{}: match ok:

def typed(+ys: List<&2,List<&2,Nat>>, +id: Nat,
          ok: A.Truth(S.child_valid(S.DirectChild{},ys,D.wide(id)))) ->
  A.Truth(known(ys,id)):
  %Equal.sym(Cmp,Z.compare32(id,0n),Z.compare(D.wide(id),0n),J.zero(id)) : A.Truth(Bool.or(Cmp.is_lt(_),Nat.is_lt(D.wide(id),S.rows(ys))))
  reduce(Cmp.is_lt(Z.compare(D.wide(id),0n)),Nat.is_lt(D.wide(id),S.rows(ys)),ok)

def pointed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat) -> Bool:
  +i = D.wide(j)
  Bool.or(Cmp.is_lt(Z.compare32(j,0n)),Bool.and(Nat.is_lt(i,S.rows(xs)),known(ys,D.value(xs,i,10n))))

def first(+x: Bool, +y: Bool, ok: A.Truth(Bool.and(x,y))) -> A.Truth(x):
  match x:
    case True{}: Unit{}
    case False{}: match ok:

def rest(+x: Bool, +y: Bool, ok: A.Truth(Bool.and(x,y))) -> A.Truth(y):
  match x:
    case True{}: ok
    case False{}: match ok:

def head(+neg: Bool, +inside: Bool, +ys: List<&2,List<&2,Nat>>, +id: Nat, +rest: Bool,
         ok: A.Truth(Bool.or(neg,Bool.and(inside,Bool.and(S.child_valid(S.DirectChild{},ys,D.wide(id)),rest))))) ->
  A.Truth(Bool.or(neg,Bool.and(inside,known(ys,id)))):
  match neg inside:
    case True{} _: Unit{}
    case False{} False{}: match ok:
    case False{} True{}:
      typed(ys,id,first(S.child_valid(S.DirectChild{},ys,D.wide(id)),rest,ok))

# A live child must be readable even if we only inspect its type and
# return immediately. The zero-fuel case cannot authorize another read.
def child(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat,
          ok: A.Truth(valid(n,xs,ys,D.wide(j)))) -> A.Truth(pointed(xs,ys,j)):
  match n:
    case 0n: match ok:
    case 1n+k:
      +i = D.wide(j)
      +id = D.value(xs,i,10n)
      %Equal.sym(Cmp,Z.compare32(j,0n),Z.compare(D.wide(j),0n),J.zero(j)) : A.Truth(Bool.or(Cmp.is_lt(_),Bool.and(Nat.is_lt(i,S.rows(xs)),known(ys,id))))
      head(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),ys,id,valid(k,xs,ys,D.wide(D.value(xs,i,7n))),ok)

def witness(+j: Nat, ok: {Z.compare(D.wide(j),0n) == LT{} : Cmp}) ->
  {valid(1n,[],[],D.wide(j)) == True{} : Bool}:
  +i = D.wide(j)
  %Equal.sym(Cmp,Z.compare(i,0n),LT{},ok) :
    {Bool.or(Cmp.is_lt(_),Bool.and(Nat.is_lt(i,0n),Bool.and(S.child_valid(S.DirectChild{},[],D.wide(D.value([],i,10n))),False{}))) == True{} : Bool}
  {==}

def empty() -> (&i: Nat -> {S.bit(valid(1n,[],[],i)) == S.bit(True{}) : S.Value}):
  +j = Z.weight(31n)
  (D.wide(j),%Equal.sym(Bool,valid(1n,[],[],D.wide(j)),True{},witness(j,D.negative(j,D.high(31n)))) :
    {S.bit(_) == S.bit(True{}) : S.Value} {==})

# A checked tail may justify the immediate child read and the induction
# hypothesis. Split the evidence without duplicating a linear argument.
def fork(+b: Bool, out: Type, ok: A.Truth(b), apply: A.Truth(b) -> A.Truth(b) -> out) -> out:
  match b:
    case True{}: apply(Unit{},Unit{})
    case False{}: match ok:
