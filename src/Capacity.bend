import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Intern.bend as I
import ./Rehash.bend as H
import ./Relocation.bend as U
import ./Signed.bend as Z
import ./Vacancy.bend as V

# intern_ident tests the pending count before looking for duplicates.
# Use mathematical capacities here. Allocation and machine sizes are
# separate obligations. Existing tables have 2^k slots.
def resize(n: Nat, count: Nat) -> Bool:
  Nat.is_lt(n,Z.twice(1n+count))

def half(+x: Nat) -> Z.Below(x,1n+Z.twice(x)):
  match x:
    case 0n: Unit{}
    case 1n+ +i: A.weaken(i,1n+Z.twice(i),half(i))

def doubled(+k: Nat) -> Z.Below(Z.weight(k),Z.weight(1n+k)):
  half(Z.mask(k))

def enough(n: Nat, x: Nat, keep: {Nat.is_lt(n,1n+x) == False{} : Bool}) ->
  Z.Below(x,n):
  match n x:
    case 0n 0n:
      %keep : A.Truth(_) Unit{}
    case 0n 1n+j:
      %keep : A.Truth(_) Unit{}
    case 1n+i 0n: Unit{}
    case 1n+i 1n+j: enough(i,j,keep)

def space(+n: Nat, +count: Nat, keep: {resize(n,count) == False{} : Bool}) ->
  Z.Below(count,n):
  V.under(count,1n+Z.twice(count),n,A.weaken(count,1n+Z.twice(count),half(count)),
    enough(n,1n+Z.twice(count),keep))

def used(k: Nat, t: I.Table) -> Nat:
  V.occupied(H.buckets(Z.weight(k)),t)

def plan(grow: Bool, k: Nat) -> I.Plan:
  match grow:
    case False{}: U.plan(k)
    case True{}: U.plan(1n+k)

def table(grow: Bool, +k: Nat, t: I.Table, c: I.Corpus) -> I.Table:
  match grow:
    case False{}: t
    case True{}: H.rebuild(H.moves(Z.weight(k),t),U.plan(1n+k),c)

def Ready(+grow: Bool, +k: Nat, +t: I.Table, +c: I.Corpus, +i: Nat, j: Nat, key: Nat) -> Type:
  +p = plan(grow,k)
  +out = table(grow,k,t,c)
  U.Success(I.lookup(p,out,c,I.word(c,i)),i) & I.Index(p,out,c,I.word(c,j),key)

def moved(+k: Nat, +t: I.Table, +c: I.Corpus, +i: Nat, +j: Nat, +key: Nat,
          prior: I.Index(U.plan(k),t,c,I.word(c,j),key),
          done: A.Truth(H.ready(H.moves(Z.weight(k),t),U.plan(1n+k),c)) &
            U.Success(U.result(H.moves(Z.weight(k),t),1n+k,c,i),i)) ->
  Ready(True{},k,t,c,i,j,key):
  (ready,issued) = done
  +n = Z.weight(k)
  +w = I.word(c,j)
  (issued,H.located(H.moves(n,t),U.plan(1n+k),c,w,key,ready,
    H.gathered(I.path(U.plan(k),w),H.buckets(n),t,c,w,key,H.masked_path(n,Z.mask(k),w),prior)))

def branch(+grow: Bool, +k: Nat, +t: I.Table, +c: I.Corpus, +i: Nat, +j: Nat, +key: Nat,
           test: {resize(Z.weight(k),used(k,t)) == grow : Bool},
           capacity: Z.Below(k,62n), names: A.Truth(U.separate(H.moves(Z.weight(k),t),c)),
           prior: I.Index(U.plan(k),t,c,I.word(c,j),key)) ->
  Ready(grow,k,t,c,i,j,key):
  match grow:
    case False{}:
      +k = k
      +t = t
      +c = c
      +i = i
      +w = I.word(c,i)
      +n = Z.weight(k)
      hole = U.find(n,t,space(n,used(k,t),test))
      (U.issue(I.path(U.plan(k),w),t,c,w,i,U.place(k,t,c,i,A.weaken(k,62n,capacity),hole)),prior)
    case True{}:
      +k = k
      +t = t
      +c = c
      +i = i
      moved(k,t,c,i,j,key,prior,U.pending(Z.weight(k),t,1n+k,c,i,capacity,doubled(k),names))

law initial:
  for +c: I.Corpus
  for +i: Nat
  U.Success(U.result([],14n,c,i),i)

def initial(c,i):
  +c = c
  +i = i
  Pair.snd(Unit,U.Success(U.result([],14n,c,i),i),U.pending(0n,I.Blank{},14n,c,i,Unit{},Unit{},Unit{}))

law first_size:
  {B.shift(14n,1n) == Z.weight(14n) : Nat}

def first_size():
  B.unit_weight(14n)

# Exact half occupancy after a new insertion still fits. Above half
# the implementation doubles even for an eventual duplicate.
law threshold:
  {resize(4n,1n) == False{} : Bool} & {resize(4n,2n) == True{} : Bool}

def threshold():
  ({==},{==})
