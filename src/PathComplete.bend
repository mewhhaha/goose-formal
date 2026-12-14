import Base
import ./Bounds.bend as A
import ./Chains.bend as C
import ./Links.bend as L
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z

# Read the history backwards. Every recorded row passed the selector
# and led to the next recorded row or the current cursor.
def Moves(sentinel: Bool, inside: Bool, active: Bool) -> Type:
  A.Truth(Bool.and(Bool.not(sentinel),Bool.and(inside,active)))

def Active(+xs: List<&2,List<&2,Nat>>, +gate: S.Gate, +i: Nat) -> Type:
  Moves(S.stops(gate,Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.follows(S.row_gate(gate),i,S.row_at(xs,i)))

def History(ids: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
            +gate: S.Gate, i: Nat) -> Type:
  match ids:
    case Nil{}:
      Unit
    case +x <> tail:
      {L.next(xs,key,narrow,x) == i : Nat} &
      Active(xs,gate,x) & History(tail,xs,key,narrow,gate,x)

def copy(ids: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
         +gate: S.Gate, +i: Nat, past: History(ids,xs,key,narrow,gate,i)) ->
  History(ids,xs,key,narrow,gate,i) & History(ids,xs,key,narrow,gate,i):
  match ids:
    case Nil{}:
      (Unit{},Unit{})
    case +x <> +tail:
      (eq,step,rest) = past
      L.join({L.next(xs,key,narrow,x) == i : Nat},Active(xs,gate,x) & History(tail,xs,key,narrow,gate,x),
        R.duplicate(Nat,L.next(xs,key,narrow,x),i,eq),
        L.join(Active(xs,gate,x),History(tail,xs,key,narrow,gate,x),
          L.duplicate(Bool.and(Bool.not(S.stops(gate,Z.compare(x,0n))),
            Bool.and(Nat.is_lt(x,S.rows(xs)),S.follows(S.row_gate(gate),x,S.row_at(xs,x)))),step),
          copy(tail,xs,key,narrow,gate,x,rest)))

def or_case(-P: Type, a: Bool, b: Bool, ok: A.Truth(Bool.or(a,b)),
            yes: A.Truth(a) -> P, no: A.Truth(b) -> P) -> P:
  match a:
    case True{}:
      yes(Unit{})
    case False{}:
      no(ok)

def push(a: Bool, b: Bool, ok: A.Truth(b)) -> A.Truth(Bool.or(a,b)):
  match a:
    case True{}:
      Unit{}
    case False{}:
      ok

def Copied(+xs: List<&2,List<&2,Nat>>, key: Nat, narrow: Bool, gate: S.Gate,
           ids: List<&2,Nat>, +j: Nat) -> Type:
  Active(xs,gate,j) & A.Truth(S.seen(ids,L.next(xs,key,narrow,j)))

def newest(+xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +gate: S.Gate,
           +ids: List<&2,Nat>, +i: Nat, +x: Nat, +j: Nat, edge: {L.next(xs,key,narrow,x) == i : Nat},
           step: Active(xs,gate,x), same: {x == j : Nat}) ->
  Copied(xs,key,narrow,gate,i <> ids,j):
  %same : Copied(xs,key,narrow,gate,i <> ids,_)
  +dest = L.next(xs,key,narrow,x)
  (step,%edge : A.Truth(Bool.or(Nat.is_eq(_,dest),S.seen(ids,dest)))
        %Equal.sym(Bool,Nat.is_eq(dest,dest),True{},Q.reflexive(dest)) :
          A.Truth(Bool.or(_,S.seen(ids,dest)))
        Unit{})

def older(+xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +gate: S.Gate,
          +ids: List<&2,Nat>, i: Nat, +j: Nat, prior: Copied(xs,key,narrow,gate,ids,j)) ->
  Copied(xs,key,narrow,gate,i <> ids,j):
  (step,member) = prior
  +dest = L.next(xs,key,narrow,j)
  (step,push(Nat.is_eq(i,dest),S.seen(ids,dest),member))

def repeated(ids: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
             +gate: S.Gate, +i: Nat, +j: Nat, past: History(ids,xs,key,narrow,gate,i),
             member: A.Truth(S.seen(ids,j))) -> Copied(xs,key,narrow,gate,i <> ids,j):
  match ids:
    case Nil{}:
      match member:
    case +x <> +tail:
      (edge,step,rest) = past
      or_case(Copied(xs,key,narrow,gate,i <> x <> tail,j),Nat.is_eq(x,j),S.seen(tail,j),member,
        hit => newest(xs,key,narrow,gate,x <> tail,i,x,j,edge,step,Q.identical(x,j,hit)),
        in_tail => older(xs,key,narrow,gate,x <> tail,i,j,
          repeated(tail,xs,key,narrow,gate,x,j,rest,in_tail)))

def Verified(seen: Bool, acyclic: Bool) -> Type:
  A.Truth(Bool.not(seen)) & A.Truth(acyclic)

def impossible(-P: Type, -X: Type, pair: Empty & X) -> P:
  (p,other) = pair
  Empty.absurd(P,p)

def clash(-P: Type, b: Bool, c: Bool, left: Unit & A.Truth(b), right: Verified(b,c)) -> P:
  match b:
    case True{}:
      impossible(P,A.Truth(c),right)
    case False{}:
      (unit,p) = left
      Empty.absurd(P,p)

def prepend(more: Bool, again: Bool, proof: Verified(again,more)) -> Verified(False{},more):
  (fresh,ok) = proof
  (Unit{},ok)

# A repeated cursor must move and its successor must repeat. Induction
# excludes the latter whenever that successor can finish successfully.
def reflect(sentinel: Bool, inside: Bool, seen: Bool, active: Bool, +more: Bool,
            +again: Bool, i: Nat, next: S.Value,
            ok: R.Defined(C.select(sentinel,inside,active,i,next)),
            prior: A.Truth(seen) -> Moves(sentinel,inside,active) & A.Truth(again),
            go: Moves(sentinel,inside,active) -> R.Defined(next) -> Verified(again,more)) ->
  Verified(seen,Bool.or(sentinel,Bool.and(inside,Bool.and(Bool.not(seen),
    Bool.or(Bool.not(active),more))))):
  match sentinel inside seen active:
    case True{} _ False{} _:
      (Unit{},Unit{})
    case True{} _ True{} _:
      impossible(Verified(True{},True{}),A.Truth(again),prior(Unit{}))
    case False{} False{} _ _:
      match ok:
    case False{} True{} False{} False{}:
      (Unit{},Unit{})
    case False{} True{} True{} False{}:
      impossible(Verified(True{},False{}),A.Truth(again),prior(Unit{}))
    case False{} True{} False{} True{}:
      prepend(more,again,go(Unit{},ok))
    case False{} True{} True{} True{}:
      clash(Verified(True{},False{}),again,more,prior(Unit{}),go(Unit{},ok))

def check(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
          +gate: S.Gate, +visited: List<&2,Nat>, +i: Nat, past: History(visited,xs,key,narrow,gate,i),
          ok: R.Defined(C.follow(n,xs,key,narrow,gate,i))) ->
  Verified(S.seen(visited,i),S.acyclic(n,xs,key,narrow,gate,visited,i)):
  match n:
    case 0n:
      match ok:
    case 1n+ +k:
      +j = L.next(xs,key,narrow,i)
      L.twice(History(visited,xs,key,narrow,gate,i),
        Verified(S.seen(visited,i),S.acyclic(1n+k,xs,key,narrow,gate,visited,i)),
        copy(visited,xs,key,narrow,gate,i,past),old => rest =>
          reflect(S.stops(gate,Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.seen(visited,i),
            S.follows(S.row_gate(gate),i,S.row_at(xs,i)),S.acyclic(k,xs,key,narrow,gate,i <> visited,j),
            S.seen(i <> visited,j),i,C.follow(k,xs,key,narrow,gate,j),ok,
            member => repeated(visited,xs,key,narrow,gate,i,i,old,member),
            step => done => check(k,xs,key,narrow,gate,i <> visited,j,({==},step,rest),done)))

def true_bit(b: Bool, proof: Verified(False{},b)) -> {S.bit(b) == S.bit(True{}) : S.Value}:
  match b:
    case False{}:
      (unit,p) = proof
      Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},p)
    case True{}:
      {==}

law necessary:
  for +xs: List<&2,List<&2,Nat>>
  for +key: Nat
  for +narrow: Bool
  for +gate: S.Gate
  for +i: Nat
  for ok: R.Defined(C.follow(1n+S.rows(xs),xs,key,narrow,gate,i))
  {C.condition(xs,key,narrow,gate,i) == S.bit(True{}) : S.Value}

def necessary(xs,key,narrow,gate,i,ok):
  +xs = xs
  +key = key
  +narrow = narrow
  +gate = gate
  +i = i
  true_bit(S.acyclic(1n+S.rows(xs),xs,key,narrow,gate,Nil{},i),
    check(1n+S.rows(xs),xs,key,narrow,gate,Nil{},i,Unit{},ok))
