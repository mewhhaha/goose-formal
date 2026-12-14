import Base
import ./Bounds.bend as A
import ./Links.bend as L
import ./Semantics.bend as S
import ./Signed.bend as Z

# A path lists precisely the IDs whose outgoing link was taken. The
# endpoint is either a sentinel or a fresh, in-range row that
# fails the selector. No element of this relation mentions a loop budget.
def Done(sentinel: Bool, inside: Bool, seen: Bool, active: Bool) -> Type:
  A.Truth(Bool.or(sentinel,Bool.and(inside,Bool.and(Bool.not(seen),Bool.not(active)))))

def Step(sentinel: Bool, inside: Bool, seen: Bool, active: Bool) -> Type:
  A.Truth(Bool.and(Bool.not(sentinel),Bool.and(inside,Bool.and(Bool.not(seen),active))))

def Path(ids: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
         +gate: S.Gate, +visited: List<&2,Nat>, +i: Nat, result: Nat) -> Type:
  match ids:
    case Nil{}:
      {i == result : Nat} &
      Done(S.stops(gate,Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.seen(visited,i),
        S.follows(S.row_gate(gate),i,S.row_at(xs,i)))
    case x <> tail:
      {x == i : Nat} &
      Step(S.stops(gate,Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.seen(visited,i),
        S.follows(S.row_gate(gate),i,S.row_at(xs,i))) &
      Path(tail,xs,key,narrow,gate,i <> visited,L.next(xs,key,narrow,i),result)

# An implementation can use any guard and control flow provided it
# realizes this decision for each row, including a failed bounds check.
def select(sentinel: Bool, inside: Bool, active: Bool, +i: Nat, next: S.Value) -> S.Value:
  Bool.pick(S.Value,sentinel,S.word(i),
    S.within(inside,Bool.pick(S.Value,active,next,S.word(i))))

def follow(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
           +gate: S.Gate, +i: Nat) -> S.Value:
  match n:
    case 0n:
      S.Fault{}
    case 1n+k:
      select(S.stops(gate,Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),
        S.follows(S.row_gate(gate),i,S.row_at(xs,i)),i,
        follow(k,xs,key,narrow,gate,L.next(xs,key,narrow,i)))

def Answer(n: Nat, xs: List<&2,List<&2,Nat>>, key: Nat, narrow: Bool, gate: S.Gate,
           visited: List<&2,Nat>, i: Nat, value: S.Value) -> Type:
  (&ids:List<&2,Nat> -> &j:Nat ->
    Path(ids,xs,key,narrow,gate,visited,i,j) & Z.Below(S.count(ids),n) & {value == S.word(j) : S.Value})

def decide(-P: Type, sentinel: Bool, inside: Bool, seen: Bool, active: Bool, more: Bool,
           +i: Nat, +next: S.Value,
           ok: A.Truth(Bool.or(sentinel,Bool.and(inside,Bool.and(Bool.not(seen),
             Bool.or(Bool.not(active),more))))),
           stop: Done(sentinel,inside,seen,active) ->
             {select(sentinel,inside,active,i,next) == S.word(i) : S.Value} -> P,
           take: Step(sentinel,inside,seen,active) ->
             {select(sentinel,inside,active,i,next) == next : S.Value} -> A.Truth(more) -> P) -> P:
  match sentinel inside seen active:
    case True{} _ _ _:
      stop(Unit{},{==})
    case False{} False{} _ _:
      match ok:
    case False{} True{} True{} _:
      match ok:
    case False{} True{} False{} False{}:
      stop(Unit{},{==})
    case False{} True{} False{} True{}:
      take(Unit{},{==},ok)

def extend(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
           +gate: S.Gate, +visited: List<&2,Nat>, +i: Nat, +v: S.Value, +w: S.Value,
           step: Step(S.stops(gate,Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.seen(visited,i),
             S.follows(S.row_gate(gate),i,S.row_at(xs,i))), eq: {v == w : S.Value},
           rest: Answer(n,xs,key,narrow,gate,i <> visited,L.next(xs,key,narrow,i),w)) ->
  Answer(1n+n,xs,key,narrow,gate,visited,i,v):
  (ids,+j,path,len,end) = rest
  (i <> ids,j,({==},step,path),len,
    %Equal.sym(S.Value,v,w,eq) : {_ == S.word(j) : S.Value}
    end)

def witness(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
            +gate: S.Gate, +visited: List<&2,Nat>, +i: Nat,
            ok: A.Truth(S.acyclic(n,xs,key,narrow,gate,visited,i))) ->
  Answer(n,xs,key,narrow,gate,visited,i,follow(n,xs,key,narrow,gate,i)):
  match n:
    case 0n:
      match ok:
    case 1n+ +k:
      +j = L.next(xs,key,narrow,i)
      +v = follow(1n+k,xs,key,narrow,gate,i)
      +w = follow(k,xs,key,narrow,gate,j)
      decide(Answer(1n+k,xs,key,narrow,gate,visited,i,v),
        S.stops(gate,Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.seen(visited,i),
        S.follows(S.row_gate(gate),i,S.row_at(xs,i)),S.acyclic(k,xs,key,narrow,gate,i <> visited,j),
        i,w,ok,
        done => eq => (Nil{},i,({==},done),Unit{},eq),
        step => eq => more => extend(k,xs,key,narrow,gate,visited,i,v,w,step,eq,
          witness(k,xs,key,narrow,gate,i <> visited,j,more)))

def condition(+xs: List<&2,List<&2,Nat>>, key: Nat, narrow: Bool, gate: S.Gate, i: Nat) -> S.Value:
  S.bit(S.acyclic(1n+S.rows(xs),xs,key,narrow,gate,Nil{},i))

law finite:
  for +xs: List<&2,List<&2,Nat>>
  for +key: Nat
  for +narrow: Bool
  for +gate: S.Gate
  for +i: Nat
  for ok: {condition(xs,key,narrow,gate,i) == S.bit(True{}) : S.Value}
  Answer(1n+S.rows(xs),xs,key,narrow,gate,Nil{},i,follow(1n+S.rows(xs),xs,key,narrow,gate,i))

def finite(xs,key,narrow,gate,i,ok):
  +xs = xs
  +key = key
  +narrow = narrow
  +gate = gate
  +i = i
  witness(1n+S.rows(xs),xs,key,narrow,gate,Nil{},i,
    %Equal.sym(S.Value,condition(xs,key,narrow,gate,i),S.bit(True{}),ok) : L.Enabled(_)
    Unit{})
