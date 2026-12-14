import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Chains.bend as C
import ./Complement.bend as Twice
import ./Links.bend as L
import ./PathComplete.bend as D
import ./Refine.bend as R
import ./Residue.bend as N
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./SignedOrder.bend as O

# Count the unvisited IDs in [0,n). This quantity, unlike the last ID,
# strictly decreases even when a link points forward.
def slot(seen: Bool, n: Nat) -> Nat:
  match seen:
    case True{}:
      n
    case False{}:
      1n+n

def available(n: Nat, +ids: List<&2,Nat>) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+ +k:
      slot(S.seen(ids,k),available(k,ids))

def full(n: Nat) -> {available(n,Nil{}) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      %full(k) : {1n+available(k,Nil{}) == 1n+_ : Nat}
      {==}

def apart(+x: Nat, +k: Nat, outside: Z.Below(k,x)) -> {Nat.is_eq(x,k) == False{} : Bool}:
  %Equal.sym(Cmp,Nat.cmp(x,k),GT{},O.greater(x,k,outside)) : {Cmp.is_eq(_) == False{} : Bool}
  {==}

def outside(n: Nat, +x: Nat, +ids: List<&2,Nat>, far: Z.Below(n,1n+x)) ->
  {available(n,x <> ids) == available(n,ids) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      L.twice(Z.Below(1n+k,1n+x),{available(1n+k,x <> ids) == available(1n+k,ids) : Nat},
        Twice.twice(1n+k,1n+x,far),a => b =>
        %Equal.sym(Bool,Nat.is_eq(x,k),False{},apart(x,k,a)) :
          {slot(Bool.or(_,S.seen(ids,k)),available(k,x <> ids)) == available(1n+k,ids) : Nat}
        %outside(k,x,ids,B.lower(k,1n+x,b)) :
          {slot(S.seen(ids,k),available(k,x <> ids)) == slot(S.seen(ids,k),_) : Nat}
        {==})

def prefix(-P: Type, x: Nat, n: Nat, bound: Z.Below(x,1n+n),
           last: {x == n : Nat} -> P, earlier: Z.Below(x,n) -> P) -> P:
  match x n:
    case 0n 0n:
      last({==})
    case 0n 1n+k:
      earlier(Unit{})
    case 1n+i 0n:
      Empty.absurd(P,B.impossible(i,bound))
    case 1n+ +i 1n+k:
      prefix(P,i,k,bound,
        eq => last(%eq : {1n+i == 1n+_ : Nat} {==}),
        inside => earlier(inside))

def vacant(seen: Bool, free: A.Truth(Bool.not(seen))) -> {seen == False{} : Bool}:
  match seen:
    case True{}:
      match free:
    case False{}:
      {==}

def Removed(+n: Nat, x: Nat, +ids: List<&2,Nat>) -> Type:
  A.Truth(Bool.not(S.seen(ids,x))) ->
    {available(n,ids) == 1n+available(n,x <> ids) : Nat}

def latest(+k: Nat, +ids: List<&2,Nat>, free: A.Truth(Bool.not(S.seen(ids,k)))) ->
  {available(1n+k,ids) == 1n+available(1n+k,k <> ids) : Nat}:
  %Equal.sym(Bool,S.seen(ids,k),False{},vacant(S.seen(ids,k),free)) :
    {slot(_,available(k,ids)) == 1n+available(1n+k,k <> ids) : Nat}
  %Equal.sym(Bool,Nat.is_eq(k,k),True{},Q.reflexive(k)) :
    {1n+available(k,ids) == 1n+slot(Bool.or(_,S.seen(ids,k)),available(k,k <> ids)) : Nat}
  %outside(k,k,ids,N.self(k)) : {1n+_ == 1n+available(k,k <> ids) : Nat}
  {==}

def carry(seen: Bool, +n: Nat, +m: Nat, eq: {n == 1n+m : Nat}) ->
  {slot(seen,n) == 1n+slot(seen,m) : Nat}:
  match seen:
    case True{}:
      eq
    case False{}:
      %eq : {1n+n == 1n+_ : Nat}
      {==}

def previous(+k: Nat, +x: Nat, +ids: List<&2,Nat>, before: Z.Below(x,k),
             ih: Removed(k,x,ids)) -> Removed(1n+k,x,ids):
  free =>
    %Equal.sym(Cmp,Nat.cmp(x,k),LT{},O.less(x,k,before)) :
      {available(1n+k,ids) == 1n+slot(Bool.or(Cmp.is_eq(_),S.seen(ids,k)),available(k,x <> ids)) : Nat}
    carry(S.seen(ids,k),available(k,ids),available(k,x <> ids),ih(free))

def remove(n: Nat, +x: Nat, +ids: List<&2,Nat>, bound: Z.Below(x,n)) -> Removed(n,x,ids):
  match n:
    case 0n:
      Empty.absurd(Removed(0n,x,ids),B.impossible(x,bound))
    case 1n+ +k:
      prefix(Removed(1n+k,x,ids),x,k,bound,
        eq => %Equal.sym(Nat,x,k,eq) : Removed(1n+k,_,ids) free => latest(k,ids,free),
        inside => L.twice(Z.Below(x,k),Removed(1n+k,x,ids),Twice.twice(x,k,inside),
          a => b => previous(k,x,ids,a,remove(k,x,ids,b))))

def terminal(sentinel: Bool, inside: Bool, seen: Bool, active: Bool, +i: Nat, v: S.Value,
             done: C.Done(sentinel,inside,seen,active)) ->
  {C.select(sentinel,inside,active,i,v) == S.word(i) : S.Value}:
  match sentinel inside seen active:
    case True{} _ _ _:
      {==}
    case False{} False{} _ _:
      match done:
    case False{} True{} True{} _:
      match done:
    case False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{}:
      match done:

def move(sentinel: Bool, inside: Bool, seen: Bool, active: Bool, i: Nat, +v: S.Value, +w: S.Value,
         step: C.Step(sentinel,inside,seen,active),
         go: A.Truth(inside) -> A.Truth(Bool.not(seen)) -> {v == w : S.Value}) ->
  {C.select(sentinel,inside,active,i,v) == w : S.Value}:
  match sentinel inside seen active:
    case True{} _ _ _:
      match step:
    case False{} False{} _ _:
      match step:
    case False{} True{} True{} _:
      match step:
    case False{} True{} False{} False{}:
      match step:
    case False{} True{} False{} True{}:
      go(Unit{},Unit{})

def pay(+n: Nat, +k: Nat, +x: Nat, +visited: List<&2,Nat>, inside: A.Truth(Nat.is_lt(x,n)),
        fresh: A.Truth(Bool.not(S.seen(visited,x))), room: Z.Below(available(n,visited),1n+k)) ->
  Z.Below(available(n,x <> visited),k):
  %remove(n,x,visited,N.below(x,n,inside),fresh) : Z.Below(_,1n+k)
  room

# One more visit than the number of unvisited IDs suffices for
# every path, regardless of the budget used to discover that path.
def realize(ids: List<&2,Nat>, budget: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
            +gate: S.Gate, +visited: List<&2,Nat>, +i: Nat, +j: Nat,
            room: Z.Below(available(S.rows(xs),visited),budget),
            path: C.Path(ids,xs,key,narrow,gate,visited,i,j)) ->
  {C.follow(budget,xs,key,narrow,gate,i) == S.word(j) : S.Value}:
  match ids budget:
    case _ 0n:
      Empty.absurd({S.Fault{} == S.word(j) : S.Value},B.impossible(available(S.rows(xs),visited),room))
    case Nil{} 1n+ +k:
      (eq,done) = path
      %eq : {C.follow(1n+k,xs,key,narrow,gate,i) == S.word(_) : S.Value}
      terminal(S.stops(gate,Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.seen(visited,i),
        S.follows(S.row_gate(gate),i,S.row_at(xs,i)),i,
        C.follow(k,xs,key,narrow,gate,L.next(xs,key,narrow,i)),done)
    case x <> tail 1n+ +k:
      (eq,step,rest) = path
      +dest = L.next(xs,key,narrow,i)
      move(S.stops(gate,Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.seen(visited,i),
        S.follows(S.row_gate(gate),i,S.row_at(xs,i)),i,C.follow(k,xs,key,narrow,gate,dest),S.word(j),step,
        inside => fresh => realize(tail,k,xs,key,narrow,gate,i <> visited,dest,j,
          pay(S.rows(xs),k,i,visited,inside,fresh,room),rest))

def extract(+n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +gate: S.Gate, +i: Nat,
            ok: D.Verified(False{},S.acyclic(n,xs,key,narrow,gate,Nil{},i))) ->
  C.Answer(n,xs,key,narrow,gate,Nil{},i,C.follow(n,xs,key,narrow,gate,i)):
  (free,valid) = ok
  C.witness(n,xs,key,narrow,gate,Nil{},i,valid)

def enough(n: Nat, +budget: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool,
           +gate: S.Gate, +i: Nat, +v: S.Value, room: Z.Below(S.rows(xs),budget),
           answer: C.Answer(n,xs,key,narrow,gate,Nil{},i,v)) ->
  {C.follow(budget,xs,key,narrow,gate,i) == v : S.Value}:
  (ids,+j,path,len,end) = answer
  %Equal.sym(S.Value,v,S.word(j),end) : {C.follow(budget,xs,key,narrow,gate,i) == _ : S.Value}
  realize(ids,budget,xs,key,narrow,gate,Nil{},i,j,
    %Equal.sym(Nat,available(S.rows(xs),Nil{}),S.rows(xs),full(S.rows(xs))) : Z.Below(_,budget)
    room,path)

law complete:
  for +n: Nat
  for +budget: Nat
  for +xs: List<&2,List<&2,Nat>>
  for +key: Nat
  for +narrow: Bool
  for +gate: S.Gate
  for +i: Nat
  for room: Z.Below(S.rows(xs),budget)
  for ok: R.Defined(C.follow(n,xs,key,narrow,gate,i))
  {C.follow(budget,xs,key,narrow,gate,i) == C.follow(n,xs,key,narrow,gate,i) : S.Value}

def complete(n,budget,xs,key,narrow,gate,i,room,ok):
  +n = n
  +xs = xs
  +key = key
  +narrow = narrow
  +gate = gate
  +i = i
  enough(n,budget,xs,key,narrow,gate,i,C.follow(n,xs,key,narrow,gate,i),room,
    extract(n,xs,key,narrow,gate,i,D.check(n,xs,key,narrow,gate,Nil{},i,Unit{},ok)))

def same(+x: S.Value, +y: S.Value, forward: R.Defined(x) -> {y == x : S.Value},
         backward: R.Defined(y) -> {x == y : S.Value}) -> {x == y : S.Value}:
  match x y:
    case S.Fault{} S.Fault{}:
      {==}
    case S.Fault{} S.Good{b}:
      backward(Unit{})
    case S.Good{a} +v:
      Equal.sym(S.Value,v,S.Good{a},forward(Unit{}))

law stable:
  for +budget: Nat
  for +xs: List<&2,List<&2,Nat>>
  for +key: Nat
  for +narrow: Bool
  for +gate: S.Gate
  for +i: Nat
  for room: Z.Below(S.rows(xs),budget)
  {C.follow(budget,xs,key,narrow,gate,i) == C.follow(1n+S.rows(xs),xs,key,narrow,gate,i) : S.Value}

def stable(budget,xs,key,narrow,gate,i,room):
  +budget = budget
  +xs = xs
  +key = key
  +narrow = narrow
  +gate = gate
  +i = i
  +n : Nat = 1n+S.rows(xs)
  same(C.follow(budget,xs,key,narrow,gate,i),C.follow(n,xs,key,narrow,gate,i),
    ok => complete(budget,n,xs,key,narrow,gate,i,N.self(S.rows(xs)),ok),
    ok => complete(n,budget,xs,key,narrow,gate,i,room,ok))

# A smaller budget can fail, but cannot produce a different value.
# From the cutoff onwards even failures agree.
def Cutoff(rows: Nat, n: Nat, v: S.Value, standard: S.Value) -> Type:
  (R.Defined(v) -> {v == standard : S.Value}) &
  (Z.Below(rows,n) -> {v == standard : S.Value})

def cutoff(+n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +narrow: Bool, +gate: S.Gate, +i: Nat) ->
  Cutoff(S.rows(xs),n,C.follow(n,xs,key,narrow,gate,i),C.follow(1n+S.rows(xs),xs,key,narrow,gate,i)):
  +m : Nat = 1n+S.rows(xs)
  (ok => Equal.sym(S.Value,C.follow(m,xs,key,narrow,gate,i),C.follow(n,xs,key,narrow,gate,i),
    complete(n,m,xs,key,narrow,gate,i,N.self(S.rows(xs)),ok)),
   room => stable(n,xs,key,narrow,gate,i,room))

def restrict(inside: Bool, rows: Nat, n: Nat, v: S.Value, w: S.Value, proof: Cutoff(rows,n,v,w)) ->
  Cutoff(rows,n,S.within(inside,v),S.within(inside,w)):
  match inside:
    case True{}:
      proof
    case False{}:
      (ok => {==},room => {==})

def transfer(+rows: Nat, +n: Nat, +v: S.Value, +w: S.Value, +x: S.Value, +y: S.Value,
             left: {v == x : S.Value}, right: {w == y : S.Value}, proof: Cutoff(rows,n,x,y)) ->
  Cutoff(rows,n,v,w):
  %Equal.sym(S.Value,v,x,left) : Cutoff(rows,n,_,w)
  %Equal.sym(S.Value,w,y,right) : Cutoff(rows,n,x,_)
  proof

def answer(+x: S.Value, +y: S.Value, +n: Nat, proof: Cutoff(n,1n+n,x,y)) -> {x == y : S.Value}:
  (smaller,sufficient) = proof
  sufficient(N.self(n))
