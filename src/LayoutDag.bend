import Base
import ./Bounds.bend as A
import ./Semantics.bend as S
import ./Sequence.bend as Q

# A finite unfolding of the size or frame equation. Repeated occurrences
# use one key. Operators act on nonnegative magnitudes after their stored
# widths, guards and intermediate arithmetic have been checked.
type Op is Data:
  Sum{}
  Subtract{}
  Largest{}
  Promote{}

def apply(op: Op, +x: Nat, +y: Nat) -> Nat:
  match op:
    case Sum{}: Nat.add(x,y)
    case Subtract{}: Nat.sub(x,y)
    case Largest{}: Bool.pick(Nat,Nat.is_lt(x,y),y,x)
    case Promote{}: Bool.pick(Nat,Nat.is_eq(x,0n),0n,y)

type Term is Data:
  Constant{number: Nat}
  Combine{op: Op, left: Term, right: Term}
  Query{key: Nat, body: Term}

def fresh(t: Term) -> Nat:
  match t:
    case Constant{n}: n
    case Combine{op,x,y}: apply(op,fresh(x),fresh(y))
    case Query{i,body}: fresh(body)

def descends(+i: Nat, +ranks: List<&2,Nat>, limit: Nat) -> Bool:
  Bool.and(Nat.is_lt(i,S.count(ranks)),Nat.is_lt(S.cell(ranks,i),limit))

def valid(t: Term, +answers: List<&2,Nat>, +ranks: List<&2,Nat>, +limit: Nat) -> Bool:
  match t:
    case Constant{n}: True{}
    case Combine{op,l,r}: Bool.and(valid(l,answers,ranks,limit),valid(r,answers,ranks,limit))
    case Query{+i,+body}:
      Bool.and(descends(i,ranks,limit),Bool.and(Nat.is_lt(i,S.count(answers)),
        Bool.and(Nat.is_eq(fresh(body),S.cell(answers,i)),valid(body,answers,ranks,S.cell(ranks,i)))))

# Only active entries are represented. A lookup returns the most
# recently computed answer, including a write by a preceding sibling.
type Cache is Data:
  EmptyCache{}
  Saved{key: Nat, value: Nat, older: Cache}

def lookup(c: Cache, +i: Nat) -> Maybe<&2,Nat>:
  match c:
    case EmptyCache{}: None{}
    case Saved{key,v,rest}: Bool.pick(Maybe<&2,Nat>,Nat.is_eq(key,i),Some{v},lookup(rest,i))

def sound(c: Cache, +answers: List<&2,Nat>) -> Bool:
  match c:
    case EmptyCache{}: True{}
    case Saved{key,v,rest}: Bool.and(Nat.is_eq(v,S.cell(answers,key)),sound(rest,answers))

type Outcome is Data:
  Computed{number: Nat, state: Cache, completed: Bool}

def value(x: Outcome) -> Nat:
  match x:
    case Computed{n,c,b}: n

def state(x: Outcome) -> Cache:
  match x:
    case Computed{n,c,b}: c

def completed(x: Outcome) -> Bool:
  match x:
    case Computed{n,c,b}: b

def pair(op: Op, +a: Outcome, +b: Outcome) -> Outcome:
  Computed{apply(op,value(a),value(b)),state(b),Bool.and(completed(a),completed(b))}

def enter(allowed: Bool, prior: Maybe<&2,Nat>, c: Cache, i: Nat, +miss: Outcome) -> Outcome:
  match allowed prior:
    case False{} _: Computed{0n,c,False{}}
    case True{} Some{n}: Computed{n,c,True{}}
    case True{} None{}: Computed{value(miss),Saved{i,value(miss),state(miss)},completed(miss)}

def run(t: Term, +c: Cache, +ranks: List<&2,Nat>, +limit: Nat) -> Outcome:
  match t:
    case Constant{n}: Computed{n,c,True{}}
    case Combine{op,l,r}:
      +left = run(l,c,ranks,limit)
      pair(op,left,run(r,state(left),ranks,limit))
    case Query{+i,body}:
      enter(descends(i,ranks,limit),lookup(c,i),c,i,run(body,c,ranks,S.cell(ranks,i)))

def truth(+b: Bool, yes: {b == True{} : Bool}) -> A.Truth(b):
  %Equal.sym(Bool,b,True{},yes) : A.Truth(_)
  Unit{}

def agrees(h: Maybe<&2,Nat>, n: Nat) -> Type:
  match h:
    case None{}: Unit
    case Some{v}: {v == n : Nat}

def selected(+same: Bool, +i: Nat, +j: Nat, +x: Nat, +rest: Maybe<&2,Nat>, +answers: List<&2,Nat>,
             keys: {Nat.is_eq(j,i) == same : Bool},
             eq: {x == S.cell(answers,j) : Nat}, ok: agrees(rest,S.cell(answers,i))) ->
  agrees(Bool.pick(Maybe<&2,Nat>,same,Some{x},rest),S.cell(answers,i)):
  match same:
    case False{}: ok
    case True{}:
      %Q.identical(j,i,truth(Nat.is_eq(j,i),keys)) : {x == S.cell(answers,_) : Nat}
      eq

def left(+a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def right(+a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: Empty.absurd({b == True{} : Bool},truth(False{},ok))

def retrieve(+c: Cache, +i: Nat, +answers: List<&2,Nat>, +ok: {sound(c,answers) == True{} : Bool}) ->
  agrees(lookup(c,i),S.cell(answers,i)):
  match c:
    case EmptyCache{}: Unit{}
    case Saved{+j,+v,+rest}:
      +same = Nat.is_eq(v,S.cell(answers,j))
      +tail = sound(rest,answers)
      here = truth(same,left(same,tail,ok))
      there = right(same,tail,ok)
      selected(Nat.is_eq(j,i),i,j,v,lookup(rest,i),answers,{==},Q.identical(v,S.cell(answers,j),here),
        retrieve(rest,i,answers,there))

def Correct(+result: Outcome, expected: Nat, answers: List<&2,Nat>) -> Type:
  {value(result) == expected : Nat} &
  ({completed(result) == True{} : Bool} & {sound(state(result),answers) == True{} : Bool})

def store(+x: Nat, +y: Nat, +tail: Bool, eq: {x == y : Nat}, ok: {tail == True{} : Bool}) ->
  {Bool.and(Nat.is_eq(x,y),tail) == True{} : Bool}:
  %eq : {Bool.and(Nat.is_eq(x,_),tail) == True{} : Bool}
  %Equal.sym(Bool,Nat.is_eq(x,x),True{},Q.reflexive(x)) : {Bool.and(_,tail) == True{} : Bool}
  ok

def save(+body: Outcome, +i: Nat, +expected: Nat, +answers: List<&2,Nat>,
         eq: {expected == S.cell(answers,i) : Nat}, child: Correct(body,expected,answers)) ->
  Correct(Computed{value(body),Saved{i,value(body),state(body)},completed(body)},expected,answers):
  (answer,(done,cache)) = child
  +answer = answer
  (answer,(done,store(value(body),S.cell(answers,i),sound(state(body),answers),
    Equal.trans(Nat,value(body),expected,S.cell(answers,i),answer,eq),cache)))

def use(+prior: Maybe<&2,Nat>, +c: Cache, +i: Nat, +miss: Outcome, +expected: Nat, +answers: List<&2,Nat>,
        hit: agrees(prior,S.cell(answers,i)),
        ok: {sound(c,answers) == True{} : Bool}, eq: {expected == S.cell(answers,i) : Nat},
        child: Correct(miss,expected,answers)) ->
  Correct(enter(True{},prior,c,i,miss),expected,answers):
  match prior:
    case None{}: save(miss,i,expected,answers,eq,child)
    case Some{v}:
      ((%Equal.sym(Nat,expected,S.cell(answers,i),eq) : {v == _ : Nat} hit),({==},ok))

def combine(+op: Op, +a: Outcome, +b: Outcome, +x: Nat, +y: Nat, +answers: List<&2,Nat>,
            first: {value(a) == x : Nat}, completed_a: {completed(a) == True{} : Bool},
            second: Correct(b,y,answers)) ->
  Correct(pair(op,a,b),apply(op,x,y),answers):
  (answer,(done,cache)) = second
  (%first : {apply(op,value(a),value(b)) == apply(op,_,y) : Nat}
   %answer : {apply(op,value(a),value(b)) == apply(op,value(a),_) : Nat}
   {==},
   (%Equal.sym(Bool,completed(a),True{},completed_a) :
     {Bool.and(_,completed(b)) == True{} : Bool}
    done, cache))

def join(+op: Op, +a: Outcome, +b: Outcome, +x: Nat, +y: Nat, +answers: List<&2,Nat>,
         first: Correct(a,x,answers),
         second: @ok:{sound(state(a),answers) == True{} : Bool} -> Correct(b,y,answers)) ->
  Correct(pair(op,a,b),apply(op,x,y),answers):
  (v,(done,cache)) = first
  combine(op,a,b,x,y,answers,v,done,second(cache))

law correct:
  for +t: Term
  for +c: Cache
  for +answers: List<&2,Nat>
  for +ranks: List<&2,Nat>
  for +limit: Nat
  for +ok: {valid(t,answers,ranks,limit) == True{} : Bool}
  for +cache: {sound(c,answers) == True{} : Bool}
  Correct(run(t,c,ranks,limit),fresh(t),answers)

def correct(t,c,answers,ranks,limit,ok,cache):
  match t:
    case Constant{n}: ({==},({==},cache))
    case Combine{+op,+a,+b}:
      +first = run(a,c,ranks,limit)
      +last = run(b,state(first),ranks,limit)
      +l = valid(a,answers,ranks,limit)
      +r = valid(b,answers,ranks,limit)
      join(op,first,last,fresh(a),fresh(b),answers,
        correct(a,c,answers,ranks,limit,left(l,r,ok),cache),
        updated => correct(b,state(first),answers,ranks,limit,right(l,r,ok),updated))
    case Query{+i,+body}:
      +rank = S.cell(ranks,i)
      +guard = descends(i,ranks,limit)
      +inside = Nat.is_lt(i,S.count(answers))
      +local = Nat.is_eq(fresh(body),S.cell(answers,i))
      +more = valid(body,answers,ranks,rank)
      +rest = Bool.and(inside,Bool.and(local,more))
      +sub = right(inside,Bool.and(local,more),right(guard,rest,ok))
      +miss = run(body,c,ranks,rank)
      %Equal.sym(Bool,guard,True{},left(guard,rest,ok)) :
        Correct(enter(_,lookup(c,i),c,i,miss),fresh(body),answers)
      use(lookup(c,i),c,i,miss,fresh(body),answers,retrieve(c,i,answers,cache),cache,
        Q.identical(fresh(body),S.cell(answers,i),truth(local,left(local,more,sub))),
        correct(body,c,answers,ranks,rank,right(local,more,sub),cache))

def away(t: Term, +q: Nat) -> Bool:
  match t:
    case Constant{n}: True{}
    case Combine{op,a,b}: Bool.and(away(a,q),away(b,q))
    case Query{i,body}: Bool.and(Bool.not(Nat.is_eq(i,q)),away(body,q))

def distinct(+x: Bool, proof: A.Truth(Bool.not(x))) -> {x == False{} : Bool}:
  match x:
    case True{}: match proof:
    case False{}: {==}

def retain(+guard: Bool, +prior: Maybe<&2,Nat>, +c: Cache, +i: Nat, +miss: Outcome, +q: Nat,
           other: {Nat.is_eq(i,q) == False{} : Bool},
           child: {lookup(state(miss),q) == lookup(c,q) : Maybe<&2,Nat>}) ->
  {lookup(state(enter(guard,prior,c,i,miss)),q) == lookup(c,q) : Maybe<&2,Nat>}:
  match guard prior:
    case False{} _: {==}
    case True{} Some{n}: {==}
    case True{} None{}:
      %Equal.sym(Bool,Nat.is_eq(i,q),False{},other) :
        {Bool.pick(Maybe<&2,Nat>,_,Some{value(miss)},lookup(state(miss),q)) == lookup(c,q) : Maybe<&2,Nat>}
      child

law frame:
  for +t: Term
  for +c: Cache
  for +ranks: List<&2,Nat>
  for +limit: Nat
  for +q: Nat
  for +outside: {away(t,q) == True{} : Bool}
  {lookup(state(run(t,c,ranks,limit)),q) == lookup(c,q) : Maybe<&2,Nat>}

def frame(t,c,ranks,limit,q,outside):
  match t:
    case Constant{n}: {==}
    case Combine{op,+a,+b}:
      +mid = state(run(a,c,ranks,limit))
      Equal.trans(Maybe<&2,Nat>,lookup(state(run(b,mid,ranks,limit)),q),lookup(mid,q),lookup(c,q),
        frame(b,mid,ranks,limit,q,right(away(a,q),away(b,q),outside)),
        frame(a,c,ranks,limit,q,left(away(a,q),away(b,q),outside)))
    case Query{+i,+body}:
      +different = Bool.not(Nat.is_eq(i,q))
      +rank = S.cell(ranks,i)
      retain(descends(i,ranks,limit),lookup(c,i),c,i,run(body,c,ranks,rank),q,
        distinct(Nat.is_eq(i,q),truth(different,left(different,away(body,q),outside))),
        frame(body,c,ranks,rank,q,right(different,away(body,q),outside)))

# A second call at the same rank limit hits without any write.
def again(+c: Cache, +i: Nat, +x: Nat, +miss: Outcome) ->
  {enter(True{},lookup(Saved{i,x,c},i),Saved{i,x,c},i,miss) == Computed{x,Saved{i,x,c},True{}} : Outcome}:
  %Equal.sym(Bool,Nat.is_eq(i,i),True{},Q.reflexive(i)) :
    {enter(True{},Bool.pick(Maybe<&2,Nat>,_,Some{x},lookup(c,i)),Saved{i,x,c},i,miss) ==
     Computed{x,Saved{i,x,c},True{}} : Outcome}
  {==}

# A shared proof for constant leaves keeps large sizes symbolic.
def next(n: Nat) -> {Nat.is_lt(n,1n+n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+t: next(t)

def Leaf(+n: Nat, +rank: Nat, +c: Cache) -> Type:
  Correct(run(Query{0n,Constant{n}},c,[rank],1n+rank),n,[n])

def leaf(+n: Nat, +rank: Nat, +c: Cache, +ok: {sound(c,[n]) == True{} : Bool}) -> Leaf(n,rank,c):
  correct(Query{0n,Constant{n}},c,[n],[rank],1n+rank,
    (%Equal.sym(Bool,Nat.is_lt(rank,1n+rank),True{},next(rank)) :
      {Bool.and(_,Bool.and(Nat.is_eq(n,n),True{})) == True{} : Bool}
     store(n,n,True{},{==},{==})),ok)
