import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Positive.bend as P
import ./Residue.bend as R
import ./Threshold.bend as Th
import ./ProbeStep.bend as Pr
import ./Token.bend as Tk
import ./RowMatch.bend as F
import ./RowRange.bend as D

def active(+v: Bool, proof: {v == True{} : Bool}) -> A.Truth(v):
  %Equal.sym(Bool,v,True{},proof) : A.Truth(_) Unit{}

def less(+x: Nat, +y: Nat, proof: {Nat.is_lt(x,y) == True{} : Bool}) -> Z.Below(x,y):
  R.below(x,y,active(Nat.is_lt(x,y),proof))

def room(+w: Nat,+i: Nat,+limit: Nat,+inside: {Nat.is_lt(i,limit) == True{} : Bool},small: Z.Below(limit,w)) ->
  {Nat.is_lt(1n+i,w) == True{} : Bool}:
  R.smaller(1n+i,w,Th.grow(1n+i,1n+limit,w,less(i,limit,inside),small))

def one(+i: Nat,fit: {Nat.is_lt(1n+i,Z.weight(63n)) == True{} : Bool}) ->
  {D.increment(S.Exact{},i) == S.word(1n+i) : S.Value}:
  Pr.plus_one(63n,i,less(1n+i,Z.weight(63n),fit))

# If i < limit and the declared limit fits, reading i stays in
# bounds and computing i+1 cannot overflow the signed cursor.
def advance(+k: Nat, +signed: Bool, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +q: F.Query,
            +inside: {Nat.is_lt(i,limit) == True{} : Bool}, legal: D.admitted(limit,xs),
            rec: Z.Below(1n+i,Z.weight(63n)) ->
              {D.run(1n+k,S.Exact{},signed,1n+i,limit,xs,q) == S.Good{F.first(k,1n+i,limit,xs,q)} : S.Value}) ->
  {S.within(Nat.is_lt(i,S.rows(xs)),F.decide(q,S.row_at(xs,i),
    S.seq(D.increment(S.Exact{},i),D.run(1n+k,S.Exact{},signed,D.next(i),limit,xs,q)))) ==
   S.Good{F.select(q,S.row_at(xs,i),F.first(k,1n+i,limit,xs,q))} : S.Value}:
  (small,bounded) = legal
  +bound = S.rows(xs)
  +ok = Nat.is_lt(i,bound)
  +row = S.row_at(xs,i)
  +rest = F.first(k,1n+i,limit,xs,q)
  +run = D.run(1n+k,S.Exact{},signed,D.next(i),limit,xs,q)
  +inc = D.increment(S.Exact{},i)
  +fit = room(Z.weight(63n),i,limit,inside,small)
  %Equal.sym(Bool,ok,True{},R.smaller(i,bound,Th.grow(i,limit,bound,less(i,limit,inside),bounded))) :
    {S.within(_,F.decide(q,row,S.seq(inc,run))) == S.Good{F.select(q,row,rest)} : S.Value}
  %Equal.sym(S.Value,inc,S.word(1n+i),one(i,fit)) :
    {F.decide(q,row,S.seq(_,run)) == S.Good{F.select(q,row,rest)} : S.Value}
  %Equal.sym(Nat,D.next(i),1n+i,D.incremented(i,less(1n+i,Z.weight(63n),fit))) :
    {F.decide(q,row,D.run(1n+k,S.Exact{},signed,_,limit,xs,q)) == S.Good{F.select(q,row,rest)} : S.Value}
  F.chosen(q,row,D.run(1n+k,S.Exact{},signed,1n+i,limit,xs,q),rest,rec(less(1n+i,Z.weight(63n),fit)))

def base(order: Cmp, +i: Nat, +limit: Nat, inrow: Bool, +q: F.Query, body: S.Value,
         cmp: {Nat.cmp(i,limit) == order : Cmp}, room: D.enough(0n,i,limit)) ->
  {D.gate(order,inrow,q,body) == S.Good{F.fallback(q)} : S.Value}:
  match order:
    case LT{}:
      inside : {Nat.is_lt(i,limit) == True{} : Bool} =
        %Equal.sym(Cmp,Nat.cmp(i,limit),LT{},cmp) : {Cmp.is_lt(_) == True{} : Bool} {==}
      Empty.absurd({D.gate(LT{},inrow,q,body) == S.Good{F.fallback(q)} : S.Value},
        D.impossible(i,limit,less(i,limit,inside),room))
    case EQ{}: {==}
    case GT{}: {==}

def step(order: Cmp, +ok: Bool, +q: F.Query, +body: S.Value, +hit: S.Atom,
         proof: {Cmp.is_lt(order) == True{} : Bool} -> {S.within(ok,body) == S.Good{hit} : S.Value}) ->
  {D.gate(order,ok,q,body) == S.Good{Bool.pick(S.Atom,Cmp.is_lt(order),hit,F.fallback(q))} : S.Value}:
  match order:
    case LT{}: proof({==})
    case EQ{}: {==}
    case GT{}: {==}

def exact(n: Nat, +signed: Bool, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +q: F.Query,
          current: Z.Below(i,Z.weight(63n)), +small: {Nat.is_lt(limit,Z.weight(63n)) == True{} : Bool},
          +end: {Nat.is_lt(limit,1n+S.rows(xs)) == True{} : Bool}, bound: D.enough(n,i,limit)) ->
  {D.run(1n+n,S.Exact{},signed,i,limit,xs,q) == S.Good{F.first(n,i,limit,xs,q)} : S.Value}:
  match n:
    case 0n:
      +body = F.decide(q,S.row_at(xs,i),S.seq(D.increment(S.Exact{},i),S.Fault{}))
      +inrow = Nat.is_lt(i,S.rows(xs))
      %Equal.sym(Cmp,D.compare(signed,i,limit),Nat.cmp(i,limit),
         D.same(signed,i,limit,current,less(limit,Z.weight(63n),small))) :
        {D.gate(_,inrow,q,body) == S.Good{F.fallback(q)} : S.Value}
      base(Nat.cmp(i,limit),i,limit,inrow,q,body,{==},bound)
    case 1n+ +k:
      +body = F.decide(q,S.row_at(xs,i),S.seq(D.increment(S.Exact{},i),
        D.run(1n+k,S.Exact{},signed,D.next(i),limit,xs,q)))
      +inrow = Nat.is_lt(i,S.rows(xs))
      %Equal.sym(Cmp,D.compare(signed,i,limit),Nat.cmp(i,limit),
         D.same(signed,i,limit,current,less(limit,Z.weight(63n),small))) :
        {D.gate(_,inrow,q,body) == S.Good{F.first(1n+k,i,limit,xs,q)} : S.Value}
      step(Nat.cmp(i,limit),inrow,q,body,F.select(q,S.row_at(xs,i),F.first(k,1n+i,limit,xs,q)),
        +ok => advance(k,signed,i,limit,xs,q,ok,(less(limit,Z.weight(63n),small),less(limit,1n+S.rows(xs),end)),
          p => exact(k,signed,1n+i,limit,xs,q,p,small,end,D.forward(k,i,limit,bound))))

def bounded(+signed: Bool, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +q: F.Query, current: Z.Below(i,Z.weight(63n)),
            valid: D.admitted(limit,xs)) ->
  {D.run(1n+S.rows(xs),S.Exact{},signed,i,limit,xs,q) ==
    S.Good{F.first(S.rows(xs),i,limit,xs,q)} : S.Value}:
  (p,s) = valid
  +size = S.rows(xs)
  +end = R.smaller(limit,1n+size,s)
  exact(size,signed,i,limit,xs,q,current,R.smaller(limit,Z.weight(63n),p),end,
    Th.grow(limit,1n+size,1n+Nat.add(size,i),less(limit,1n+size,end),D.start(size,i)))

def both(+a: Bool, +v: S.Value, proof: {S.choose(S.bit(a),v,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {S.bit(a) == S.bit(True{}) : S.Value} & {v == S.bit(True{}) : S.Value}:
  match a:
    case True{}: ({==},proof)
    case False{}:
      Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value} & {v == S.bit(True{}) : S.Value},
        Tk.yes(S.bit(False{}),proof))

def count(+limit: Nat, +size: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(Z.high(63n,limit))),S.bit(Nat.is_le(limit,size)),S.bit(False{}))

def holds(b: Bool, proof: {S.bit(b) == S.bit(True{}) : S.Value}) -> A.Truth(b):
  match b:
    case True{}: Unit{}
    case False{}: Tk.yes(S.bit(False{}),proof)

def checked(+limit: Nat, +xs: List<&2,List<&2,Nat>>,
            eq: {S.bit(Bool.not(Z.high(63n,limit))) == S.bit(True{}) : S.Value} &
                {S.bit(Nat.is_le(limit,S.rows(xs))) == S.bit(True{}) : S.Value}) -> D.admitted(limit,xs):
  (p,bound) = eq
  +size = S.rows(xs)
  (P.below(63n,limit,p),R.below(limit,1n+size,
    %Equal.sym(Bool,Nat.is_lt(limit,1n+size),Nat.is_le(limit,size),Z.closed(limit,size)) :
      A.Truth(_) holds(Nat.is_le(limit,size),bound)))

def legal(+limit: Nat, +xs: List<&2,List<&2,Nat>>,
          ok: {count(limit,S.rows(xs)) == S.bit(True{}) : S.Value}) -> D.admitted(limit,xs):
  checked(limit,xs,both(Bool.not(Z.high(63n,limit)),S.bit(Nat.is_le(limit,S.rows(xs))),ok))

def left(+a: Bool, +v: S.Value, proof: {S.choose(S.bit(a),v,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {S.bit(a) == S.bit(True{}) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: proof

def right(+a: Bool, +v: S.Value, proof: {S.choose(S.bit(a),v,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {v == S.bit(True{}) : S.Value}:
  match a:
    case True{}: proof
    case False{}: Empty.absurd({v == S.bit(True{}) : S.Value},Tk.yes(S.bit(False{}),proof))

def same_count(+a: Nat, +b: Nat, +xs: List<&2,List<&2,Nat>>, eq: {a == b : Nat}, valid: D.admitted(a,xs)) ->
  D.admitted(b,xs):
  %eq : D.admitted(_,xs) valid
