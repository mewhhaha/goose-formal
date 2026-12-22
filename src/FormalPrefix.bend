import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./FormalGuard.bend as T
import ./FormalLimit.bend as L
import ./FormalPath.bend as P
import ./FormalSource.bend as U
import ./Residue.bend as R
import ./RowBound.bend as D
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as K

def Yes(v: S.Value) -> Type:
  {v == S.bit(True{}) : S.Value}

def gate(sign: Bool,x: Nat,b: Bool) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.order(sign,False{},x,0n))),S.bit(b),S.bit(False{}))

def check(c: S.Value,v: S.Value) -> S.Value:
  S.choose(c,v,S.bit(False{}))

def open(sign: Bool,+x: Nat,+b: Bool,+v: S.Value,ok: Yes(check(gate(sign,x,b),v))) ->
  {sign == False{} : Bool} & ({b == True{} : Bool} & Yes(v)):
  match sign:
    case True{}:
      Empty.absurd({True{} == False{} : Bool} & ({b == True{} : Bool} & Yes(v)),K.yes(S.bit(False{}),ok))
    case False{}:
      +ge = Nat.is_ge(x,0n)
      +inside : {check(S.bit(b),v) == S.bit(True{}) : S.Value} =
        %L.yes(ge,L.nonnegative(x)) : Yes(check(S.choose(S.bit(_),S.bit(b),S.bit(False{})),v))
        ok
      ({==},(L.yes(b,D.holds(b,D.left(b,v,inside))),D.right(b,v,inside)))

def index_ok(+xs: List<&2,List<&2,Nat>>,+j: Nat,+v: S.Value,
             pair: {Z.high(63n,j) == False{} : Bool} & ({Nat.is_lt(j,S.rows(xs)) == True{} : Bool} & Yes(v))) ->
  P.index(xs,j) & Yes(v):
  (sign,both) = pair
  (lt,rest) = both
  ((sign,D.less(j,S.rows(xs),lt)),rest)

def index(+xs: List<&2,List<&2,Nat>>,+j: Nat,+v: S.Value,
          ok: Yes(check(T.test(S.Lt{},S.word(j),S.table(xs)),v))) ->
  P.index(xs,j) & Yes(v):
  index_ok(xs,j,v,open(Z.high(63n,j),j,Nat.is_lt(j,S.rows(xs)),v,ok))

def room_ok(+xs: List<&2,List<&2,Nat>>,+n: Nat,+v: S.Value,
             pair: {Z.high(63n,n) == False{} : Bool} & ({Nat.is_le(n,S.rows(xs)) == True{} : Bool} & Yes(v))) ->
  Z.Below(n,1n+S.rows(xs)) & Yes(v):
  (sign,both) = pair
  (le,rest) = both
  (D.less(n,1n+S.rows(xs),Equal.trans(Bool,Nat.is_lt(n,1n+S.rows(xs)),Nat.is_le(n,S.rows(xs)),True{},
    Z.closed(n,S.rows(xs)),le)),rest)

def room(+xs: List<&2,List<&2,Nat>>,+n: Nat,+v: S.Value,
         ok: Yes(check(T.test(S.Le{},S.word(n),S.table(xs)),v))) ->
  Z.Below(n,1n+S.rows(xs)) & Yes(v):
  room_ok(xs,n,v,open(Z.high(63n,n),n,Nat.is_le(n,S.rows(xs)),v,ok))

def run(k: Nat,xs: List<&2,List<&2,Nat>>,n: Nat,i: Nat,j: Nat) -> S.Value:
  T.visits(1n+k,S.table(xs),S.word(n),P.pair(i,j))

def resume(k: Nat,+xs: List<&2,List<&2,Nat>>,n: Nat,+state: S.Value) -> S.Value:
  S.seq(state,T.visits(k,S.table(xs),S.word(n),state))

def go(k: Nat,+xs: List<&2,List<&2,Nat>>,n: Nat,i: Nat,j: Nat) -> S.Value:
  resume(k,xs,n,T.advance(P.pair(i,j),S.table(xs)))

def turn(b: Bool,+k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(b)),S.bit(True{}),go(k,xs,n,i,j))

def split(+k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,ok: Yes(run(k,xs,n,i,j))) ->
  P.index(xs,j) & Yes(turn(Nat.is_lt(i,n),k,xs,n,i,j)):
  index(xs,j,turn(Nat.is_lt(i,n),k,xs,n,i,j),ok)

def advance(+k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,ok: P.index(xs,j)) ->
  {go(1n+k,xs,n,i,j) == run(k,xs,n,1n+i,P.read(xs,j,6n)) : S.Value}:
  %Equal.sym(S.Value,P.get(xs,j,6n),S.word(P.read(xs,j,6n)),P.checked(xs,j,6n,ok)) :
    {resume(1n+k,xs,n,S.apply(~S.pair,S.word(1n+i),_)) == run(k,xs,n,1n+i,P.read(xs,j,6n)) : S.Value}
  {==}

def saved(+xs: List<&2,List<&2,Nat>>,+j: Nat,+v: S.Value,proof: P.index(xs,j) & Yes(v)) ->
  P.index(xs,j):
  (ok,rest) = proof
  ok

def taken(+k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,
          lt: {Nat.is_lt(i,n) == True{} : Bool},pair: P.index(xs,j) & Yes(turn(Nat.is_lt(i,n),1n+k,xs,n,i,j))) ->
  Yes(run(k,xs,n,1n+i,P.read(xs,j,6n))):
  (ok,rest) = pair
  %advance(k,xs,n,i,j,ok) : Yes(_)
  %lt : Yes(turn(_,1n+k,xs,n,i,j))
  rest

# Even a repeated cursor consumes one visit per link. A successful
# stop requires the current index but places no condition on next.
def prefix(d: Nat,k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,
           +eq: {n == Nat.add(i,d) : Nat},bound: Z.Below(d,1n+k),
           +ok: {run(k,xs,n,i,j) == S.bit(True{}) : S.Value}) ->
  P.prefix(d,xs,j):
  match d k:
    case 0n +r:
      saved(xs,j,turn(Nat.is_lt(i,n),r,xs,n,i,j),split(r,xs,n,i,j,ok))
    case 1n+ +t 0n:
      Empty.absurd(P.prefix(1n+t,xs,j),B.impossible(t,bound))
    case 1n+ +t 1n+ +r:
      lt : {Nat.is_lt(i,n) == True{} : Bool} =
        %Equal.sym(Nat,n,Nat.add(i,1n+t),eq) : {Nat.is_lt(i,_) == True{} : Bool} R.more(i,t)
      (saved(xs,j,turn(Nat.is_lt(i,n),1n+r,xs,n,i,j),split(1n+r,xs,n,i,j,ok)),
       prefix(t,r,xs,n,1n+i,P.read(xs,j,6n),P.forward(i,t,n,eq),bound,
         taken(r,xs,n,i,j,lt,split(1n+r,xs,n,i,j,ok))))

def begin(+xs: List<&2,List<&2,Nat>>,+f: Nat,+n: Nat) -> S.Value:
  resume(1n+S.rows(xs),xs,n,U.seed(xs,f))

def seed(+xs: List<&2,List<&2,Nat>>,+f: Nat,+n: Nat,ok: P.index(xs,f)) ->
  {begin(xs,f,n) == run(S.rows(xs),xs,n,0n,P.read(xs,f,4n)) : S.Value}:
  %Equal.sym(S.Value,P.get(xs,f,4n),S.word(P.read(xs,f,4n)),P.checked(xs,f,4n,ok)) :
    {resume(1n+S.rows(xs),xs,n,S.apply(~S.pair,S.word(0n),_)) ==
      run(S.rows(xs),xs,n,0n,P.read(xs,f,4n)) : S.Value}
  {==}

def start(+xs: List<&2,List<&2,Nat>>,+f: Nat,+n: Nat,proof: P.index(xs,f) & Yes(begin(xs,f,n))) ->
  Yes(run(S.rows(xs),xs,n,0n,P.read(xs,f,4n))):
  (ok,rest) = proof
  %seed(xs,f,n,ok) : Yes(_)
  rest

def initial(+xs: List<&2,List<&2,Nat>>,+f: Nat,+n: Nat) -> S.Value:
  check(T.test(S.Lt{},S.word(f),S.table(xs)),begin(xs,f,n))

def full(+xs: List<&2,List<&2,Nat>>,+f: Nat,+n: Nat,proof: Z.Below(n,1n+S.rows(xs)) & Yes(initial(xs,f,n))) ->
  P.valid(xs,f,n):
  (bound,rest) = proof
  +size : Nat = 1n+S.rows(xs)
  +lt = R.smaller(n,size,bound)
  +ok : {initial(xs,f,n) == S.bit(True{}) : S.Value} = rest
  (D.less(n,size,lt),(saved(xs,f,begin(xs,f,n),index(xs,f,begin(xs,f,n),ok)),
    prefix(n,S.rows(xs),xs,n,0n,P.read(xs,f,4n),{==},D.less(n,size,lt),
      start(xs,f,n,index(xs,f,begin(xs,f,n),ok)))))

def valid(+xs: List<&2,List<&2,Nat>>,+f: Nat,+n: Nat,ok: Yes(T.query(xs,f,S.word(n)))) ->
  P.valid(xs,f,n):
  full(xs,f,n,room(xs,n,initial(xs,f,n),ok))
