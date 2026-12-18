import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./RowMatch.bend as F
import ./RowReverse.bend as Rev
import ./DownBound.bend as DB
import ./DownSweep.bend as DS
import ./Residue.bend as R
import ./RowBound.bend as H
import ./BucketIndex.bend as Bi

# A reverse search over i32 columns. Read before moving to the
# predecessor, including the final read at index zero.
def load(t: S.Value,v: S.Value,col: Nat) -> S.Value:
  S.widen32(S.apply(~S.column,t,S.apply(~S.pair,v,S.word(col))))

def miss() -> S.Atom:
  S.Limit{True{},0n}

def probe(+t: S.Value,x: S.Value,+v: S.Value,col: Nat,p: S.Policy,tail: S.Value) -> S.Value:
  S.choose(S.binary(S.Eq{},p,load(t,v,0n),x),load(t,v,col),tail)

def turn(t: S.Value,x: S.Value,+v: S.Value,col: Nat,+p: S.Policy,tail: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe{},p,v,S.word(0n)),
    probe(t,x,v,col,p,S.seq(DS.step(v,p),tail)),S.Good{miss()})

def run(n: Nat,+t: S.Value,+x: S.Value,+v: S.Value,+col: Nat,+p: S.Policy) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k: turn(t,x,v,col,p,run(k,t,x,DS.step(v,p),col,p))

def scan(n: Nat,xs: List<&2,List<&2,Nat>>,x: Nat,i: Nat,col: Nat,p: S.Policy) -> S.Value:
  run(n,S.table(xs),S.word(x),S.word(i),col,p)

def enter(fuel: Nat,xs: List<&2,List<&2,Nat>>,x: Nat,+v: S.Value,col: Nat,p: S.Policy) -> S.Value:
  S.seq(v,run(1n+fuel,S.table(xs),S.word(x),v,col,p))

def start(+xs: List<&2,List<&2,Nat>>,x: Nat,col: Nat,+p: S.Policy) -> S.Value:
  enter(S.rows(xs),xs,x,DS.step(S.word(S.rows(xs)),p),col,p)

# The reference result chooses the highest matching index in [0,n).
# Its recursion uses a natural length, independent of signed decrements.
def field(xs: List<&2,List<&2,Nat>>,i: Nat,col: Nat) -> Nat:
  B.extend(31n,32n,S.cell(S.row_at(xs,i),col))

def last(n: Nat,+xs: List<&2,List<&2,Nat>>,+x: Nat,+col: Nat) -> S.Atom:
  match n:
    case 0n: miss()
    case 1n++i:
      Bool.pick(S.Atom,Nat.is_eq(field(xs,i,0n),x),S.Word{field(xs,i,col)},last(i,xs,x,col))

def read(+xs: List<&2,List<&2,Nat>>,+i: Nat,+col: Nat,inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {load(S.table(xs),S.word(i),col) == S.word(field(xs,i,col)) : S.Value}:
  +u = S.word(S.cell(S.row_at(xs,i),col))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
    {S.widen32(S.within(_,u)) == S.word(field(xs,i,col)) : S.Value}
  {==}

def done(+k: Nat,+xs: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+col: Nat,
         sign: {Z.high(63n,i) == True{} : Bool}) ->
  {scan(1n+k,xs,x,i,col,S.Exact{}) == S.Good{miss()} : S.Value}:
  +v = S.word(i)
  +d = DS.step(v,S.Exact{})
  +t = S.table(xs)
  +tail = S.seq(d,run(k,t,S.word(x),d,col,S.Exact{}))
  +body = probe(t,S.word(x),v,col,S.Exact{},tail)
  %Equal.sym(Bool,Z.high(63n,i),True{},sign) :
    {S.choose(S.bit(Cmp.is_ge(Z.order(_,False{},i,0n))),body,S.Good{miss()}) == S.Good{miss()} : S.Value}
  {==}

def empty(+k: Nat,+xs: List<&2,List<&2,Nat>>,+x: Nat,+col: Nat,+i: Nat,+eq: {i == 0n : Nat}) ->
  {enter(k,xs,x,DS.step(S.word(i),S.Exact{}),col,S.Exact{}) == S.Good{miss()} : S.Value}:
  ok : {S.safe(S.Minus{},63n,i,1n) == True{} : Bool} =
    %Equal.sym(Nat,i,0n,eq) : {S.safe(S.Minus{},63n,_,1n) == True{} : Bool} {==}
  %Equal.sym(S.Value,DS.step(S.word(i),S.Exact{}),S.word(DS.previous(i)),DB.subtract(i,ok)) :
    {enter(k,xs,x,_,col,S.Exact{}) == S.Good{miss()} : S.Value}
  done(k,xs,x,DS.previous(i),col,DB.wrapped(63n,i,eq))

def one(+xs: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+col: Nat,+tail: S.Value,
        clear: {Z.high(63n,i) == False{} : Bool}, +inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},
        ih: {tail == S.Good{last(i,xs,x,col)} : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),probe(S.table(xs),S.word(x),S.word(i),col,S.Exact{},tail),S.Good{miss()})
    == S.Good{last(1n+i,xs,x,col)} : S.Value}:
  +r : S.Value = S.Good{last(1n+i,xs,x,col)}
  +a = load(S.table(xs),S.word(i),0n)
  +b = load(S.table(xs),S.word(i),col)
  +hit = Nat.is_eq(field(xs,i,0n),x)
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(i,0n)),True{},DB.live(i,clear)) :
    {S.choose(S.bit(_),probe(S.table(xs),S.word(x),S.word(i),col,S.Exact{},tail),S.Good{miss()}) == r : S.Value}
  %Equal.sym(S.Value,a,S.word(field(xs,i,0n)),read(xs,i,0n,inside)) :
    {S.choose(S.binary(S.Eq{},S.Exact{},_,S.word(x)),b,tail) == r : S.Value}
  %Equal.sym(S.Value,b,S.word(field(xs,i,col)),read(xs,i,col,inside)) :
    {S.choose(S.bit(hit),_,tail) == r : S.Value}
  %Equal.sym(S.Value,tail,S.Good{last(i,xs,x,col)},ih) :
    {S.choose(S.bit(hit),S.word(field(xs,i,col)),_) == r : S.Value}
  F.choose(hit,S.Word{field(xs,i,col)},last(i,xs,x,col))

# A prefix of n rows consumes at most n decrements and a final sign
# test. The recursive call always uses the same table and a shorter prefix.
def walk(+n: Nat,+k: Nat,+xs: List<&2,List<&2,Nat>>,+x: Nat,+col: Nat,
         +v: Nat,eq: {v == n : Nat},
         +small: {Z.high(63n,n) == False{} : Bool}, bound: Z.Below(n,1n+S.rows(xs)), fuel: Z.Below(n,1n+k)) ->
  {enter(k,xs,x,DS.step(S.word(v),S.Exact{}),col,S.Exact{}) == S.Good{last(n,xs,x,col)} : S.Value}:
  match n k:
    case 0n rem: empty(rem,xs,x,col,v,eq)
    case 1n+i 0n:
      Empty.absurd({enter(0n,xs,x,DS.step(S.word(v),S.Exact{}),col,S.Exact{}) ==
        S.Good{last(1n+i,xs,x,col)} : S.Value},B.impossible(i,fuel))
    case 1n++i 1n++j:
      +clear = Rev.clear(i,small)
      +inside = R.smaller(i,S.rows(xs),bound)
      ih = walk(i,j,xs,x,col,i,{==},clear,B.lower(i,1n+S.rows(xs),H.less(i,S.rows(xs),inside)),fuel)
      +tail = enter(j,xs,x,DS.step(S.word(i),S.Exact{}),col,S.Exact{})
      %Equal.sym(Nat,v,1n+i,eq) :
        {enter(1n+j,xs,x,DS.step(S.word(_),S.Exact{}),col,S.Exact{}) == S.Good{last(1n+i,xs,x,col)} : S.Value}
      %Equal.sym(S.Value,DS.step(S.word(1n+i),S.Exact{}),S.word(i),DB.prior(1n+i,i,Rev.previous(61n,i,S.Exact{},small))) :
        {enter(1n+j,xs,x,_,col,S.Exact{}) == S.Good{last(1n+i,xs,x,col)} : S.Value}
      one(xs,x,i,col,tail,clear,inside,ih)

def clear(+negative: Bool,+n: Nat,
          ok: {S.bit(Cmp.is_ge(Z.order(negative,False{},n,0n))) == S.bit(True{}) : S.Value}) ->
  {negative == False{} : Bool}:
  match negative:
    case True{}: Empty.absurd({True{} == False{} : Bool},Bi.impossible(ok))
    case False{}: {==}

def correct(+xs: List<&2,List<&2,Nat>>,+x: Nat,+col: Nat,
            ok: {S.bit(Cmp.is_ge(Z.compare(S.rows(xs),0n))) == S.bit(True{}) : S.Value}) ->
  {start(xs,x,col,S.Exact{}) == S.Good{last(S.rows(xs),xs,x,col)} : S.Value}:
  +n = S.rows(xs)
  walk(n,n,xs,x,col,n,{==},clear(Z.high(63n,n),n,ok),R.self(n),R.self(n))
