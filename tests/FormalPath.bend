import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Model.bend as M
import ./ProbeStep.bend as Pr
import ./Residue.bend as R
import ./RowRange.bend as D
import ./Semantics.bend as S
import ./Signed.bend as Z

# The predicate counts links. It does not inspect the result column or
# the successor of the final row. No distinctness premise is needed.
def index(+xs: List<&2,List<&2,Nat>>,+j: Nat) -> Type:
  {Z.high(63n,j) == False{} : Bool} & Z.Below(j,S.rows(xs))

def read(xs: List<&2,List<&2,Nat>>,j: Nat,key: Nat) -> Nat:
  B.extend(31n,32n,S.cell(S.row_at(xs,j),key))

def prefix(d: Nat,+xs: List<&2,List<&2,Nat>>,+j: Nat) -> Type:
  match d:
    case 0n: index(xs,j)
    case 1n+k: index(xs,j) & prefix(k,xs,read(xs,j,6n))

def symbol(d: Nat,+xs: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  match d:
    case 0n: read(xs,j,11n)
    case 1n+k: symbol(k,xs,read(xs,j,6n))

def valid(+xs: List<&2,List<&2,Nat>>,+f: Nat,+n: Nat) -> Type:
  Z.Below(n,1n+S.rows(xs)) & (index(xs,f) & prefix(n,xs,read(xs,f,4n)))

def result(+xs: List<&2,List<&2,Nat>>,f: Nat,n: Nat) -> Nat:
  symbol(n,xs,read(xs,f,4n))

def pair(i: Nat,j: Nat) -> S.Value:
  S.Good{S.Pair{S.Word{i},S.Word{j}}}

def get(+xs: List<&2,List<&2,Nat>>,+j: Nat,key: Nat) -> S.Value:
  S.widen32(S.within(Nat.is_lt(j,S.rows(xs)),S.word(S.cell(S.row_at(xs,j),key))))

def checked(+xs: List<&2,List<&2,Nat>>,+j: Nat,+key: Nat,ok: index(xs,j)) ->
  {get(xs,j,key) == S.word(read(xs,j,key)) : S.Value}:
  (sign,small) = ok
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},R.smaller(j,S.rows(xs),small)) :
    {S.widen32(S.within(_,S.word(S.cell(S.row_at(xs,j),key)))) == S.word(read(xs,j,key)) : S.Value}
  {==}

def loop(k: Nat,xs: List<&2,List<&2,Nat>>,n: Nat,i: Nat,j: Nat) -> S.Value:
  M.walk(1n+k,S.table(xs),S.word(n),pair(i,j))

def next(k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+step: S.Value) -> S.Value:
  S.seq(step,M.walk(k,S.table(xs),S.word(n),step))

def turn(test: Bool,k: Nat,+xs: List<&2,List<&2,Nat>>,n: Nat,i: Nat,+j: Nat) -> S.Value:
  S.choose(S.bit(test),next(k,xs,n,S.apply(~S.pair,D.increment(S.Exact{},i),get(xs,j,6n))),get(xs,j,11n))

def test(+k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,+b: Bool,
         fi: Z.Below(i,Z.weight(63n)),fn: Z.Below(n,Z.weight(63n)),cmp: {Nat.is_lt(i,n) == b : Bool}) ->
  {loop(k,xs,n,i,j) == turn(b,k,xs,n,i,j) : S.Value}:
  %cmp : {loop(k,xs,n,i,j) == turn(_,k,xs,n,i,j) : S.Value}
  %D.same(True{},i,n,fi,fn) : {loop(k,xs,n,i,j) == turn(Cmp.is_lt(_),k,xs,n,i,j) : S.Value}
  {==}

def below(+i: Nat,fit: {Nat.is_lt(i,Z.weight(63n)) == True{} : Bool}) ->
  Z.Below(i,Z.weight(63n)):
  R.below(i,Z.weight(63n),
    %Equal.sym(Bool,Nat.is_lt(i,Z.weight(63n)),True{},fit) : A.Truth(_) Unit{})

def done(+k: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,
         +fit: {Nat.is_lt(i,Z.weight(63n)) == True{} : Bool},ok: index(xs,j)) ->
  {loop(k,xs,i,i,j) == S.word(read(xs,j,11n)) : S.Value}:
  %Equal.sym(S.Value,loop(k,xs,i,i,j),turn(False{},k,xs,i,i,j),
       test(k,xs,i,i,j,False{},below(i,fit),below(i,fit),R.same(i))) : {_ == S.word(read(xs,j,11n)) : S.Value}
  checked(xs,j,11n,ok)

def advance(+xs: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,
            fit: Z.Below(1n+i,Z.weight(63n)),ok: index(xs,j)) ->
  {S.apply(~S.pair,D.increment(S.Exact{},i),get(xs,j,6n)) == pair(1n+i,read(xs,j,6n)) : S.Value}:
  %Equal.sym(S.Value,D.increment(S.Exact{},i),S.word(1n+i),Pr.plus_one(63n,i,fit)) :
    {S.apply(~S.pair,_,get(xs,j,6n)) == pair(1n+i,read(xs,j,6n)) : S.Value}
  %Equal.sym(S.Value,get(xs,j,6n),S.word(read(xs,j,6n)),checked(xs,j,6n,ok)) :
    {S.apply(~S.pair,S.word(1n+i),_) == pair(1n+i,read(xs,j,6n)) : S.Value}
  {==}

def resume(+k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,+v: S.Value,
           same: {v == pair(i,j) : S.Value}) ->
  {next(1n+k,xs,n,v) == loop(k,xs,n,i,j) : S.Value}:
  %Equal.sym(S.Value,v,pair(i,j),same) : {next(1n+k,xs,n,_) == loop(k,xs,n,i,j) : S.Value}
  {==}

def taken(+k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat) ->
  {turn(True{},1n+k,xs,n,i,j) == next(1n+k,xs,n,S.apply(~S.pair,D.increment(S.Exact{},i),get(xs,j,6n))) : S.Value}:
  {==}

def step(+k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,
         +fit: {Nat.is_lt(1n+i,Z.weight(63n)) == True{} : Bool},fn: Z.Below(n,Z.weight(63n)),
         cmp: {Nat.is_lt(i,n) == True{} : Bool},ok: index(xs,j)) ->
  {loop(1n+k,xs,n,i,j) == loop(k,xs,n,1n+i,read(xs,j,6n)) : S.Value}:
  +v = next(1n+k,xs,n,S.apply(~S.pair,D.increment(S.Exact{},i),get(xs,j,6n)))
  Equal.trans(S.Value,loop(1n+k,xs,n,i,j),v,loop(k,xs,n,1n+i,read(xs,j,6n)),
    Equal.trans(S.Value,loop(1n+k,xs,n,i,j),turn(True{},1n+k,xs,n,i,j),v,
      test(1n+k,xs,n,i,j,True{},B.lower(i,Z.weight(63n),below(1n+i,fit)),fn,cmp),taken(k,xs,n,i,j)),
    resume(k,xs,n,1n+i,read(xs,j,6n),S.apply(~S.pair,D.increment(S.Exact{},i),get(xs,j,6n)),
      advance(xs,i,j,below(1n+i,fit),ok)))

# i+d stays equal to n. There are k+1 visits left, so d <= k pays
# for d advances and also for the final test and symbol read.
def forward(+i: Nat,+d: Nat,+n: Nat,eq: {n == Nat.add(i,1n+d) : Nat}) ->
  {n == Nat.add(1n+i,d) : Nat}:
  Equal.trans(Nat,n,Nat.add(i,1n+d),Nat.add(1n+i,d),eq,A.right_succ(i,d))

def finish(+k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,
           eq: {n == i : Nat},fit: {Nat.is_lt(n,Z.weight(63n)) == True{} : Bool},ok: index(xs,j)) ->
  {loop(k,xs,n,i,j) == S.word(read(xs,j,11n)) : S.Value}:
  %eq : {loop(k,xs,n,_,j) == S.word(read(xs,j,11n)) : S.Value}
  done(k,xs,n,j,fit,ok)

def advance_path(+t: Nat,+r: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,
                 +eq: {n == Nat.add(i,1n+t) : Nat},+fit: {Nat.is_lt(n,Z.weight(63n)) == True{} : Bool},
                 path: index(xs,j) & prefix(t,xs,read(xs,j,6n)),
                 rec: {n == Nat.add(1n+i,t) : Nat} -> prefix(t,xs,read(xs,j,6n)) ->
                   {loop(r,xs,n,1n+i,read(xs,j,6n)) == S.word(symbol(t,xs,read(xs,j,6n))) : S.Value}) ->
  {loop(1n+r,xs,n,i,j) == S.word(symbol(t,xs,read(xs,j,6n))) : S.Value}:
  (ok,rest) = path
  +go = forward(i,t,n,eq)
  +small = R.smaller(1n+i,Z.weight(63n),A.first_addend(1n+i,t,Z.weight(63n),
    %go : Z.Below(_,Z.weight(63n)) below(n,fit)))
  +lt : {Nat.is_lt(i,n) == True{} : Bool} =
    %Equal.sym(Nat,n,Nat.add(i,1n+t),eq) : {Nat.is_lt(i,_) == True{} : Bool} R.more(i,t)
  Equal.trans(S.Value,loop(1n+r,xs,n,i,j),loop(r,xs,n,1n+i,read(xs,j,6n)),S.word(symbol(t,xs,read(xs,j,6n))),
    step(r,xs,n,i,j,small,below(n,fit),lt,ok),
    rec(go)(rest))

def walk(d: Nat,k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,
         +eq: {n == Nat.add(i,d) : Nat},+fit: {Nat.is_lt(n,Z.weight(63n)) == True{} : Bool},
         room: Z.Below(d,1n+k),path: prefix(d,xs,j)) ->
  {loop(k,xs,n,i,j) == S.word(symbol(d,xs,j)) : S.Value}:
  match d k:
    case 0n +r:
      finish(r,xs,n,i,j,Equal.trans(Nat,n,Nat.add(i,0n),i,eq,A.right_zero(i)),fit,path)
    case 1n+ +t 0n:
      Empty.absurd({loop(0n,xs,n,i,j) == S.word(symbol(t,xs,read(xs,j,6n))) : S.Value},B.impossible(t,room))
    case 1n+ +t 1n+ +r:
      advance_path(t,r,xs,n,i,j,eq,fit,path,
        go => rest => walk(t,r,xs,n,1n+i,read(xs,j,6n),go,fit,room,rest))

def run(+xs: List<&2,List<&2,Nat>>,+f: Nat,+n: Nat) -> S.Value:
  S.bind(S.apply(~S.pair,S.word(0n),get(xs,f,4n)),+state =>
    M.walk(1n+S.rows(xs),S.table(xs),S.word(n),state))

def start(+xs: List<&2,List<&2,Nat>>,+f: Nat,+n: Nat,ok: index(xs,f)) ->
  {run(xs,f,n) == loop(S.rows(xs),xs,n,0n,read(xs,f,4n)) : S.Value}:
  %Equal.sym(S.Value,get(xs,f,4n),S.word(read(xs,f,4n)),checked(xs,f,4n,ok)) :
    {S.bind(S.apply(~S.pair,S.word(0n),_),+state => M.walk(1n+S.rows(xs),S.table(xs),S.word(n),state)) ==
       loop(S.rows(xs),xs,n,0n,read(xs,f,4n)) : S.Value}
  {==}

def exact(+xs: List<&2,List<&2,Nat>>,+f: Nat,+n: Nat,fit: Z.Below(n,Z.weight(63n)),ok: valid(xs,f,n)) ->
  {run(xs,f,n) == S.word(result(xs,f,n)) : S.Value}:
  (room,rest) = ok
  (first,path) = rest
  Equal.trans(S.Value,run(xs,f,n),loop(S.rows(xs),xs,n,0n,read(xs,f,4n)),S.word(result(xs,f,n)),
    start(xs,f,n,first),walk(n,S.rows(xs),xs,n,0n,read(xs,f,4n),{==},R.smaller(n,Z.weight(63n),fit),room,path))
