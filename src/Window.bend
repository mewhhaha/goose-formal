import Base
import ./Bounds.bend as A
import ./ByteScan.bend as E
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./SignedOrder.bend as O

# A window keeps the backing storage. Its bytes need not start at zero
# or extend to the end of the list. Different windows can overlap.
type Range is Data:
  Part{start: Nat, length: Nat, data: List<&2,Nat>}

def offset(a: Range) -> Nat:
  match a:
    case Part{lo,n,xs}:
      lo

def size(a: Range) -> Nat:
  match a:
    case Part{lo,n,xs}:
      n

def data(a: Range) -> List<&2,Nat>:
  match a:
    case Part{lo,n,xs}:
      xs

def whole(+xs: List<&2,Nat>) -> Range:
  Part{0n,S.count(xs),xs}

def view(+a: Range) -> S.Value:
  S.Good{S.View{offset(a),size(a),data(a)}}

def fits(+a: Range) -> Bool:
  Nat.is_le(Nat.add(offset(a),size(a)),S.count(data(a)))

def Valid(a: Range) -> Type:
  A.Truth(fits(a))

def reflexive(n: Nat) -> A.Truth(Nat.is_le(n,n)):
  match n:
    case 0n:
      Unit{}
    case 1n+k:
      reflexive(k)

def valid(+xs: List<&2,Nat>) -> Valid(whole(xs)):
  reflexive(S.count(xs))

def nth(xs: List<&2,Nat>, i: Nat) -> Nat:
  match xs i:
    case Nil{} _:
      0n
    case h <> t 0n:
      h
    case h <> t 1n+j:
      nth(t,j)

def address(a: Range, i: Nat) -> Nat:
  Nat.add(offset(a),i)

def byte(+a: Range, i: Nat) -> Nat:
  nth(data(a),address(a,i))

# The mathematical list of bytes for the remaining interval.
def bytes(n: Nat, +i: Nat, +a: Range) -> List<&2,Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+k:
      byte(a,i) <> bytes(k,1n+i,a)

def content(+a: Range) -> List<&2,Nat>:
  bytes(size(a),0n,a)

def same(+a: Range, +b: Range) -> Bool:
  Q.equal(content(a),content(b))

def length(+n: Nat, +i: Nat, +a: Range) -> {S.count(bytes(n,i,a)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      %length(k,1n+i,a) : {1n+S.count(bytes(k,1n+i,a)) == 1n+_ : Nat}
      {==}

def aligned(+a: Range, +b: Range, p: A.Truth(same(a,b))) -> A.Truth(Nat.is_eq(size(a),size(b))):
  %length(size(a),0n,a) : A.Truth(Nat.is_eq(_,size(b)))
  %length(size(b),0n,b) : A.Truth(Nat.is_eq(S.count(content(a)),_))
  Q.length(content(a),content(b),p)

def slice_bound(x: Nat, y: Nat, z: Nat, i: Z.Below(x,y), fits: A.Truth(Nat.is_le(y,z))) ->
  Z.Below(x,z):
  match x y z:
    case _ 0n _:
      match i:
    case _ 1n+n 0n:
      match fits:
    case 0n 1n+n 1n+m:
      Unit{}
    case 1n+j 1n+n 1n+m:
      slice_bound(j,n,m,i,fits)

def before(i: Nat, n: Nat) -> Z.Below(i,Nat.add(i,1n+n)):
  match i:
    case 0n:
      Unit{}
    case 1n+j:
      before(j,n)

def loaded(+xs: List<&2,Nat>, +j: Nat, p: Z.Below(j,S.count(xs))) ->
  {Nat.is_lt(j,S.count(xs)) == True{} : Bool} & {S.fetch(xs,j) == S.word(nth(xs,j)) : S.Value}:
  match xs j:
    case Nil{} 0n:
      match p:
    case Nil{} 1n+i:
      match p:
    case h <> t 0n:
      ({==},{==})
    case h <> t 1n+i:
      loaded(t,i,p)

def Live(n: Nat, +i: Nat, +a: Range) -> Type:
  {Nat.add(i,n) == size(a) : Nat} & Valid(a)

def Read(+n: Nat, +i: Nat, +a: Range) -> Type:
  {Nat.cmp(i,size(a)) == LT{} : Cmp} &
  {Nat.is_lt(address(a,i),S.count(data(a))) == True{} : Bool} &
  {S.fetch(data(a),address(a,i)) == S.word(byte(a,i)) : S.Value} &
  Live(n,1n+i,a)

def advance(+n: Nat, +i: Nat, +a: Range, +length: Nat,
            rem: {Nat.add(i,1n+n) == length : Nat}) ->
  A.Truth(Nat.is_le(Nat.add(offset(a),length),S.count(data(a)))) ->
  {Nat.cmp(i,length) == LT{} : Cmp} & {Nat.add(1n+i,n) == length : Nat} &
  Z.Below(address(a,i),S.count(data(a))):
  %rem : (A.Truth(Nat.is_le(Nat.add(offset(a),_),S.count(data(a)))) ->
          {Nat.cmp(i,_) == LT{} : Cmp} & {Nat.add(1n+i,n) == _ : Nat} &
          Z.Below(address(a,i),S.count(data(a))))
  valid => (O.less(i,Nat.add(i,1n+n),before(i,n)),Equal.sym(Nat,Nat.add(i,1n+n),1n+Nat.add(i,n),A.right_succ(i,n)),
    slice_bound(address(a,i),Nat.add(offset(a),Nat.add(i,1n+n)),S.count(data(a)),
      A.offset_below(offset(a),i,Nat.add(i,1n+n),before(i,n)),valid))

def finish(+n: Nat, +i: Nat, +a: Range, test: {Nat.cmp(i,size(a)) == LT{} : Cmp}, next: Live(n,1n+i,a),
           physical: {Nat.is_lt(address(a,i),S.count(data(a))) == True{} : Bool} &
                     {S.fetch(data(a),address(a,i)) == S.word(byte(a,i)) : S.Value}) -> Read(n,i,a):
  (bound,value) = physical
  (test,bound,value,next)

def join(+n: Nat, +i: Nat, +a: Range, valid: Valid(a),
         logical: {Nat.cmp(i,size(a)) == LT{} : Cmp} & {Nat.add(1n+i,n) == size(a) : Nat} &
                  Z.Below(address(a,i),S.count(data(a)))) -> Read(n,i,a):
  (test,next,actual) = logical
  finish(n,i,a,test,(next,valid),loaded(data(a),address(a,i),actual))

def again(+ok: Bool, -P: Type, p: A.Truth(ok), use: A.Truth(ok) -> A.Truth(ok) -> P) -> P:
  match ok:
    case True{}:
      use(Unit{},Unit{})
    case False{}:
      match p:

def read(+n: Nat, +i: Nat, +a: Range, p: Live(1n+n,i,a)) -> Read(n,i,a):
  (len,fit) = p
  again(fits(a),Read(n,i,a),fit,u => v => join(n,i,a,u,advance(n,i,a,size(a),len)(v)))

def index(+n: Nat, +i: Nat, +a: Range, facts: Read(n,i,a)) ->
  {S.apply(~S.index,view(a),S.word(i)) == S.word(byte(a,i)) : S.Value} & Live(n,1n+i,a):
  (test,bound,value,rest) = facts
  (%Equal.sym(Cmp,Nat.cmp(i,size(a)),LT{},test) :
     {S.within(Cmp.is_lt(_),S.fetch(data(a),address(a,i))) == S.word(byte(a,i)) : S.Value}
   value,rest)

def rest(+n: Nat, +i: Nat, a: Range, b: Range) -> Bool:
  Q.equal(bytes(n,i,a),bytes(n,i,b))

def heads(+left: S.Value, +right: S.Value, +x: Nat, +y: Nat, +result: S.Value, +next: Bool,
          p: {left == S.word(x) : S.Value}, q: {right == S.word(y) : S.Value},
          step: {result == S.bit(next) : S.Value}) ->
  {S.bind(left,+z => S.choose(S.binary(S.Ne{},S.Exact{},z,right),S.bit(False{}),result)) ==
   S.bit(Bool.and(Nat.is_eq(x,y),next)) : S.Value}:
  +out = S.bit(Bool.and(Nat.is_eq(x,y),next))
  %Equal.sym(S.Value,left,S.word(x),p) :
    {S.bind(_,+z => S.choose(S.binary(S.Ne{},S.Exact{},z,right),S.bit(False{}),result)) == out : S.Value}
  %Equal.sym(S.Value,right,S.word(y),q) :
    {S.choose(S.binary(S.Ne{},S.Exact{},S.word(x),_),S.bit(False{}),result) == out : S.Value}
  +b = Nat.is_eq(x,y)
  %Equal.sym(S.Value,result,S.bit(next),step) :
    {S.choose(S.bit(Bool.not(b)),S.bit(False{}),_) == out : S.Value}
  Equal.trans(S.Value,S.choose(S.bit(Bool.not(b)),S.bit(False{}),S.bit(next)),
    S.choose(S.bit(b),S.bit(next),S.bit(False{})),out,
    Q.reverse(b,S.bit(next),S.bit(False{})),Q.proceed(b,next))

def consume(+n: Nat, +i: Nat, +a: Range, +b: Range,
            left: {S.apply(~S.index,view(a),S.word(i)) == S.word(byte(a,i)) : S.Value} & Live(n,1n+i,a),
            right: {S.apply(~S.index,view(b),S.word(i)) == S.word(byte(b,i)) : S.Value} & Live(n,1n+i,b),
            next: Live(n,1n+i,a) -> Live(n,1n+i,b) ->
                  {E.scan(n,view(a),view(b),1n+i) == S.bit(rest(n,1n+i,a,b)) : S.Value}) ->
  {E.scan(1n+n,view(a),view(b),i) == S.bit(rest(1n+n,i,a,b)) : S.Value}:
  (p,u) = left
  (q,v) = right
  heads(S.apply(~S.index,view(a),S.word(i)),S.apply(~S.index,view(b),S.word(i)),
    byte(a,i),byte(b,i),E.scan(n,view(a),view(b),1n+i),rest(n,1n+i,a,b),p,q,next(u)(v))

def scan(n: Nat, +i: Nat, +a: Range, +b: Range, left: Live(n,i,a), right: Live(n,i,b)) ->
  {E.scan(n,view(a),view(b),i) == S.bit(rest(n,i,a,b)) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      consume(k,i,a,b,index(k,i,a,read(k,i,a,left)),index(k,i,b,read(k,i,b,right)),
        u => v => scan(k,1n+i,a,b,u,v))

def start(+a: Range, +b: Range, x: Valid(a), y: Valid(b), eq: {size(a) == size(b) : Nat},
          body: Live(size(a),0n,a) -> Live(size(a),0n,b) ->
            {E.scan(size(a),view(a),view(b),0n) == S.bit(rest(size(a),0n,a,b)) : S.Value}) ->
  {E.scan(size(a),view(a),view(b),0n) == S.bit(same(a,b)) : S.Value}:
  +target = E.scan(size(a),view(a),view(b),0n)
  use : Live(size(b),0n,b) -> {target == S.bit(same(a,b)) : S.Value} =
    %eq : (Live(_,0n,b) -> {target == S.bit(Q.equal(content(a),bytes(_,0n,b))) : S.Value})
    p => body(({==},x))(p)
  use(({==},y))

law compare:
  for +a: Range
  for +b: Range
  for x: Valid(a)
  for y: Valid(b)
  {E.plain(view(a),view(b)) == S.bit(same(a,b)) : S.Value}

def compare(a,b,x,y):
  +body = E.scan(size(a),view(a),view(b),0n)
  +len = Nat.is_eq(size(a),size(b))
  %Equal.sym(S.Value,E.plain(view(a),view(b)),S.choose(S.bit(len),body,S.bit(False{})),
    Q.reverse(len,body,S.bit(False{}))) : {_ == S.bit(same(a,b)) : S.Value}
  Q.dispatch(len,same(a,b),body,p => aligned(a,b,p),
    p => start(a,b,x,y,Q.identical(size(a),size(b),p),u => v => scan(size(a),0n,a,b,u,v)))
