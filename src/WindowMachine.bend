import Base
import ./Bounds.bend as A
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Wasm.bend as W
import ./Window.bend as V

# The caller supplies the two physical pointer bases, a stack of saved
# locals and a policy. The invariant below tracks each relative offset
# independently, including for overlapping regions.
type Context is Data:
  State{first: Nat, second: Nat, modulus: Nat, saved: W.Locals}

def left(c: Context) -> Nat:
  match c:
    case State{p,q,m,ls}:
      p

def right(c: Context) -> Nat:
  match c:
    case State{p,q,m,ls}:
      q

def policy(c: Context) -> Nat:
  match c:
    case State{p,q,m,ls}:
      m

def saved(c: Context) -> W.Locals:
  match c:
    case State{p,q,m,ls}:
      ls

def slot(p: Nat, +a: V.Range) -> W.Slot:
  W.Region{p,V.offset(a),V.size(a),V.data(a)}

def base(p: Nat, +a: V.Range) -> W.Slot:
  W.Address{p,V.offset(a),V.data(a)}

def test(check: Bool, past: Bool, hit: S.Value) -> S.Value:
  match check:
    case True{}:
      S.choose(S.bit(past),S.Fault{},hit)
    case False{}:
      hit

def turn(check: Bool, +order: Cmp, first: Bool, past: Bool, second: Bool,
         x: Nat, y: Nat, next: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.bit(True{}),
    S.choose(S.bit(first),test(check,past,
      S.choose(S.bit(second),S.choose(S.bit(Nat.is_eq(x,y)),
        S.choose(S.bit(Cmp.is_lt(order)),next,S.Fault{}),S.bit(False{})),S.Fault{})),S.Fault{}))

def physical(+a: V.Range, i: Nat) -> Bool:
  Nat.is_lt(V.address(a,i),S.count(V.data(a)))

def load(+a: V.Range, i: Nat) -> Nat:
  W.byte(V.data(a),V.address(a,i))

def one(check: Bool, +i: Nat, +a: V.Range, +b: V.Range, next: S.Value) -> S.Value:
  turn(check,Nat.cmp(i,V.size(a)),physical(a,i),Nat.is_ge(i,V.size(b)),physical(b,i),load(a,i),load(b,i),next)

def byte(xs: List<&2,Nat>, i: Nat) -> {W.byte(xs,i) == V.nth(xs,i) : Nat}:
  match xs i:
    case Nil{} _:
      {==}
    case h <> t 0n:
      {==}
    case h <> t 1n+j:
      byte(t,j)

def equal(i: Nat) -> {Nat.cmp(i,i) == EQ{} : Cmp}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      equal(j)

def done(+i: Nat, +a: V.Range, end: V.Live(0n,i,a)) -> {Nat.cmp(i,V.size(a)) == EQ{} : Cmp}:
  (p,valid) = end
  %p : {Nat.cmp(i,_) == EQ{} : Cmp}
  %Equal.sym(Nat,Nat.add(i,0n),i,A.right_zero(i)) : {Nat.cmp(i,_) == EQ{} : Cmp}
  equal(i)

def stop(+check: Bool, +i: Nat, +a: V.Range, +b: V.Range, end: V.Live(0n,i,a)) ->
  {one(check,i,a,b,S.Fault{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(Cmp,Nat.cmp(i,V.size(a)),EQ{},done(i,a,end)) :
    {turn(check,_,physical(a,i),Nat.is_ge(i,V.size(b)),physical(b,i),load(a,i),load(b,i),S.Fault{}) ==
     S.bit(True{}) : S.Value}
  {==}

def step(+check: Bool, +x: Nat, +y: Nat, +next: Bool) ->
  {turn(check,LT{},True{},False{},True{},x,y,S.bit(next)) ==
   S.bit(Bool.and(Nat.is_eq(x,y),next)) : S.Value}:
  match check:
    case True{}:
      Q.proceed(Nat.is_eq(x,y),next)
    case False{}:
      Q.proceed(Nat.is_eq(x,y),next)

def advance(+check: Bool, +n: Nat, +i: Nat, +a: V.Range, +b: V.Range, +next: S.Value,
            lhs: V.Read(n,i,a), rhs: V.Read(n,i,b),
            body: V.Live(n,1n+i,a) -> V.Live(n,1n+i,b) ->
              {next == S.bit(V.rest(n,1n+i,a,b)) : S.Value}) ->
  {one(check,i,a,b,next) == S.bit(V.rest(1n+n,i,a,b)) : S.Value}:
  (l,inl,wordl,u) = lhs
  (r,inr,wordr,v) = rhs
  +out = S.bit(V.rest(1n+n,i,a,b))
  +x = load(a,i)
  +y = load(b,i)
  %Equal.sym(Cmp,Nat.cmp(i,V.size(a)),LT{},l) :
    {turn(check,_,physical(a,i),Nat.is_ge(i,V.size(b)),physical(b,i),x,y,next) == out : S.Value}
  %Equal.sym(Bool,physical(a,i),True{},inl) :
    {turn(check,LT{},_,Nat.is_ge(i,V.size(b)),physical(b,i),x,y,next) == out : S.Value}
  %Equal.sym(Cmp,Nat.cmp(i,V.size(b)),LT{},r) :
    {turn(check,LT{},True{},Cmp.is_ge(_),physical(b,i),x,y,next) == out : S.Value}
  %Equal.sym(Bool,physical(b,i),True{},inr) :
    {turn(check,LT{},True{},False{},_,x,y,next) == out : S.Value}
  %Equal.sym(Nat,x,V.byte(a,i),byte(V.data(a),V.address(a,i))) :
    {turn(check,LT{},True{},False{},True{},_,y,next) == out : S.Value}
  %Equal.sym(Nat,y,V.byte(b,i),byte(V.data(b),V.address(b,i))) :
    {turn(check,LT{},True{},False{},True{},V.byte(a,i),_,next) == out : S.Value}
  %Equal.sym(S.Value,next,S.bit(V.rest(n,1n+i,a,b)),body(u)(v)) :
    {turn(check,LT{},True{},False{},True{},V.byte(a,i),V.byte(b,i),_) == out : S.Value}
  step(check,V.byte(a,i),V.byte(b,i),V.rest(n,1n+i,a,b))

def start(+a: V.Range, +b: V.Range, +result: S.Value, x: V.Valid(a), y: V.Valid(b),
          eq: {V.size(a) == V.size(b) : Nat},
          body: V.Live(V.size(a),0n,a) -> V.Live(V.size(a),0n,b) ->
            {result == S.bit(V.rest(V.size(a),0n,a,b)) : S.Value}) ->
  {result == S.bit(V.same(a,b)) : S.Value}:
  use : V.Live(V.size(b),0n,b) -> {result == S.bit(V.same(a,b)) : S.Value} =
    %eq : (V.Live(_,0n,b) -> {result == S.bit(Q.equal(V.content(a),V.bytes(_,0n,b))) : S.Value})
    p => body(({==},x))(p)
  use(({==},y))
