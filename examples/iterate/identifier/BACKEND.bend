import Base
import ./Backedge.bend as Edge
import ./Bounds.bend as A
import ./Capture.bend as C
import ./Goose.bend as G
import ./Identifier.bend as D
import ./Iteration.bend as I
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Target.bend as Target
import ./Wasm.bend as W

def ops() -> W.Code:
  Edge.body(Target.code())

# The first character has two disqualifying branches. For subsequent
# characters each accepted interval branches to the common increment.
def first(low: Cmp, high: Cmp, +next: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(low)),next,S.choose(S.bit(Cmp.is_gt(high)),next,S.bit(False{})))

def accept(low: Cmp, high: Cmp, yes: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(low)),no,S.choose(S.bit(Cmp.is_le(high)),yes,no))

def first_test(low: Cmp, high: Cmp, rest: Bool) ->
  {first(low,high,S.bit(rest)) ==
    S.bit(Bool.and(Bool.not(Bool.and(Cmp.is_ge(low),Cmp.is_le(high))),rest)) : S.Value}:
  match low high:
    case LT{} _:
      {==}
    case EQ{} LT{}:
      {==}
    case EQ{} EQ{}:
      {==}
    case EQ{} GT{}:
      {==}
    case GT{} LT{}:
      {==}
    case GT{} EQ{}:
      {==}
    case GT{} GT{}:
      {==}

def interval(low: Cmp, high: Cmp, yes: S.Value, no: S.Value) ->
  {accept(low,high,yes,no) == S.choose(S.bit(Bool.and(Cmp.is_ge(low),Cmp.is_le(high))),yes,no) : S.Value}:
  match low:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def between(+x: Nat, lo: Nat, hi: Nat, yes: S.Value, no: S.Value) -> S.Value:
  accept(Nat.cmp(x,lo),Nat.cmp(x,hi),yes,no)

def combine(a: Bool, b: Bool, +yes: S.Value, no: S.Value) ->
  {S.choose(S.bit(a),yes,S.choose(S.bit(b),yes,no)) ==
   S.choose(S.bit(Bool.or(a,b)),yes,no) : S.Value}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def more(+x: Nat, +lo: Nat, +hi: Nat, +rest: Bool, +yes: S.Value, +no: S.Value) ->
  {between(x,lo,hi,yes,S.choose(S.bit(rest),yes,no)) ==
    S.choose(S.bit(Bool.or(D.between(x,lo,hi),rest)),yes,no) : S.Value}:
  %combine(D.between(x,lo,hi),rest,yes,no) :
    {between(x,lo,hi,yes,S.choose(S.bit(rest),yes,no)) == _ : S.Value}
  interval(Nat.cmp(x,lo),Nat.cmp(x,hi),yes,S.choose(S.bit(rest),yes,no))

def check(+x: Nat, +yes: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_eq(x,95n)),yes,between(x,48n,57n,yes,
    between(x,65n,90n,yes,between(x,97n,122n,yes,S.bit(False{})))))

def tested(+x: Nat, +yes: S.Value) ->
  {check(x,yes) == S.choose(S.bit(D.part(x)),yes,S.bit(False{})) : S.Value}:
  +u = Nat.is_eq(x,95n)
  +a = D.between(x,65n,90n)
  +b = D.between(x,97n,122n)
  +no = S.bit(False{})
  %combine(u,Bool.or(D.digit(x),Bool.or(a,b)),yes,no) : {check(x,yes) == _ : S.Value}
  %more(x,48n,57n,Bool.or(a,b),yes,no) : {check(x,yes) == S.choose(S.bit(u),yes,_) : S.Value}
  %more(x,65n,90n,b,yes,no) :
    {check(x,yes) == S.choose(S.bit(u),yes,between(x,48n,57n,yes,_)) : S.Value}
  %interval(Nat.cmp(x,97n),Nat.cmp(x,122n),yes,no) :
    {check(x,yes) == S.choose(S.bit(u),yes,between(x,48n,57n,yes,between(x,65n,90n,yes,_))) : S.Value}
  {==}

def finish(f: W.Flow, +m: Nat) -> S.Value:
  yes : W.Code = W.Step{W.True32{},W.Step{W.Set{1n},W.Step{W.Br{0n},W.End{}}}}
  done : W.Code = W.Step{W.Get{2n},W.Step{W.WriteSP{},W.Step{W.Get{1n},W.End{}}}}
  W.observe(W.exec(done,W.leave(W.exec(yes,W.leave(f),m)),m))

def initial(+xs: List<&2,Nat>, +p: Nat) -> W.Locals:
  W.SetAt{3n,W.Pointer{p,xs},W.SetAt{7n,W.Long{S.count(xs)},
    W.SetAt{6n,W.Long{0n},W.SetAt{5n,I.packed(p,xs),
    W.SetAt{2n,W.Saved{},Target.inputs(xs,p)}}}}}

def ready(+xs: List<&2,Nat>, +p: Nat, i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.Long{S.count(xs)},W.SetAt{6n,W.Long{i},
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Pointer{p,xs},
    W.SetAt{2n,W.Saved{},W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,I.packed(p,xs),ls}}}}}}}}}

def attempt(xs: List<&2,Nat>, p: Nat, +m: Nat, i: Nat, ls: W.Locals, remaining: Nat) -> S.Value:
  finish(I.run(remaining,ops(),ready(xs,p,i,ls),m),m)

def run(xs: List<&2,Nat>, p: Nat, m: Nat) -> S.Value:
  W.run(Target.code(),Target.inputs(xs,p),m)

def enter(+x: Nat, +tail: List<&2,Nat>, +p: Nat, +m: Nat) ->
  {run(x <> tail,p,m) == first(Nat.cmp(x,48n),Nat.cmp(x,57n),
     attempt(x <> tail,p,m,0n,initial(x <> tail,p),1n+S.count(tail))) : S.Value}:
  +xs : List<&2,Nat> = x <> tail
  +ls = ready(xs,p,0n,initial(xs,p))
  %I.ended(I.run(S.count(xs),ops(),ls,m),m) :
    {run(xs,p,m) == first(Nat.cmp(x,48n),Nat.cmp(x,57n),finish(_,m)) : S.Value}
  {==}

def pass(done: Bool, safe: Bool, x: Nat, space: Bool, next: S.Value) -> S.Value:
  S.choose(S.bit(done),S.bit(True{}),S.choose(S.bit(safe),
    check(x,S.choose(S.bit(space),next,S.Fault{})),S.Fault{}))

def one(+i: Nat, +xs: List<&2,Nat>, next: S.Value) -> S.Value:
  pass(Nat.is_ge(i,S.count(xs)),Nat.is_lt(i,S.count(xs)),W.byte(xs,i),
       Nat.is_le(Nat.add(i,1n),S.count(xs)),next)

def stop(+xs: List<&2,Nat>, p: Nat, m: Nat, +i: Nat, ls: W.Locals) ->
  {attempt(xs,p,m,i,ls,0n) == one(i,xs,S.Fault{}) : S.Value}:
  {==}

def registers(+xs: List<&2,Nat>, p: Nat, +i: Nat, ls: W.Locals, j: Nat) -> W.Locals:
  W.SetAt{6n,W.Long{j},W.SetAt{4n,W.Small{W.byte(xs,i)},ready(xs,p,i,ls)}}

def step(+xs: List<&2,Nat>, +p: Nat, +m: Nat, +i: Nat, +ls: W.Locals, +n: Nat) ->
  {attempt(xs,p,m,i,ls,1n+n) ==
    one(i,xs,attempt(xs,p,m,Nat.add(i,1n),registers(xs,p,i,ls,Nat.add(i,1n)),n)) : S.Value}:
  {==}

def complete(+i: Nat, +xs: List<&2,Nat>, end: Q.After(i,xs,Nil{})) ->
  {one(i,xs,S.Fault{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,Nat.is_ge(i,S.count(xs)),True{},I.done(i,xs,end)) :
    {pass(_,Nat.is_lt(i,S.count(xs)),W.byte(xs,i),Nat.is_le(Nat.add(i,1n),S.count(xs)),S.Fault{}) ==
     S.bit(True{}) : S.Value}
  {==}

def compared(+i: Nat, +xs: List<&2,Nat>, +x: Nat, +a: List<&2,Nat>, +next: S.Value,
             read: I.Read(i,xs,x,a), tail: Q.After(1n+i,xs,a) -> {next == S.bit(D.all(a)) : S.Value}) ->
  {one(i,xs,next) == S.bit(D.all(x <> a)) : S.Value}:
  (past,safe,room,h,u) = read
  +answer = S.bit(D.all(x <> a))
  +l = S.count(xs)
  +s = W.byte(xs,i)
  %Equal.sym(Nat,Nat.add(i,1n),1n+i,A.swap(i,1n)) :
    {pass(Nat.is_ge(i,l),Nat.is_lt(i,l),s,Nat.is_le(_,l),next) == answer : S.Value}
  +ok = Nat.is_le(1n+i,l)
  %Equal.sym(Bool,Nat.is_ge(i,l),False{},past) :
    {pass(_,Nat.is_lt(i,l),s,ok,next) == answer : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,l),True{},safe) :
    {pass(False{},_,s,ok,next) == answer : S.Value}
  %Equal.sym(Bool,ok,True{},room) :
    {pass(False{},True{},s,_,next) == answer : S.Value}
  %Equal.sym(Nat,s,x,h) : {check(_,next) == answer : S.Value}
  %Equal.sym(S.Value,check(x,next),S.choose(S.bit(D.part(x)),next,S.bit(False{})),tested(x,next)) :
    {_ == answer : S.Value}
  %Equal.sym(S.Value,next,S.bit(D.all(a)),tail(u)) :
    {S.choose(S.bit(D.part(x)),_,S.bit(False{})) == answer : S.Value}
  Q.proceed(D.part(x),D.all(a))

def walk(a: List<&2,Nat>, +xs: List<&2,Nat>, +p: Nat, +m: Nat, +i: Nat, +ls: W.Locals,
         at: Q.After(i,xs,a)) ->
  {attempt(xs,p,m,i,ls,S.count(a)) == S.bit(D.all(a)) : S.Value}:
  match a:
    case Nil{}:
      %Equal.sym(S.Value,attempt(xs,p,m,i,ls,0n),one(i,xs,S.Fault{}),stop(xs,p,m,i,ls)) :
        {_ == S.bit(True{}) : S.Value}
      complete(i,xs,at)
    case +x <> +r:
      +n = S.count(r)
      +answer = S.bit(D.all(x <> r))
      +j = Nat.add(i,1n)
      +next = registers(xs,p,i,ls,j)
      %Equal.sym(S.Value,attempt(xs,p,m,i,ls,1n+n),
                 one(i,xs,attempt(xs,p,m,j,next,n)),step(xs,p,m,i,ls,n)) :
        {_ == answer : S.Value}
      %Equal.sym(Nat,j,1n+i,A.swap(i,1n)) :
        {one(i,xs,attempt(xs,p,m,_,next,n)) == answer : S.Value}
      compared(i,xs,x,r,attempt(xs,p,m,1n+i,next,n),I.read(i,xs,x,r,at),
        u => walk(r,xs,p,m,1n+i,next,u))

def lexical(xs: List<&2,Nat>, +p: Nat, +m: Nat) ->
  {run(xs,p,m) == S.bit(D.name(xs)) : S.Value}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +tail:
      +data : List<&2,Nat> = x <> tail
      +ls = initial(data,p)
      +body = attempt(data,p,m,0n,ls,S.count(data))
      +lo = Nat.cmp(x,48n)
      +hi = Nat.cmp(x,57n)
      %Equal.sym(S.Value,run(data,p,m),first(lo,hi,body),enter(x,tail,p,m)) :
        {_ == S.bit(D.name(data)) : S.Value}
      %Equal.sym(S.Value,body,S.bit(D.all(data)),walk(data,data,p,m,0n,ls,{==})) :
        {first(lo,hi,_) == S.bit(D.name(data)) : S.Value}
      first_test(lo,hi,D.all(data))

def Target.execution(xs,p,m):
  +xs = xs
  +p = p
  +m = m
  +result = G.eval(C.tree(),C.inputs(xs),S.Modulo{m})
  %Equal.sym(S.Value,run(xs,p,m),S.bit(D.name(xs)),lexical(xs,p,m)) : {_ == result : S.Value}
  Equal.sym(S.Value,result,S.bit(D.name(xs)),
    R.returned(C.tree(),C.inputs(xs),m,S.Bit{D.name(xs)},
      %User.raw(xs) : {_ == S.bit(D.name(xs)) : S.Value}
      User.exact(xs)))
