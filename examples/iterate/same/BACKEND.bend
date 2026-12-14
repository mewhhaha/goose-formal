import Base
import ./Bounds.bend as A
import ./Capture.bend as C
import ./Goose.bend as G
import ./Iteration.bend as I
import ./Backedge.bend as Edge
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Target.bend as Target
import ./Wasm.bend as W

def ops() -> W.Code:
  Edge.body(Target.code())

# In a checked build the second load may have an explicit guard.
# The step equality below still requires the exact test and trap.
def checked(code: W.Code) -> Bool:
  match code:
    case W.Step{instr,rest}:
      checked(rest)
    case W.Block{inner,rest}:
      Bool.or(checked(inner),checked(rest))
    case W.Call{ix,arity,callee,rest}:
      checked(rest)
    case W.IfVoid{yes,rest}:
      True{}
    case _:
      False{}

def guard(check: Bool, past: Bool, next: S.Value) -> S.Value:
  match check:
    case True{}:
      S.choose(S.bit(past),S.Fault{},next)
    case False{}:
      next

def finish(f: W.Flow, +m: Nat) -> S.Value:
  yes : W.Code = W.Step{W.True32{},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
  done : W.Code = W.Step{W.Get{3n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  W.observe(W.exec(done,W.leave(W.exec(yes,W.leave(f),m)),m))

def initial(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +p: Nat, q: Nat) -> W.Locals:
  W.SetAt{4n,W.Pointer{p,xs},W.SetAt{8n,W.Long{S.count(xs)},
    W.SetAt{7n,W.Long{0n},W.SetAt{6n,I.packed(p,xs),
    W.SetAt{3n,W.Saved{},Target.inputs(xs,ys,p,q)}}}}}

# The live values are the input slices, saved stack pointer, left
# base address, index, and end. All other slots can have any history.
def ready(+xs: List<&2,Nat>, ys: List<&2,Nat>, +p: Nat, q: Nat, i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Long{S.count(xs)},W.SetAt{7n,W.Long{i},W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Pointer{p,xs},W.SetAt{3n,W.Saved{},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,I.packed(q,ys),W.SetAt{0n,I.packed(p,xs),ls}}}}}}}}}

def attempt(xs: List<&2,Nat>, ys: List<&2,Nat>, p: Nat, q: Nat, +m: Nat, i: Nat,
            ls: W.Locals, remaining: Nat) -> S.Value:
  finish(I.run(remaining,ops(),ready(xs,ys,p,q,i,ls),m),m)

def enter(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +p: Nat, +q: Nat, +m: Nat) ->
  {W.run(Target.code(),Target.inputs(xs,ys,p,q),m) ==
   S.choose(S.bit(Nat.is_eq(S.count(xs),S.count(ys))),
     attempt(xs,ys,p,q,m,0n,initial(xs,ys,p,q),S.count(xs)),S.bit(False{})) : S.Value}:
  +ls = ready(xs,ys,p,q,0n,initial(xs,ys,p,q))
  %I.ended(I.run(S.count(xs),ops(),ls,m),m) :
    {W.run(Target.code(),Target.inputs(xs,ys,p,q),m) ==
     S.choose(S.bit(Nat.is_eq(S.count(xs),S.count(ys))),finish(_,m),S.bit(False{})) : S.Value}
  {==}

def pass(done: Bool, left: Bool, past: Bool, right: Bool,
         x: Nat, y: Nat, space: Bool, next: S.Value) -> S.Value:
  S.choose(S.bit(done),S.bit(True{}),
    S.choose(S.bit(left),
      guard(checked(ops()),past,
        S.choose(S.bit(right),
          S.choose(S.bit(Nat.is_eq(x,y)),S.choose(S.bit(space),next,S.Fault{}),S.bit(False{})),
          S.Fault{})),S.Fault{}))

def one(+i: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, next: S.Value) -> S.Value:
  pass(Nat.is_ge(i,S.count(xs)),Nat.is_lt(i,S.count(xs)),
       Nat.is_ge(i,S.count(ys)),Nat.is_lt(i,S.count(ys)),
       W.byte(xs,i),W.byte(ys,i),Nat.is_le(Nat.add(i,1n),S.count(xs)),next)

def stop(+xs: List<&2,Nat>, +ys: List<&2,Nat>, p: Nat, q: Nat, m: Nat, +i: Nat,
         ls: W.Locals) ->
  {attempt(xs,ys,p,q,m,i,ls,0n) == one(i,xs,ys,S.Fault{}) : S.Value}:
  {==}

def registers(+xs: List<&2,Nat>, ys: List<&2,Nat>, p: Nat, q: Nat, +i: Nat,
              ls: W.Locals, j: Nat) -> W.Locals:
  W.SetAt{7n,W.Long{j},W.SetAt{6n,W.Long{i},W.SetAt{5n,W.Small{W.byte(xs,i)},ready(xs,ys,p,q,i,ls)}}}

def step(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +p: Nat, +q: Nat, +m: Nat,
         +i: Nat, +ls: W.Locals, +n: Nat) ->
  {attempt(xs,ys,p,q,m,i,ls,1n+n) ==
    one(i,xs,ys,attempt(xs,ys,p,q,m,Nat.add(i,1n),
      registers(xs,ys,p,q,i,ls,Nat.add(i,1n)),n)) : S.Value}:
  {==}

def complete(+i: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, end: Q.After(i,xs,Nil{})) ->
  {one(i,xs,ys,S.Fault{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,Nat.is_ge(i,S.count(xs)),True{},I.done(i,xs,end)) :
    {pass(_,Nat.is_lt(i,S.count(xs)),Nat.is_ge(i,S.count(ys)),Nat.is_lt(i,S.count(ys)),
          W.byte(xs,i),W.byte(ys,i),Nat.is_le(Nat.add(i,1n),S.count(xs)),S.Fault{}) ==
       S.bit(True{}) : S.Value}
  {==}

def compared(+i: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>,
             +x: Nat, +a: List<&2,Nat>, +y: Nat, +b: List<&2,Nat>,
             +next: S.Value, left: I.Read(i,xs,x,a), right: I.Read(i,ys,y,b),
             tail: Q.After(1n+i,xs,a) -> Q.After(1n+i,ys,b) ->
               {next == S.bit(Q.equal(a,b)) : S.Value}) ->
  {one(i,xs,ys,next) == S.bit(Q.equal(x <> a,y <> b)) : S.Value}:
  (past,first,room,h,u) = left
  (over,second,_,j,v) = right
  +answer = S.bit(Q.equal(x <> a,y <> b))
  +l = S.count(xs)
  +r = S.count(ys)
  +s = W.byte(xs,i)
  +t = W.byte(ys,i)
  %Equal.sym(Nat,Nat.add(i,1n),1n+i,A.swap(i,1n)) :
    {pass(Nat.is_ge(i,l),Nat.is_lt(i,l),Nat.is_ge(i,r),Nat.is_lt(i,r),s,t,Nat.is_le(_,l),next) == answer : S.Value}
  +ok = Nat.is_le(1n+i,l)
  %Equal.sym(Bool,Nat.is_ge(i,l),False{},past) :
    {pass(_,Nat.is_lt(i,l),Nat.is_ge(i,r),Nat.is_lt(i,r),s,t,ok,next) == answer : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,l),True{},first) :
    {pass(False{},_,Nat.is_ge(i,r),Nat.is_lt(i,r),s,t,ok,next) == answer : S.Value}
  %Equal.sym(Bool,Nat.is_ge(i,r),False{},over) :
    {pass(False{},True{},_,Nat.is_lt(i,r),s,t,ok,next) == answer : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,r),True{},second) :
    {pass(False{},True{},False{},_,s,t,ok,next) == answer : S.Value}
  %Equal.sym(Bool,ok,True{},room) :
    {pass(False{},True{},False{},True{},s,t,_,next) == answer : S.Value}
  %Equal.sym(Nat,s,x,h) :
    {S.choose(S.bit(Nat.is_eq(_,t)),next,S.bit(False{})) == answer : S.Value}
  %Equal.sym(Nat,t,y,j) :
    {S.choose(S.bit(Nat.is_eq(x,_)),next,S.bit(False{})) == answer : S.Value}
  %Equal.sym(S.Value,next,S.bit(Q.equal(a,b)),tail(u,v)) :
    {S.choose(S.bit(Nat.is_eq(x,y)),_,S.bit(False{})) == answer : S.Value}
  Q.proceed(Nat.is_eq(x,y),Q.equal(a,b))

def walk(a: List<&2,Nat>, b: List<&2,Nat>, +xs: List<&2,Nat>, +ys: List<&2,Nat>,
         +p: Nat, +q: Nat, +m: Nat, +i: Nat, +ls: W.Locals,
         eq: A.Truth(Nat.is_eq(S.count(a),S.count(b))), left: Q.After(i,xs,a), right: Q.After(i,ys,b)) ->
  {attempt(xs,ys,p,q,m,i,ls,S.count(a)) == S.bit(Q.equal(a,b)) : S.Value}:
  match a b:
    case Nil{} Nil{}:
      %Equal.sym(S.Value,attempt(xs,ys,p,q,m,i,ls,0n),one(i,xs,ys,S.Fault{}),stop(xs,ys,p,q,m,i,ls)) :
        {_ == S.bit(True{}) : S.Value}
      complete(i,xs,ys,left)
    case Nil{} y <> t:
      match eq:
    case x <> r Nil{}:
      match eq:
    case +x <> +r +y <> +t:
      +n = S.count(r)
      +answer = S.bit(Q.equal(x <> r,y <> t))
      +j = Nat.add(i,1n)
      +next = registers(xs,ys,p,q,i,ls,j)
      %Equal.sym(S.Value,attempt(xs,ys,p,q,m,i,ls,1n+n),
                 one(i,xs,ys,attempt(xs,ys,p,q,m,j,next,n)),step(xs,ys,p,q,m,i,ls,n)) :
        {_ == answer : S.Value}
      %Equal.sym(Nat,j,1n+i,A.swap(i,1n)) :
        {one(i,xs,ys,attempt(xs,ys,p,q,m,_,next,n)) == answer : S.Value}
      compared(i,xs,ys,x,r,y,t,attempt(xs,ys,p,q,m,1n+i,next,n),
        I.read(i,xs,x,r,left),I.read(i,ys,y,t,right),
        u => v => walk(r,t,xs,ys,p,q,m,1n+i,next,eq,u,v))

def Target.execution(xs,ys,p,q,m):
  +xs = xs
  +ys = ys
  +p = p
  +q = q
  +m = m
  +ls = initial(xs,ys,p,q)
  +body = attempt(xs,ys,p,q,m,0n,ls,S.count(xs))
  +same = Nat.is_eq(S.count(xs),S.count(ys))
  +answer = Q.equal(xs,ys)
  +result = G.eval(C.tree(),C.inputs(xs,ys),S.Modulo{m})
  %Equal.sym(S.Value,W.run(Target.code(),Target.inputs(xs,ys,p,q),m),
             S.choose(S.bit(same),body,S.bit(False{})),enter(xs,ys,p,q,m)) : {_ == result : S.Value}
  %Equal.sym(S.Value,S.choose(S.bit(same),body,S.bit(False{})),S.bit(answer),
             Q.dispatch(same,answer,body,h => Q.length(xs,ys,h),
               e => walk(xs,ys,xs,ys,p,q,m,0n,ls,e,{==},{==}))) : {_ == result : S.Value}
  Equal.sym(S.Value,result,S.bit(answer),
    R.returned(C.tree(),C.inputs(xs,ys),m,S.Bit{answer},
      %User.raw(xs,ys) : {_ == S.bit(answer) : S.Value}
      User.exact(xs,ys)))
