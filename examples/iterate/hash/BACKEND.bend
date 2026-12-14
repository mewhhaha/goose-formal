import Base
import ./Backedge.bend as Edge
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Capture.bend as C
import ./Goose.bend as G
import ./Hash.bend as H
import ./Iteration.bend as I
import ./Model.bend as Model
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Target.bend as Target
import ./Wasm.bend as W

def ops() -> W.Code:
  Edge.body(Target.code())

def finish(f: W.Flow, +m: Nat) -> S.Value:
  widen : W.Code = W.Step{W.Get{6n},W.Step{W.Extend32{},W.Step{W.Set{1n},W.Step{W.Br{0n},W.End{}}}}}
  done : W.Code = W.Step{W.Get{5n},W.Step{W.WriteSP{},W.Step{W.Get{1n},W.End{}}}}
  W.observe(W.exec(done,W.leave(W.exec(widen,W.leave(f),m)),m))

def initial(+xs: List<&2,Nat>, +p: Nat) -> W.Locals:
  W.SetAt{7n,W.Pointer{p,xs},W.SetAt{4n,W.Long{S.count(xs)},
    W.SetAt{3n,W.Long{0n},W.SetAt{2n,I.packed(p,xs),
    W.SetAt{6n,W.Pattern{H.seed_bits()},W.SetAt{5n,W.Saved{},Target.inputs(xs,p)}}}}}}

# On every backedge, local 6 holds the current unsigned hash and
# local 3 the index of the next unread byte.
def ready(+xs: List<&2,Nat>, +p: Nat, i: Nat, h: List<&2,Bool>, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.Pointer{p,xs},W.SetAt{6n,W.Pattern{h},
    W.SetAt{5n,W.Saved{},W.SetAt{4n,W.Long{S.count(xs)},W.SetAt{3n,W.Long{i},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,I.packed(p,xs),ls}}}}}}}}}

def attempt(xs: List<&2,Nat>, p: Nat, +m: Nat, i: Nat, h: List<&2,Bool>,
            ls: W.Locals, remaining: Nat) -> S.Value:
  finish(I.run(remaining,ops(),ready(xs,p,i,h,ls),m),m)

def run(xs: List<&2,Nat>, p: Nat, m: Nat) -> S.Value:
  W.run(Target.code(),Target.inputs(xs,p),m)

def enter(+xs: List<&2,Nat>, +p: Nat, +m: Nat) ->
  {run(xs,p,m) == attempt(xs,p,m,0n,H.seed_bits(),initial(xs,p),S.count(xs)) : S.Value}:
  +ls = ready(xs,p,0n,H.seed_bits(),initial(xs,p))
  %I.ended(I.run(S.count(xs),ops(),ls,m),m) : {run(xs,p,m) == finish(_,m) : S.Value}
  {==}

def pass(done: Bool, safe: Bool, space: Bool, h: List<&2,Bool>, next: S.Value) -> S.Value:
  S.choose(S.bit(done),S.word(B.value(h)),S.choose(S.bit(safe),
    S.choose(S.bit(space),next,S.Fault{}),S.Fault{}))

def one(+i: Nat, +xs: List<&2,Nat>, h: List<&2,Bool>, next: S.Value) -> S.Value:
  pass(Nat.is_ge(i,S.count(xs)),Nat.is_lt(i,S.count(xs)),
       Nat.is_le(Nat.add(i,1n),S.count(xs)),h,next)

def stop(+xs: List<&2,Nat>, p: Nat, m: Nat, +i: Nat, +h: List<&2,Bool>, ls: W.Locals) ->
  {attempt(xs,p,m,i,h,ls,0n) == one(i,xs,h,S.Fault{}) : S.Value}:
  {==}

def after(+xs: List<&2,Nat>, +p: Nat, m: Nat, i: Nat, +h: List<&2,Bool>,
          ls: W.Locals, n: Nat, +x: Nat, +j: Nat) -> S.Value:
  +new = H.push(32n,H.prime_bits(),h,x)
  regs : W.Locals = W.SetAt{3n,W.Long{j},W.SetAt{6n,W.Pattern{new},
    W.SetAt{8n,W.Small{x},ready(xs,p,i,h,ls)}}}
  attempt(xs,p,m,j,new,regs,n)

def step(+xs: List<&2,Nat>, +p: Nat, +m: Nat, +i: Nat, +h: List<&2,Bool>,
         +ls: W.Locals, +n: Nat) ->
  {attempt(xs,p,m,i,h,ls,1n+n) ==
    one(i,xs,h,after(xs,p,m,i,h,ls,n,W.byte(xs,i),Nat.add(i,1n))) : S.Value}:
  {==}

def complete(+i: Nat, +xs: List<&2,Nat>, +h: List<&2,Bool>, end: Q.After(i,xs,Nil{})) ->
  {one(i,xs,h,S.Fault{}) == S.word(B.value(h)) : S.Value}:
  %Equal.sym(Bool,Nat.is_ge(i,S.count(xs)),True{},I.done(i,xs,end)) :
    {pass(_,Nat.is_lt(i,S.count(xs)),Nat.is_le(Nat.add(i,1n),S.count(xs)),h,S.Fault{}) ==
     S.word(B.value(h)) : S.Value}
  {==}

def advance(+i: Nat, +xs: List<&2,Nat>, +x: Nat, +a: List<&2,Nat>, +h: List<&2,Bool>,
            read: I.Read(i,xs,x,a), next: @+v:Nat -> @+j:Nat -> S.Value,
            tail: Q.After(1n+i,xs,a) -> {next(x,1n+i) == User.sum(x <> a,h) : S.Value}) ->
  {one(i,xs,h,next(W.byte(xs,i),Nat.add(i,1n))) == User.sum(x <> a,h) : S.Value}:
  (past,safe,room,hit,u) = read
  +answer = User.sum(x <> a,h)
  +l = S.count(xs)
  +s = W.byte(xs,i)
  %Equal.sym(Nat,Nat.add(i,1n),1n+i,A.swap(i,1n)) :
    {pass(Nat.is_ge(i,l),Nat.is_lt(i,l),Nat.is_le(_,l),h,next(s,_)) == answer : S.Value}
  %Equal.sym(Bool,Nat.is_ge(i,l),False{},past) :
    {pass(_,Nat.is_lt(i,l),Nat.is_le(1n+i,l),h,next(s,1n+i)) == answer : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,l),True{},safe) :
    {pass(False{},_,Nat.is_le(1n+i,l),h,next(s,1n+i)) == answer : S.Value}
  %Equal.sym(Bool,Nat.is_le(1n+i,l),True{},room) :
    {pass(False{},True{},_,h,next(s,1n+i)) == answer : S.Value}
  %Equal.sym(Nat,s,x,hit) : {next(_,1n+i) == answer : S.Value}
  tail(u)

def walk(a: List<&2,Nat>, +xs: List<&2,Nat>, +p: Nat, +m: Nat, +i: Nat, +h: List<&2,Bool>,
         +ls: W.Locals, at: Q.After(i,xs,a)) ->
  {attempt(xs,p,m,i,h,ls,S.count(a)) == User.sum(a,h) : S.Value}:
  match a:
    case Nil{}:
      %Equal.sym(S.Value,attempt(xs,p,m,i,h,ls,0n),one(i,xs,h,S.Fault{}),stop(xs,p,m,i,h,ls)) :
        {_ == User.sum(Nil{},h) : S.Value}
      complete(i,xs,h,at)
    case +x <> +r:
      +n = S.count(r)
      +new = H.push(32n,H.prime_bits(),h,x)
      +next : W.Locals = W.SetAt{3n,W.Long{1n+i},W.SetAt{6n,W.Pattern{new},
        W.SetAt{8n,W.Small{x},ready(xs,p,i,h,ls)}}}
      %Equal.sym(S.Value,attempt(xs,p,m,i,h,ls,1n+n),
                 one(i,xs,h,after(xs,p,m,i,h,ls,n,W.byte(xs,i),Nat.add(i,1n))),
                 step(xs,p,m,i,h,ls,n)) : {_ == User.sum(x <> r,h) : S.Value}
      advance(i,xs,x,r,h,I.read(i,xs,x,r,at),+c => +j => after(xs,p,m,i,h,ls,n,c,j),
        u => walk(r,xs,p,m,1n+i,new,next,u))

def Target.execution(xs,p,m):
  +xs = xs
  +p = p
  +m = m
  +result = G.eval(C.tree(),C.inputs(xs),S.Modulo{m})
  +ls = initial(xs,p)
  +h = H.seed_bits()
  %Equal.sym(S.Value,run(xs,p,m),attempt(xs,p,m,0n,h,ls,S.count(xs)),enter(xs,p,m)) :
    {_ == result : S.Value}
  %Equal.sym(S.Value,attempt(xs,p,m,0n,h,ls,S.count(xs)),User.sum(xs,h),
             walk(xs,xs,p,m,0n,h,ls,{==})) : {_ == result : S.Value}
  Equal.sym(S.Value,result,User.sum(xs,h),
    R.returned(C.tree(),C.inputs(xs),m,S.Word{B.value(H.encoded(xs,32n,H.prime_bits(),h))},
      %User.translation(xs) : {_ == User.sum(xs,h) : S.Value}
      User.walk(xs,xs,0n,h,{==})))
