import Base
import ./BitMachine.bend as M
import ./Bits.bend as B
import ./CarryRounds.bend as A
import ./Memory.bend as Memory
import ./Semantics.bend as S
import ./Wasm.bend as W

def value(v: S.Value) -> Nat:
  match v:
    case S.Good{S.Word{x}}: x
    case _: 0n

# What follows the inner loop depends on its sum but not on the
# saved carry or temporary. No case of the outer loop reads either.
def returned(n: Nat,k: Nat,ls: W.Locals,+m: Nat) -> S.Value:
  f : W.Flow = W.Jump{0n,ls,W.Plain{W.Saved{}}}
  g = M.resume(M.resume(M.resume(f,M.store(),m),M.added(),m),M.advance(),m)
  M.finish(M.resume(g,W.round_mark(11n,W.rounds_left(n,11n,M.body(k))),m),m)

def Done(n: Nat,k: Nat,a: Nat,b: Nat,x: W.Slot,y: Nat,r: Nat,u: W.Slot,m: Nat,q: Nat,v: S.Value) -> Type:
  @d: W.Slot -> @t: W.Slot ->
  {returned(n,k,M.locals(a,b,x,y,r,u,W.Long{q},d,t),m) == v : S.Value}

def stop(+n: Nat,+k: Nat,+a: Nat,+b: Nat,+x: W.Slot,+y: Nat,+r: Nat,+u: W.Slot,+m: Nat,
         +q: Nat,+v: S.Value,+c: Nat,+d: W.Slot,+t: W.Slot,
         same: {S.word(c) == S.word(q) : S.Value}) ->
  Done(n,k,a,b,x,y,r,u,m,q,v) ->
  {returned(n,k,M.locals(a,b,x,y,r,u,W.Long{c},d,t),m) == v : S.Value}:
  done =>
    %Equal.sym(S.Value,S.word(c),S.word(q),same) :
      {returned(n,k,M.locals(a,b,x,y,r,u,W.Long{value(_)},d,t),m) == v : S.Value}
    done(d,t)

def choose(-F: Type,+c: Nat,+d: Nat,+q: Nat,+later: S.Value,+end: S.Value,+next: S.Value,+v: S.Value,
           same: {S.choose(S.bit(Nat.is_ne(d,0n)),later,S.word(c)) == S.word(q) : S.Value},
           halt: {S.word(c) == S.word(q) : S.Value} -> F -> {end == v : S.Value},
           again: {later == S.word(q) : S.Value} -> F -> {next == v : S.Value}) ->
  F -> {S.choose(S.bit(Nat.is_eq(d,0n)),end,next) == v : S.Value}:
  match d:
    case 0n: halt(same)
    case 1n+j: again(same)

def run(h: Nat,n: Nat,k: Nat,a: Nat,b: Nat,x: W.Slot,y: Nat,r: Nat,u: W.Slot,m: Nat,c: Nat,d: W.Slot,t: W.Slot) -> S.Value:
  M.inner(h,n,k,M.locals(a,b,x,y,r,u,W.Long{c},d,t),m)

def impossible(-F: Type,+q: Nat,bad: {S.Fault{} == S.word(q) : S.Value}) -> F:
  Empty.absurd(F,Memory.failure(S.Word{q},bad))

# The current carry is held as a left shift. The loop can exit only
# when its truncated 64-bit value is zero.
def shifted(h: Nat,+n: Nat,+k: Nat,+a: Nat,+b: Nat,+x: W.Slot,+y: Nat,+r: Nat,+u: W.Slot,+m: Nat,
            +c: Nat,+z: Nat,+t: W.Slot,+q: Nat,+v: S.Value,
            same: {A.run(h,c,W.shifted_value(z,1n)) == S.word(q) : S.Value}) ->
  Done(n,k,a,b,x,y,r,u,m,q,v) ->
  {run(h,n,k,a,b,x,y,r,u,m,c,W.Shifted64{z,1n},t) == v : S.Value}:
  match h:
    case 0n:
      impossible(Done(n,k,a,b,x,y,r,u,m,q,v) ->
        {run(0n,n,k,a,b,x,y,r,u,m,c,W.Shifted64{z,1n},t) == v : S.Value},q,same)
    case 1n+ +j:
      +d = W.shifted_value(z,1n)
      +p = B.masked(64n,c,d)
      +e = A.keep(c,d)
      +w : W.Slot = W.Shifted64{p,1n}
      end = returned(n,k,M.locals(a,b,x,y,r,u,W.Long{c},W.Shifted64{z,1n},t),m)
      next = run(j,n,k,a,b,x,y,r,u,m,e,w,w)
      choose(Done(n,k,a,b,x,y,r,u,m,q,v),c,d,q,A.run(j,e,W.shifted_value(p,1n)),end,next,v,same,
        eq => stop(n,k,a,b,x,y,r,u,m,q,v,c,W.Shifted64{z,1n},t,eq),
        eq => shifted(j,n,k,a,b,x,y,r,u,m,e,p,w,q,v,eq))

def first(h: Nat,+n: Nat,+k: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+r: Nat,+u: W.Slot,+m: Nat,
          +t: W.Slot,+q: Nat,+v: S.Value,same: {A.run(h,r,x) == S.word(q) : S.Value}) ->
  Done(n,k,a,b,W.Long{x},y,r,u,m,q,v) ->
  {run(h,n,k,a,b,W.Long{x},y,r,u,m,r,W.Long{x},t) == v : S.Value}:
  match h:
    case 0n:
      impossible(Done(n,k,a,b,W.Long{x},y,r,u,m,q,v) ->
        {run(0n,n,k,a,b,W.Long{x},y,r,u,m,r,W.Long{x},t) == v : S.Value},q,same)
    case 1n+ +j:
      +p = B.masked(64n,r,x)
      +e = A.keep(r,x)
      +w : W.Slot = W.Shifted64{p,1n}
      end = returned(n,k,M.locals(a,b,W.Long{x},y,r,u,W.Long{r},W.Long{x},t),m)
      next = run(j,n,k,a,b,W.Long{x},y,r,u,m,e,w,w)
      choose(Done(n,k,a,b,W.Long{x},y,r,u,m,q,v),r,x,q,A.run(j,e,W.shifted_value(p,1n)),end,next,v,same,
        eq => stop(n,k,a,b,W.Long{x},y,r,u,m,q,v,r,W.Long{x},t,eq),
        eq => shifted(j,n,k,a,b,W.Long{x},y,r,u,m,e,p,w,q,v,eq))
