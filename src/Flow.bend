import Base
import ./Signed.bend as Z

# Labels are local to a procedure. A call saves its continuation and the
# caller's whole local vector. The callee returns a vector to its caller.
type Edge is Data:
  Jump{dst: Nat}
  Choose{yes: Nat, no: Nat}
  Invoke{proc: Nat, resume: Nat}
  Ret{}

type Stack is Data:
  Top{}
  Saved{proc: Nat, pc: Nat, locals: List<&2,Nat>, parent: Stack}

type State is Data:
  Live{proc: Nat, pc: Nat, locals: List<&2,Nat>, stack: Stack}
  Finished{result: List<&2,Nat>}
  Invalid{}

# Expression and effect semantics are parameters. Each step computes a
# guard and next locals, or the argument/result vector at a call boundary.
type Change is Data:
  Update{test: Bool, values: List<&2,Nat>}

def restore(~combine: List<&2,Nat> -> List<&2,Nat> -> List<&2,Nat>,
            values: List<&2,Nat>, stack: Stack) -> State:
  match stack:
    case Top{}: Finished{values}
    case Saved{proc,pc,xs,tail}: Live{proc,pc,combine(xs,values),tail}

def transfer(~combine: List<&2,Nat> -> List<&2,Nat> -> List<&2,Nat>,
             edge: Maybe<&2,Edge>, +proc: Nat, old: List<&2,Nat>, change: Change, stack: Stack) -> State:
  match edge change:
    case None{} _: Invalid{}
    case Some{Jump{dst}} Update{b,xs}: Live{proc,dst,xs,stack}
    case Some{Choose{yes,no}} Update{b,xs}: Live{proc,Bool.pick(Nat,b,yes,no),xs,stack}
    case Some{Invoke{callee,back}} Update{b,xs}: Live{callee,0n,xs,Saved{proc,back,old,stack}}
    case Some{Ret{}} Update{b,xs}: restore(~combine,xs,stack)

def step(~graph: Nat -> Nat -> Maybe<&2,Edge>,
         ~effect: Nat -> Nat -> List<&2,Nat> -> Change,
         ~combine: List<&2,Nat> -> List<&2,Nat> -> List<&2,Nat>, state: State) -> State:
  match state:
    case Invalid{}: Invalid{}
    case Finished{xs}: Finished{xs}
    case Live{+proc,+pc,+xs,stack}:
      transfer(~combine,graph(proc,pc),proc,xs,effect(proc,pc,xs),stack)

# Running out of fuel leaves a live state. Neither it nor a missing
# instruction is a completed call.
def run(~next: State -> State, fuel: Nat, state: State) -> State:
  match fuel:
    case 0n: state
    case 1n+n: run(~next,n,next(state))

def Complete(state: State) -> Type:
  match state:
    case Finished{xs}: Unit
    case _: Empty

def Preserved(~next: State -> State, -inv: State -> Type) -> Type:
  @+s:State -> inv(s) -> inv(next(s))

def partial(~next: State -> State, ~inv: State -> Type, ~kept: Preserved(~next,inv),
            fuel: Nat, +state: State, start: inv(state)) -> inv(run(~next,fuel,state)):
  match fuel:
    case 0n: start
    case 1n+n: partial(~next,~inv,~kept,n,next(state),kept(state,start))

# A natural-valued rank on the whole configuration includes pending
# return continuations. It may rise on an individual argument, but must
# decrease on the full stack whenever the rank is positive.
def Smaller(next: Nat, current: Nat) -> Type:
  match current:
    case 0n: {next == 0n : Nat}
    case 1n+n: Z.Below(next,1n+n)

def Ranking(~next: State -> State, ~inv: State -> Type, ~rank: State -> Nat) -> Type:
  @+s:State -> inv(s) -> inv(next(s)) & Smaller(rank(next(s)),rank(s))

def Zero(~inv: State -> Type, ~rank: State -> Nat) -> Type:
  @+s:State -> inv(s) -> {rank(s) == 0n : Nat} -> Complete(s)

def bottom(n: Nat, bad: Z.Below(n,0n)) -> Empty:
  match n:
    case 0n: match bad:
    case 1n+i: match bad:

def transit(a: Nat, b: Nat, c: Nat, ab: Z.Below(a,b), bc: Z.Below(b,1n+c)) -> Z.Below(a,c):
  match a b c:
    case 0n 0n _: match ab:
    case 1n+i 0n _: match ab:
    case 0n 1n+j 0n: bottom(j,bc)
    case 1n+i 1n+j 0n: bottom(j,bc)
    case 0n 1n+j 1n+k: Unit{}
    case 1n+i 1n+j 1n+k: transit(i,j,k,ab,bc)

def decrease(+a: Nat, +b: Nat, +fuel: Nat, less: Smaller(a,b), room: Z.Below(b,2n+fuel)) ->
  Z.Below(a,1n+fuel):
  match b:
    case 0n:
      %Equal.sym(Nat,a,0n,less) : Z.Below(_,1n+fuel)
      Unit{}
    case 1n+j: transit(a,1n+j,1n+fuel,less,room)

def none_left(a: Nat, small: Z.Below(a,1n)) -> {a == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+0n:
      match small:
    case 1n+1n+j:
      match small:

def bounded(~next: State -> State, ~inv: State -> Type, ~rank: State -> Nat,
            +fuel: Nat, +s: State) -> Type:
  inv(s) & Z.Below(rank(s),1n+fuel)

def zero(~inv: State -> Type, ~rank: State -> Nat, done: Zero(~inv,~rank),
         +s: State, pair: inv(s) & Z.Below(rank(s),1n)) -> Complete(s):
  (start,room) = pair
  done(s,start,none_left(rank(s),room))

def decrease_both(~next: State -> State, ~inv: State -> Type, ~rank: State -> Nat,
                  +n: Nat, +s: State, pair: inv(next(s)) & Smaller(rank(next(s)),rank(s)),
                  room: Z.Below(rank(s),2n+n)) -> bounded(~next,~inv,~rank,n,next(s)):
  (stable,less) = pair
  (stable,decrease(rank(next(s)),rank(s),n,less,room))

def advance(~next: State -> State, ~inv: State -> Type, ~rank: State -> Nat,
            ~down: Ranking(~next,~inv,~rank), +n: Nat, +s: State, pair: bounded(~next,~inv,~rank,1n+n,s)) ->
  bounded(~next,~inv,~rank,n,next(s)):
  (start,room) = pair
  decrease_both(~next,~inv,~rank,n,s,down(s,start),room)

def total(~next: State -> State, ~inv: State -> Type, ~rank: State -> Nat,
          ~down: Ranking(~next,~inv,~rank), done: Zero(~inv,~rank),
          +fuel: Nat, +s: State, start: bounded(~next,~inv,~rank,fuel,s)) ->
  Complete(run(~next,fuel,s)):
  match fuel:
    case 0n: zero(~inv,~rank,done,s,start)
    case 1n+ +n:
      total(~next,~inv,~rank,~down,done,n,next(s),advance(~next,~inv,~rank,~down,n,s,start))

def lookup(code: List<&2,Edge>, pc: Nat) -> Maybe<&2,Edge>:
  match code pc:
    case Nil{} _: None{}
    case x <> xs 0n: Some{x}
    case x <> xs 1n+i: lookup(xs,i)

# Fragment-local import indices resolve through each procedure's own
# callee table. The target procedure may itself be in the same group.
def resolve(imports: List<&2,Nat>, slot: Nat, back: Nat) -> Maybe<&2,Edge>:
  match imports slot:
    case Nil{} _: None{}
    case proc <> t 0n: Some{Invoke{proc,back}}
    case proc <> t 1n+i: resolve(t,i,back)

def link(op: Maybe<&2,Edge>, imports: List<&2,Nat>) -> Maybe<&2,Edge>:
  match op:
    case None{}: None{}
    case Some{Invoke{i,back}}: resolve(imports,i,back)
    case Some{x}: Some{x}
