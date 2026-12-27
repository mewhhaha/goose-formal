import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Bits.bend as B
import ./CarryRounds.bend as A
import ./Goose.bend as G
import ./Capture.bend as C
import ./PROOF.bend as P
import ./Target.bend as T

def body() -> W.Code:
  W.Step{W.Get{4n},W.Step{W.Const64{0n},W.Step{W.Eq64{},W.Step{W.BrIf{1n},
  W.Step{W.Get{3n},W.Step{W.Get{4n},W.Step{W.And64{},W.Step{W.Const64{1n},
  W.Step{W.Shl64{},W.Step{W.Set{5n},W.Step{W.Get{3n},W.Step{W.Get{4n},
  W.Step{W.Xor64{},W.Step{W.Set{3n},W.Step{W.Get{5n},W.Step{W.Set{4n},
  W.Step{W.Br{0n},W.End{}}}}}}}}}}}}}}}}}}

def store() -> W.Code:
  W.Step{W.Get{3n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}

def exit() -> W.Code:
  W.Step{W.Get{6n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}

# The loop header snapshots all seven slots. The stack pointer and
# arguments survive each visit. Slot 5 is unused until the first carry.
def locals(a: Nat,b: Nat,x: Nat,y: W.Slot,t: W.Slot) -> W.Locals:
  W.SetAt{6n,W.Saved{},W.SetAt{5n,t,W.SetAt{4n,y,W.SetAt{3n,W.Long{x},
    W.SetAt{2n,W.Unknown{},W.SetAt{1n,W.Long{b},W.SetAt{0n,W.Long{a},W.BaseLocals{}}}}}}}}

def run(n: Nat,a: Nat,b: Nat,x: Nat,y: W.Slot,t: W.Slot,m: Nat) -> S.Value:
  W.observe(W.looped_within(
    W.Block{W.Block{W.rounds_left(n,7n,body()),store()},exit()},
    W.Run{locals(a,b,x,y,t),W.EmptyStack{},W.Plain{W.Saved{}}},m,W.scratch()))

def entered(+n: Nat,+a: Nat,+b: Nat,+m: Nat) ->
  {W.looped(T.code(),T.inputs(a,b),m,7n,W.Trip{n,W.NoTrips{},W.NoTrips{}},W.NoCallee{}) ==
   run(n,S.bits64(a),S.bits64(b),S.bits64(a),W.Long{S.bits64(b)},W.Unknown{},m) : S.Value}:
  {==}

def choose(+y: Nat,+x: Nat,+later: S.Value,+answer: S.Value,proof: {later == answer : S.Value}) ->
  {S.choose(S.bit(Nat.is_eq(y,0n)),S.word(x),later) == S.choose(S.bit(Nat.is_ne(y,0n)),answer,S.word(x)) : S.Value}:
  match y:
    case 0n: {==}
    case 1n+n: proof

# After a shift the interpreter keeps its operands together. Equality,
# AND and XOR read that slot at its actual truncated 64-bit value.
def moved(x: Nat,y: Nat) -> W.Slot:
  W.Shifted64{B.masked(64n,x,y),1n}

def again(n: Nat,+a: Nat,+b: Nat,+x: Nat,+k: Nat,+m: Nat) ->
  {run(n,a,b,x,W.Shifted64{k,1n},W.Shifted64{k,1n},m) == A.run(n,x,W.shifted_value(k,1n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      +y = W.shifted_value(k,1n)
      +z = moved(x,y)
      +v = A.keep(x,y)
      choose(y,x,run(j,a,b,v,z,z,m),A.run(j,v,S.bits64(A.step(x,y))),
        again(j,a,b,v,B.masked(64n,x,y),m))

def first(n: Nat,+a: Nat,+b: Nat,+m: Nat) ->
  {run(n,a,b,a,W.Long{b},W.Unknown{},m) == A.run(n,a,b) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      +z = moved(a,b)
      +v = A.keep(a,b)
      choose(b,a,run(j,a,b,v,z,z,m),A.run(j,v,S.bits64(A.step(a,b))),
        again(j,a,b,v,B.masked(64n,a,b),m))

# The extra round checks for zero after the last carry has shifted out.
def count() -> {65n == Nat.add(64n,1n) : Nat}:
  {==}

def T.execution(a,b,m):
  +a = a
  +b = b
  +m = m
  +x = S.bits64(a)
  +y = S.bits64(b)
  +start = run(65n,x,y,x,W.Long{y},W.Unknown{},m)
  +value = A.run(65n,x,y)
  +rhs = G.eval(C.tree(),C.inputs(a,b),S.Modulo{m})
  +lhs = W.looped(T.code(),T.inputs(a,b),m,7n,W.Trip{65n,W.NoTrips{},W.NoTrips{}},W.NoCallee{})
  %count() : {W.looped(T.code(),T.inputs(a,b),m,7n,W.Trip{_,W.NoTrips{},W.NoTrips{}},W.NoCallee{}) == rhs : S.Value}
  Equal.trans(S.Value,lhs,start,rhs,entered(65n,a,b,m),
    Equal.trans(S.Value,start,value,rhs,first(65n,x,y,m),
    Equal.sym(S.Value,rhs,value,
      Equal.trans(S.Value,rhs,A.run(S.allowed(63n,S.word64(a)),x,y),value,
        P.both(a,b,S.Modulo{m}),P.fixed(a,b)))))
