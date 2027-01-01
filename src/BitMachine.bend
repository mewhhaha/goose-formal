import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# Two bounded loops. The inner loop adds the accumulator and the
# current factor, and its result is assigned to the accumulator.
def carry() -> W.Code:
  W.Step{W.Get{8n},W.Step{W.Const64{0n},W.Step{W.Eq64{},W.Step{W.BrIf{1n},
  W.Step{W.Get{7n},W.Step{W.Get{8n},W.Step{W.And64{},W.Step{W.Const64{1n},
  W.Step{W.Shl64{},W.Step{W.Set{9n},W.Step{W.Get{7n},W.Step{W.Get{8n},
  W.Step{W.Xor64{},W.Step{W.Set{7n},W.Step{W.Get{9n},W.Step{W.Set{8n},
  W.Step{W.Br{0n},W.End{}}}}}}}}}}}}}}}}}}

def store() -> W.Code:
  W.Step{W.Get{7n},W.Step{W.Set{3n},W.Step{W.Br{0n},W.End{}}}}

def added() -> W.Code:
  W.Step{W.Get{3n},W.Step{W.Set{6n},W.End{}}}

def test(k: Nat) -> W.Code:
  W.Step{W.Get{5n},W.Step{W.Const64{1n},W.Step{W.And64{},W.Step{W.Const64{0n},
  W.Step{W.Eq64{},W.Step{W.BrIf{0n},W.Step{W.Get{6n},W.Step{W.Set{7n},
  W.Step{W.Get{4n},W.Step{W.Set{8n},
  W.Block{W.Block{W.round_mark(11n,W.rounds_left(k,11n,carry())),store()},added()}}}}}}}}}}}

def advance() -> W.Code:
  W.Step{W.Get{4n},W.Step{W.Const64{1n},W.Step{W.Shl64{},W.Step{W.Set{4n},
  W.Step{W.Get{5n},W.Step{W.Const64{1n},W.Step{W.Shr64{},W.Step{W.Set{5n},
  W.Step{W.Br{0n},W.End{}}}}}}}}}}

def body(k: Nat) -> W.Code:
  W.Step{W.Get{5n},W.Step{W.Const64{0n},W.Step{W.Eq64{},W.Step{W.BrIf{1n},
  W.Block{test(k),advance()}}}}}

def answer() -> W.Code:
  W.Step{W.Get{6n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}

def exit() -> W.Code:
  W.Step{W.Get{10n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}

def locals(a: Nat,b: Nat,x: W.Slot,y: Nat,r: Nat,u: W.Slot,c: W.Slot,d: W.Slot,t: W.Slot) -> W.Locals:
  W.SetAt{10n,W.Saved{},W.SetAt{9n,t,W.SetAt{8n,d,W.SetAt{7n,c,
  W.SetAt{6n,W.Long{r},W.SetAt{5n,W.Long{y},W.SetAt{4n,x,W.SetAt{3n,u,
  W.SetAt{2n,W.Unknown{},W.SetAt{1n,W.Long{b},W.SetAt{0n,W.Long{a},W.BaseLocals{}}}}}}}}}}}}

def start(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}

def drive(code: W.Code, f: W.Flow,m: Nat) -> W.Flow:
  W.looped_within(code,f,m,W.scratch())

def resume(f: W.Flow, tail: W.Code,m: Nat) -> W.Flow:
  drive(tail,W.restore(W.EmptyStack{},W.leave(f)),m)

def finish(f: W.Flow,+m: Nat) -> S.Value:
  W.observe(resume(resume(f,answer(),m),exit(),m))

def outer(n: Nat,k: Nat,ls: W.Locals,+m: Nat) -> S.Value:
  finish(drive(W.rounds_left(n,11n,body(k)),start(ls),m),m)

def inner(h: Nat,n: Nat,k: Nat,ls: W.Locals,+m: Nat) -> S.Value:
  f = drive(W.rounds_left(h,11n,carry()),start(ls),m)
  g = resume(resume(resume(f,store(),m),added(),m),advance(),m)
  finish(resume(g,W.round_mark(11n,W.rounds_left(n,11n,body(k))),m),m)

def entered(+n: Nat,+k: Nat,+a: Nat,+b: Nat,+m: Nat) ->
  {W.looped(T.code(),T.inputs(a,b),m,11n,W.Trip{n,W.Trip{k,W.NoTrips{},W.NoTrips{}},W.NoTrips{}},W.NoCallee{}) ==
   outer(n,k,locals(S.bits64(a),S.bits64(b),W.Long{S.bits64(a)},S.bits64(b),0n,
                    W.Unknown{},W.Unknown{},W.Unknown{},W.Unknown{}),m) : S.Value}:
  {==}
