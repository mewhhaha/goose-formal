import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# A search that calls itself until its last argument is 1. Local 4 holds
# the answer, below the result of the nested call.
def index() -> W.Immediate:
  W.Groups{9n,0n}

def search() -> W.Code:
  W.Step{W.False32{},W.Step{W.Set{4n},W.Block{
    W.Step{W.Get{3n},W.Step{W.Const64{0n},W.Step{W.Ne64{},W.Step{W.BrIf{0n},
    W.Step{W.True32{},W.Step{W.Get{0n},W.Step{W.Get{1n},W.Step{W.Get{2n},W.Step{W.Const64{1n},
    W.Call{index(),4n,W.End{},W.IfVoid{W.Step{W.Br{1n},W.End{}},W.Step{W.Set{4n},W.End{}}}}}}}}}}}}},
    W.Step{W.Get{4n},W.End{}}}}}

def enter(+arity: Nat) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{1n},W.Step{W.Get{2n},W.Step{W.Const64{0n},W.Call{index(),arity,search(),W.End{}}}}}}

# Run code as the body of a helper with three arguments.
def inside(body: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{1n},W.Step{W.Get{2n},W.Call{W.Groups{12n,0n},3n,body,W.End{}}}}}

# Continue the loop, or skip the assignment, while the search is false.
def repeat() -> W.Code:
  W.Loop{W.Block{W.Step{W.Get{0n},W.Step{W.Get{1n},W.Step{W.Get{2n},W.Step{W.Const64{0n},W.Call{index(),4n,search(),
    W.Step{W.BrIf{0n},W.Step{W.Br{1n},W.End{}}}}}}}},W.End{}},W.Step{W.True32{},W.End{}}}

def choose() -> W.Code:
  W.Step{W.False32{},W.Step{W.Set{4n},W.Step{W.True32{},W.IfVoid{
    W.Step{W.Get{0n},W.Step{W.Get{1n},W.Step{W.Get{2n},W.Step{W.Const64{0n},W.Call{index(),4n,search(),W.Step{W.Set{4n},W.End{}}}}}}},
    W.Step{W.Get{4n},W.End{}}}}}}

def run(code: W.Code, limit: Nat) -> S.Value:
  W.nested_entry(code,W.SetAt{2n,W.Long{0n},W.SetAt{1n,W.Long{0n},W.SetAt{0n,W.Long{0n},W.BaseLocals{}}}},
    0n,index(),search(),4n,limit,Nil{})

law direct: {run(enter(4n),2n) == S.bit(True{}) : S.Value}
def direct(): {==}

# The nested call inside the helper's copy is linked too.
law through: {run(inside(enter(4n)),2n) == S.bit(True{}) : S.Value}
def through(): {==}

# Also from a loop or a branch in the helper.
law again: {run(inside(repeat()),2n) == S.bit(True{}) : S.Value}
def again(): {==}

law branch: {run(inside(choose()),2n) == S.bit(True{}) : S.Value}
def branch(): {==}

# A missing copy, another arity and a loop in the root all trap.
law short: {run(inside(enter(4n)),1n) == S.Fault{} : S.Value}
def short(): {==}

law arity: {run(enter(3n),2n) == S.Fault{} : S.Value}
def arity(): {==}

law loop: {run(W.Loop{W.End{},enter(4n)},2n) == S.Fault{} : S.Value}
def loop(): {==}
