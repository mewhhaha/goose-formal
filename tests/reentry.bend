import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

def zero_shift(+x: Nat,+ls: W.Locals,+st: W.State,+m: Nat) ->
  {W.exec(W.Step{W.False32{},W.Step{W.Shr32{},W.End{}}},
     W.Run{ls,W.Push{W.Full32{x},W.EmptyStack{}},st},m) ==
   W.Run{ls,W.Push{W.Full32{x},W.EmptyStack{}},st} : W.Flow}:
  {==}

def extended(+x: Nat,+caller: W.Locals,ls: W.Locals,+st: W.State) ->
  {W.resume(W.Run{ls,W.Push{W.Extended{x},W.EmptyStack{}},st},caller) ==
   W.Run{caller,W.Push{W.Long{x},W.EmptyStack{}},st} : W.Flow}:
  {==}

# The parent invokes the child on its second visit. Both must reach
# the third loop test. The child writes through the same address.
# After return the parent's key is added to the reloaded value.
def leaf() -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Const64{7n},W.Step{W.Store64{},W.End{}}}}

def call(idx: W.Immediate,arity: Nat,key: Nat) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Const64{key},
    W.Call{idx,arity,W.End{},W.Step{W.Drop{},W.End{}}}}}

def visit(idx: W.Immediate,arity: Nat,key: Nat) -> W.Code:
  W.Step{W.Get{1n},W.Step{W.Const64{0n},W.Step{W.Eq64{},
    W.IfElse{leaf(),call(idx,arity,key),W.End{}}}}}

def ops(idx: W.Immediate,arity: Nat,key: Nat,exit: Nat) -> W.Code:
  W.Step{W.Get{2n},W.Step{W.Const64{2n},W.Step{W.Eq64{},W.Step{W.BrIf{exit},
  W.Step{W.Get{2n},W.Step{W.Const64{1n},W.Step{W.Add64{},W.Step{W.Tee{2n},
  W.Step{W.Const64{2n},W.Step{W.Eq64{},
  W.IfVoid{visit(idx,arity,key),W.Step{W.Br{0n},W.End{}}}}}}}}}}}}}

def program(idx: W.Immediate,arity: Nat,key: Nat,exit: Nat) -> W.Code:
  W.Step{W.Const64{0n},W.Step{W.Set{2n},
    W.Block{W.Loop{ops(idx,arity,key,exit),W.End{}},
      W.Step{W.Get{0n},W.Step{W.Load64{},W.Step{W.Get{1n},W.Step{W.Add64{},W.End{}}}}}}}}

def target() -> W.Immediate:
  W.Groups{3n,2n}

def init() -> W.Locals:
  row : W.Slot = W.Existing{0n,W.RowData{8n,W.Column{0n,0n,W.Word{},W.Unknown{}}},0n}
  W.SetAt{1n,W.Long{1n},W.SetAt{0n,row,W.BaseLocals{}}}

def run(code: W.Code,+rows: List<&2,List<&2,Nat>>,xs: List<&2,List<&2,Nat>>) -> S.Value:
  W.recursive(code,init(),0n,target(),rows,5n,S.put(5n,S.table(rows),S.blank()),xs)

def outcome(code: W.Code) -> S.Value:
  run(code,[[2n]],[[],[]])

def nested() ->
  {outcome(program(target(),2n,0n,1n)) ==
    S.apply(~S.pair,S.word(8n),S.put(5n,S.table([[7n]]),S.blank())) : S.Value}:
  {==}

def wrong_target() -> {outcome(program(W.Groups{3n,1n},2n,0n,1n)) == S.Fault{} : S.Value}: {==}
def wrong_arity() -> {outcome(program(target(),1n,0n,1n)) == S.Fault{} : S.Value}: {==}
def wrong_depth() -> {outcome(program(target(),2n,0n,0n)) == S.Fault{} : S.Value}: {==}
def cycle() -> {outcome(program(target(),2n,1n,1n)) == S.Fault{} : S.Value}: {==}
def short() -> {run(program(target(),2n,0n,1n),[[2n]],[[]]) == S.Fault{} : S.Value}: {==}

def empty() ->
  {run(W.Block{W.Loop{W.Step{W.True32{},W.Step{W.BrIf{1n},W.Step{W.Br{0n},W.End{}}}},W.End{}},
    W.Step{W.Const64{0n},W.End{}}},[],[]) ==
    S.apply(~S.pair,S.word(0n),S.put(5n,S.table([]),S.blank())) : S.Value}:
  {==}

def nested_backedge() ->
  {W.single_edge(W.Block{W.Step{W.Br{1n},W.End{}},W.Step{W.Br{0n},W.End{}}},0n) == False{} : Bool}:
  {==}
