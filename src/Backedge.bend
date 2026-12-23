import Base
import ./Finite.bend as N
import ./Wasm.bend as W

def selected(+ls: W.Locals, +i: Nat, +j: Nat, b: Bool, p: {Nat.is_eq(i,j) == b : Bool}) ->
  {Bool.pick(W.Slot,b,W.get(ls,j),W.get(ls,i)) == W.get(ls,i) : W.Slot}:
  match b:
    case True{}:
      %N.reflect(i,j,%Equal.sym(Bool,Nat.is_eq(i,j),True{},p) : N.Passed(Some{_}) Unit{}) : {W.get(ls,_) == W.get(ls,i) : W.Slot}
      {==}
    case False{}:
      {==}

def view(+ls: W.Locals, +i: Nat, +key: Nat) ->
  {W.get(W.refresh(key,ls),i) == W.get(ls,i) : W.Slot}:
  selected(ls,i,key,Nat.is_eq(i,key),{==})

def found(a: W.Code, b: W.Code) -> W.Code:
  match a:
    case W.End{}:
      b
    case c:
      c

# These projections only suggest an invariant. Definitional equality
# with the execution of the entire encoded program is required below.
def body(code: W.Code) -> W.Code:
  match code:
    case W.End{}:
      W.End{}
    case W.Step{i,tail}:
      body(tail)
    case W.Call{i,arity,callee,tail}:
      body(tail)
    case W.Block{inner,tail}:
      found(body(inner),body(tail))
    case W.Loop{inner,tail}:
      inner
    case W.IfElse{yes,no,tail}:
      body(tail)
    case W.If32{yes,no,tail}:
      body(tail)
    case W.If64{yes,no,tail}:
      body(tail)
    case W.IfVoid{yes,tail}:
      body(tail)

law prefix_preserves:
  for n: Nat
  for +ls: W.Locals
  for +i: Nat
  {W.get(W.prefix(n,ls),i) == W.get(ls,i) : W.Slot}

def prefix_preserves(n,ls,i):
  match n:
    case 0n:
      {==}
    case 1n+j:
      +j = j
      %Equal.sym(W.Slot,W.get(W.prefix(j,ls),i),W.get(ls,i),prefix_preserves(j,ls,i)) :
        {Bool.pick(W.Slot,Nat.is_eq(i,j),W.get(ls,j),_) == W.get(ls,i) : W.Slot}
      selected(ls,i,j,Nat.is_eq(i,j),{==})

# The counted-byte normalization is observationally the identity, even
# for a read above both the pointer and the limit.
law counted_preserves:
  for counter: Nat
  for +bound: Nat
  for +base: Nat
  for index: Nat
  for ops: W.Code
  for +ls: W.Locals
  for +i: Nat
  {W.get(W.resume_locals(W.Step{W.Get{counter},W.Step{W.Get{bound},W.Step{W.Ge64{},
   W.Step{W.BrIf{1n},W.Step{W.Get{base},W.Step{W.Get{index},W.Step{W.Wrap64{},ops}}}}}}},ls),i) ==
   W.get(ls,i) : W.Slot}

def counted_preserves(counter,bound,base,index,ops,ls,i):
  prefix_preserves(W.counted_prefix(bound,base),ls,i)

# A loop whose guard tests for a strictly positive signed frame
# can carry a saved alias flag across the link. All slots, including
# those beyond the refreshed prefix, retain their prior value.
law positive_preserves:
  for counter: Nat
  for ops: W.Code
  for +ls: W.Locals
  for +i: Nat
  {W.get(W.resume_locals(W.Step{W.Get{counter},W.Step{W.Const64{0n},W.Step{W.LeS64{},ops}}},ls),i) ==
   W.get(ls,i) : W.Slot}

def positive_preserves(counter,ops,ls,i):
  prefix_preserves(9n,ls,i)

law read_preserves:
  for counter: Nat
  for base: Nat
  for +ops: W.Code
  for +ls: W.Locals
  for +i: Nat
  {W.get(W.resume_locals(W.Step{W.Get{counter},W.Step{W.Const64{0n},W.Step{W.LtS64{},
    W.Step{W.BrIf{1n},W.Step{W.Get{base},ops}}}}},ls),i) == W.get(ls,i) : W.Slot}

def read_preserves(counter,base,ops,ls,i):
  prefix_preserves(W.read_prefix(ops),ls,i)

law range_preserves:
  for +i: Nat
  for +j: Nat
  for +ops: W.Code
  for +ls: W.Locals
  for +key: Nat
  {W.get(W.resume_locals(W.Step{W.Get{i},W.Step{W.Get{j},W.Step{W.GeS64{},ops}}},ls),key) ==
   W.get(ls,key) : W.Slot}

def range_preserves(i,j,ops,ls,key):
  prefix_preserves(W.folding(ops,W.counted_prefix(i,1n+j)),ls,key)

law header_preserves:
  for i: Nat
  for off: Nat
  for ops: W.Code
  for +ls: W.Locals
  for +key: Nat
  {W.get(W.resume_locals(W.Step{W.Get{i},W.Step{W.Small32{off},W.Step{W.Add32{},ops}}},ls),key) ==
   W.get(ls,key) : W.Slot}

def header_preserves(i,off,ops,ls,key):
  prefix_preserves(12n,ls,key)
