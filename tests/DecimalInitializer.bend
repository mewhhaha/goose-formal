import Base
import ./Bounds.bend as B
import ./CodeSplit.bend as A
import ./Residue.bend as R
import ./Signed.bend as Z
import ./Threshold.bend as H
import ./DecimalLoop.bend as D
import ./DecimalMachine.bend as M
import ./Goose.bend as G
import ./Repeat.bend as I
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# Repeat.data is the literal expansion of the checked source repeat.
# A fresh mutable local needs an initial prefix and no appended bytes.
def initial() ->
  {S.buffer(I.data()) == S.buffer(S.zero_rows(20n)) : S.Value} &
  {S.length(S.buffer(I.data())) == S.word(I.size()) : S.Value}:
  ({==},{==})

def stored(i: Nat,b: Nat) -> S.Value:
  G.execute(G.StoreByte{G.Name{0n},G.Pair{G.Name{1n},G.Name{2n}}},
    G.Bind{0n,S.buffer(I.data()),G.Bind{1n,S.word(i),G.Bind{2n,S.word(b),G.EmptyEnv{}}}},S.Exact{})

def split(+k: Nat,+n: Nat) ->
  {S.zero_rows(Nat.add(k,n)) == D.pad(k,S.zero_rows(n)) : List<&2,Nat>}:
  match k:
    case 0n: {==}
    case 1n++j:
      %split(j,n) : {S.zero_rows(Nat.add(1n+j,n)) == 0n <> _ : List<&2,Nat>}
      {==}

# Every in-bounds write, with the original zeros on both sides.
def indexed(+j: Nat,+n: Nat,+b: Nat,fit: {Nat.add(1n+j,n) == 20n : Nat}) ->
  {stored(j,b) == S.buffer(D.pad(j,b <> S.zero_rows(n))) : S.Value}:
  %fit : {D.write(S.buffer(S.zero_rows(_)),j,S.word(b)) == S.buffer(D.pad(j,b <> S.zero_rows(n))) : S.Value}
  %Equal.sym(List<&2,Nat>,S.zero_rows(Nat.add(1n+j,n)),D.pad(1n+j,S.zero_rows(n)),split(1n+j,n)) :
    {D.write(S.buffer(_),j,S.word(b)) == S.buffer(D.pad(j,b <> S.zero_rows(n))) : S.Value}
  D.update(j,S.zero_rows(n),b)

def edges() ->
  {stored(0n,49n) == S.buffer(49n <> S.zero_rows(19n)) : S.Value} &
  {stored(19n,55n) == S.buffer(D.pad(19n,[55n])) : S.Value} &
  {stored(20n,55n) == S.Fault{} : S.Value}:
  (indexed(0n,19n,49n,{==}),(indexed(19n,0n,55n,{==}),{==}))

# Concrete contiguous frame, with no aliases. Start after the branch
# for values below ten and before the first frame-local write.
def state(mem: W.Locals) -> W.State:
  W.Writing{W.Frame{40n},[],[],0n,0n,20n,W.Area{40n,mem,W.Unknown{}}}

def ls() -> W.Locals:
  W.SetAt{3n,W.Frame{0n},W.SetAt{2n,W.Frame{0n},W.BaseLocals{}}}

def after() -> W.Locals:
  W.SetAt{5n,W.Frame{20n},W.SetAt{4n,W.Frame{0n},ls()}}

def filled() -> W.Locals:
  W.put_bytes(I.data(),20n,W.BaseLocals{})

def fill() ->
  {W.limited(M.part(M.writer(),1n,9n),W.Run{ls(),W.EmptyStack{},state(W.BaseLocals{})},0n,0n) ==
   W.Fork{True{},W.Fork{True{},W.Run{after(),W.EmptyStack{},state(filled())},W.Trap{}},W.Trap{}} : W.Flow}:
  {==}

def ready() -> W.Locals:
  W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Flag{False{}},W.SetAt{6n,W.Offset{20n},W.SetAt{11n,W.Long{20n},after()}}}}

def setup() ->
  {W.limited(M.part(M.writer(),10n,16n),W.Run{after(),W.EmptyStack{},state(filled())},0n,0n) ==
   W.Fork{False{},W.Trap{},W.Fork{False{},W.Trap{},W.Run{ready(),W.EmptyStack{},state(filled())}}} : W.Flow}:
  {==}

# The 11-byte fill_repeat rule does not cover this 20-byte loop.
# Bind the entire counted body and resolver in order. No replacement
# call or successful loop transition is supplied.
def repeat() -> W.Code:
  W.Step{W.Get{8n},W.Step{W.Get{6n},W.Step{W.Ge32{},W.Step{W.BrIf{1n},
  W.Step{W.Get{5n},W.Step{W.Get{8n},W.Step{W.True32{},W.Step{W.Mul32{},
  W.Step{W.Add32{},W.Step{W.Set{9n},W.Step{W.Get{7n},W.Step{W.Set{10n},
  W.Step{W.Get{9n},W.Step{W.True32{},W.Call{W.Groups{125n,23n},2n,T.callee3069(),
  W.Step{W.Get{10n},W.Step{W.StoreByte{},W.Step{W.Get{8n},W.Step{W.True32{},
  W.Step{W.Add32{},W.Step{W.Set{8n},W.Step{W.Br{0n},W.End{}}}}}}}}}}}}}}}}}}}}}}}

def order() ->
  {M.part(M.writer(),26n,1n) == W.Block{W.Loop{repeat(),W.End{}},W.End{}} : W.Code}:
  {==}

# Negative control on the actual body and setup. The 11-byte special
# case misses this loop, and the fallback selects the Trap arm for
# every budget and first flow. This is a limit of the proof interpreter.
def unsupported(+m: Nat,+limit: Nat,first: W.Flow) ->
  {W.bounded(A.block(0n,A.block(26n,M.writer())),ready(),state(filled()),first,m,limit) ==
   W.Fork{False{},W.Jump{0n,W.SetAt{8n,W.Long{0n},ready()},state(filled())},W.Trap{}} : W.Flow}:
  {==}

def inside(+j: Nat,+n: Nat,fit: {Nat.add(1n+j,n) == 20n : Nat}) ->
  {Nat.is_le(Nat.add(20n+j,1n),40n) == True{} : Bool}:
  %Equal.sym(Nat,Nat.add(j,1n),1n+Nat.add(j,0n),B.right_succ(j,0n)) :
    {Nat.is_le(20n+_,40n) == True{} : Bool}
  %Equal.sym(Nat,Nat.add(j,0n),j,B.right_zero(j)) : {Nat.is_le(21n+_,40n) == True{} : Bool}
  H.le(21n+j,40n,B.offset_below(21n,j,20n,
    %fit : Z.Below(j,_)
    B.room(j,1n+j,n,R.self(j))))

# At every valid counter, the actual store with the resolved frame
# address and zero on its stack writes one byte inside the temporary.
def store() -> W.Code:
  M.part(A.block(0n,A.block(26n,M.writer())),16n,1n)

def write(+j: Nat,+mem: W.Locals,+ls: W.Locals) -> W.Flow:
  W.limited(store(),W.Run{ls,W.Push{W.Flag{False{}},W.Push{W.Frame{20n+j},W.EmptyStack{}}},
    state(mem)},0n,0n)

def turn(+j: Nat,+n: Nat,+mem: W.Locals,+ls: W.Locals,fit: {Nat.add(1n+j,n) == 20n : Nat}) ->
  {write(j,mem,ls) == W.Fork{True{},W.Run{ls,W.EmptyStack{},state(W.SetAt{20n+j,W.Small{0n},mem})},
     W.Trap{}} : W.Flow}:
  %inside(j,n,fit) :
    {write(j,mem,ls) == W.Fork{_,W.Run{ls,W.EmptyStack{},state(W.SetAt{20n+j,W.Small{0n},mem})},
      W.Trap{}} : W.Flow}
  {==}

# Isolate the two actual resolver calls and the final memory.copy.
# This takes the already-zero temporary as input, independently of
# the counted loop. Only the two base addresses are read from locals.
def repeated() -> W.Locals:
  W.put_bytes(I.data(),20n,filled())

def copied() -> W.Locals:
  W.put_bytes(I.data(),0n,repeated())

def copy() ->
  {W.limited(M.part(M.writer(),27n,8n),W.Run{after(),W.EmptyStack{},state(repeated())},0n,0n) ==
   W.Fork{True{},W.Fork{True{},W.Fork{True{},W.Run{after(),W.EmptyStack{},state(copied())},
     W.Trap{}},W.Trap{}},W.Trap{}} : W.Flow}:
  {==}

def bytes() ->
  {W.block_load(20n,W.Frame{0n},state(copied())) == W.Parcel{S.zero_rows(20n)} : W.Slot} &
  {W.block_load(20n,W.Frame{20n},state(copied())) == W.Parcel{S.zero_rows(20n)} : W.Slot} &
  {W.block_load(21n,W.Frame{20n},state(copied())) == W.Unknown{} : W.Slot}:
  ({==},({==},{==}))
