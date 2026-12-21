import Base
import ./Bounds.bend as B
import ./CodeSplit.bend as A
import ./DecimalInitializer.bend as I
import ./DecimalMachine.bend as M
import ./Wasm.bend as W

# Project get 9, width 1, the linked resolver, get 10 and store8.
# This lemma assumes the live address and byte at each store. It
# proves neither the address calculation nor the enclosing backedge.
def code() -> W.Code:
  M.part(A.block(0n,A.block(26n,M.writer())),12n,5n)

def inputs(i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{10n,W.Flag{False{}},W.SetAt{9n,W.Frame{20n+i},ls}}

def write(i: Nat,ls: W.Locals,mem: W.Locals) -> W.Flow:
  W.limited(code(),W.Run{inputs(i,ls),W.EmptyStack{},I.state(mem)},0n,0n)

def update(i: Nat,mem: W.Locals) -> W.Locals:
  W.SetAt{20n+i,W.Small{0n},mem}

def saved(+i: Nat,ls: W.Locals,mem: W.Locals,ok: Bool) -> W.Flow:
  W.Fork{True{},W.Fork{ok,W.Run{inputs(i,ls),W.EmptyStack{},I.state(update(i,mem))},
    W.Trap{}},W.Trap{}}

def store(+i: Nat,+k: Nat,+ls: W.Locals,+mem: W.Locals,fit: {Nat.add(1n+i,k) == 20n : Nat}) ->
  {write(i,ls,mem) == saved(i,ls,mem,True{}) : W.Flow}:
  %I.inside(i,k,fit) : {write(i,ls,mem) == saved(i,ls,mem,_) : W.Flow}
  {==}

def outside(+ls: W.Locals,+mem: W.Locals) ->
  {write(20n,ls,mem) == saved(20n,ls,mem,False{}) : W.Flow}:
  {==}

# A conjunction of individual store equalities. Each next premise
# inherits the exact previous memory and the local assignment history.
def Stores(k: Nat,+i: Nat,+ls: W.Locals,+mem: W.Locals,final: W.Locals) -> Type:
  match k:
    case 0n: {i == 20n : Nat} & {mem == final : W.Locals}
    case 1n+n:
      {write(i,ls,mem) == saved(i,ls,mem,True{}) : W.Flow} &
      Stores(n,1n+i,inputs(i,ls),update(i,mem),final)

def chain(+k: Nat,+i: Nat,+ls: W.Locals,+mem: W.Locals,+fit: {Nat.add(i,k) == 20n : Nat}) ->
  Stores(k,i,ls,mem,W.put_bytes(W.zeros(k),20n+i,mem)):
  match k:
    case 0n:
      (%B.right_zero(i) : {_ == 20n : Nat}
        fit,{==})
    case 1n++n:
      +next : {Nat.add(1n+i,n) == 20n : Nat} =
        %B.right_succ(i,n) : {_ == 20n : Nat}
        fit
      (store(i,n,ls,mem,next),chain(n,1n+i,inputs(i,ls),update(i,mem),next))

# The last memory is the exact input assumed by DecimalInitializer.copy.
def all() -> Stores(20n,0n,I.ready(),I.filled(),I.repeated()):
  chain(20n,0n,I.ready(),I.filled(),{==})
