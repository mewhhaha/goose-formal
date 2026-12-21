import Base
import ./Bounds.bend as Bound
import ./Loop.bend as Iter
import ./CodeSplit.bend as A
import ./DecimalLoop.bend as L
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# Structured slices of the exact linked quote. These are local machine
# facts, not an execution theorem about the writer's calls or its append.
def writer() -> W.Code:
  A.block(22n,T.code())

def early() -> W.Code:
  A.block(0n,writer())

def body() -> W.Code:
  A.block(0n,A.block(39n,writer()))

def part(c: W.Code,i: Nat,n: Nat) -> W.Code:
  A.take(n,A.after(i,c),W.End{})

def frame() ->
  {A.take(4n,T.code(),W.End{}) ==
   W.Step{W.ReadFrame{},W.Step{W.Tee{2n},W.Step{W.Small32{40n},W.Step{W.Add32{},W.End{}}}}} : W.Code}:
  {==}

def entry(+x: Nat,+ls: W.Locals,+st: W.State,m: Nat,k: Nat) ->
  {W.limited(A.take(4n,early(),W.End{}),W.Run{W.SetAt{1n,W.Long{x},ls},W.EmptyStack{},st},m,k) ==
   W.Fork{Nat.is_ge(x,10n),W.Jump{0n,W.SetAt{1n,W.Long{x},ls},st},
     W.Run{W.SetAt{1n,W.Long{x},ls},W.EmptyStack{},st}} : W.Flow}:
  {==}

# After the single push, br 1 leaves both blocks. A jump skips the
# entire scratch/append continuation, retaining the state after the push.
def pushed(ls: W.Locals,at: Nat,room: Nat,st: W.State) -> W.Flow:
  W.Run{W.SetAt{8n,W.Frontier{at,room},ls},W.EmptyStack{},st}

def exit(+ls: W.Locals,+at: Nat,+room: Nat,+st: W.State,+m: Nat,+k: Nat) ->
  {W.leave(W.limited(A.after(1n,writer()),W.leave(W.limited(A.after(69n,early()),
     pushed(ls,at,room,st),m,k)),m,k)) == pushed(ls,at,room,st) : W.Flow}:
  {==}

def start(+x: Nat,+ls: W.Locals,+st: W.State,m: Nat,k: Nat) ->
  {W.limited(part(writer(),35n,4n),W.Run{W.SetAt{1n,W.Long{x},ls},W.EmptyStack{},st},m,k) ==
   W.Run{W.SetAt{12n,W.Long{x},W.SetAt{11n,W.Long{20n},W.SetAt{1n,W.Long{x},ls}}},W.EmptyStack{},st} : W.Flow}:
  {==}

def test(+x: Nat,+ls: W.Locals,+st: W.State,m: Nat,k: Nat) ->
  {W.limited(part(body(),0n,4n),W.Run{W.SetAt{12n,W.Long{x},ls},W.EmptyStack{},st},m,k) ==
   W.Fork{Nat.is_le(x,0n),W.Jump{1n,W.SetAt{12n,W.Long{x},ls},st},
     W.Run{W.SetAt{12n,W.Long{x},ls},W.EmptyStack{},st}} : W.Flow}:
  {==}

def position(+j: Nat,+ls: W.Locals,+st: W.State,+m: Nat,+k: Nat) ->
  {W.limited(part(body(),4n,4n),W.Run{W.SetAt{11n,W.Long{1n+j},ls},W.EmptyStack{},st},m,k) ==
   W.Run{W.SetAt{11n,W.Long{j},W.SetAt{11n,W.Long{1n+j},ls}},W.EmptyStack{},st} : W.Flow}:
  match j:
    case 0n: {==}
    case 1n+i: {==}

def quotient(+x: Nat,+ls: W.Locals,+st: W.State,m: Nat,k: Nat) ->
  {W.limited(A.after(35n,body()),W.Run{W.SetAt{12n,W.Long{x},ls},W.EmptyStack{},st},m,k) ==
   W.Fork{False{},W.Trap{},W.Jump{0n,W.SetAt{12n,W.Long{Nat.div(x,10n)},W.SetAt{12n,W.Long{x},ls}},st}} : W.Flow}:
  {==}

# Local zero has writer type, so add64 uses unsigned word arithmetic.
def locals(i: Nat,x: Nat,h: Nat,xs: List<&2,Nat>,room: Nat,image: W.Slot,ls: W.Locals) -> W.Locals:
  W.SetAt{i,W.Long{x},W.SetAt{0n,W.Output{h,xs,room,image},ls}}

def put(v: S.Value,ls: W.Locals,st: W.State) -> W.Flow:
  match v:
    case S.Good{S.Word{b}}: W.Run{W.SetAt{5n,W.Small{b},ls},W.EmptyStack{},st}
    case _: W.Trap{}

def remainder(+x: Nat,+h: Nat,+xs: List<&2,Nat>,+room: Nat,+image: W.Slot,
              +ls: W.Locals,+st: W.State,m: Nat,k: Nat) ->
  {W.limited(part(body(),21n,9n),W.Run{locals(12n,x,h,xs,room,image,ls),W.EmptyStack{},st},m,k) ==
   W.Fork{False{},W.Trap{},put(L.digit(True{},Nat.mod(x,10n)),locals(12n,x,h,xs,room,image,ls),st)} : W.Flow}:
  {==}

def single(+x: Nat,+h: Nat,+xs: List<&2,Nat>,+room: Nat,+image: W.Slot,
           +ls: W.Locals,+st: W.State,m: Nat,k: Nat) ->
  {W.limited(part(early(),8n,7n),W.Run{locals(1n,x,h,xs,room,image,ls),W.EmptyStack{},st},m,k) ==
   put(L.digit(True{},x),locals(1n,x,h,xs,room,image,ls),st) : W.Flow}:
  {==}

# The pre-write invariant gives (1 + j) + count(suffix) = 20.
# The actual guard tests j >= 20 after decrementing local 11.
def index(+j: Nat,+n: Nat,length: {Nat.add(1n+j,n) == 20n : Nat}) ->
  {Nat.is_ge(j,20n) == False{} : Bool}:
  %length : {Nat.is_ge(j,_) == False{} : Bool}
  %Bound.right_succ(j,n) : {Nat.is_ge(j,_) == False{} : Bool}
  Iter.before_end(j,n)

def bounds(+j: Nat,+zs: List<&2,Nat>,+ls: W.Locals,+st: W.State,+m: Nat,+k: Nat,
           length: {Nat.add(1n+j,S.count(zs)) == 20n : Nat}) ->
  {W.limited(part(body(),12n,4n),W.Run{W.SetAt{11n,W.Long{j},ls},W.EmptyStack{},st},m,k) ==
   W.Fork{False{},W.Trap{},W.Run{W.SetAt{11n,W.Long{j},ls},W.EmptyStack{},st}} : W.Flow}:
  %index(j,S.count(zs),length) :
    {W.limited(part(body(),12n,4n),W.Run{W.SetAt{11n,W.Long{j},ls},W.EmptyStack{},st},m,k) ==
     W.Fork{_,W.Trap{},W.Run{W.SetAt{11n,W.Long{j},ls},W.EmptyStack{},st}} : W.Flow}
  {==}
