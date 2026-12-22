import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Positive.bend as P
import ./Bounds.bend as B
import ./Residue.bend as R
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./Allocation.bend as A
import ./Target.bend as T

# Split the actual quote immediately before the first row displacement add.
def split() ->
  {J.emit(J.prefix(T.prefix()),J.emit(J.prefix(T.prepare()),
     W.Step{W.Add32{},T.after()})) == T.code() : W.Code}:
  {==}

def ready(ls: W.Locals, +m: Nat) -> W.Flow:
  F.path(W.limited_in(T.prepare(),A.allocate(ls,m,10n,W.allowance(T.code())),m,10n,3120n))

def saved(ls: W.Locals) -> W.Locals:
  W.SetAt{23n,W.Frame{0n},W.SetAt{22n,W.Saved{},W.SetAt{22n,W.Frame{3120n},W.SetAt{21n,W.Frame{0n},ls}}}}

def live() -> W.State:
  W.Copying{W.Saved{},3120n,W.Unknown{}}

def operands(ls: W.Locals) -> W.Flow:
  W.Run{saved(ls),W.Push{W.Large{520n},W.Push{W.Frame{0n},W.EmptyStack{}}},live()}

def reached(+ls: W.Locals, +m: Nat) ->
  {ready(ls,m) == operands(ls) : W.Flow}:
  %Equal.sym(W.Flow,A.allocate(ls,m,10n,W.allowance(T.code())),
    W.Run{W.SetAt{22n,W.Frame{3120n},W.SetAt{21n,W.Frame{0n},ls}},W.EmptyStack{},live()},
    A.admitted(ls,m,10n)) : {F.path(W.limited_in(T.prepare(),_,m,10n,3120n)) == operands(ls) : W.Flow}
  {==}

# This relation only tests a proposed relative address. It constructs no
# transition and cannot turn an ordinary word into a frame pointer.
def row(f: W.Flow, candidate: W.Slot) -> Bool:
  match f candidate:
    case W.Run{_,W.Push{W.Large{d},W.Push{W.Frame{0n},W.EmptyStack{}}},
               W.Copying{W.Saved{},+top,W.Unknown{}}} W.Frame{+off}:
      +width = Nat.mul(65n,8n)
      Bool.and(Nat.is_eq(top,3120n),Bool.and(Nat.is_eq(d,off),
        Bool.and(Nat.is_eq(off,width),W.room(off,width,top))))
    case _ _: False{}

def relative(+ls: W.Locals,+m: Nat) ->
  {row(ready(ls,m),W.Frame{520n}) == True{} : Bool}:
  %Equal.sym(W.Flow,ready(ls,m),operands(ls),reached(ls,m)) :
    {row(_,W.Frame{520n}) == True{} : Bool}
  {==}

# Ordinary unsigned i32 arithmetic, separately from typed frame execution.
# A reserved region ends below the Wasm32 address limit. Its interior
# addresses therefore agree with mathematical addition for every base.
def absolute(+base: Nat,+d: Nat,+limit: Nat,
             inside: Z.Below(d,1n+limit),fits: Z.Below(Nat.add(base,limit),Z.weight(32n))) ->
  {S.sum(32n,base,d) == Nat.add(base,d) : Nat}:
  P.residue(32n,base,d,P.factor(base,d,limit,Z.weight(32n),inside,fits))

def correspondence(+base: Nat,+ls: W.Locals,+m: Nat,
    fits: Z.Below(Nat.add(base,3120n),Z.weight(32n))) ->
  {row(ready(ls,m),W.Frame{520n}) == True{} : Bool} &
  {W.step_with(W.Add32{},W.Push{W.Full32{W.number(W.Groups{8n,4n})},
     W.Push{W.Full32{base},W.EmptyStack{}}},saved(ls),live(),m,3120n) ==
   W.Run{saved(ls),W.Push{W.Full32{Nat.add(base,520n)},W.EmptyStack{}},live()} : W.Flow}:
  (relative(ls,m),
    %absolute(base,520n,3120n,Unit{},fits) :
      {W.Run{saved(ls),W.Push{W.Full32{S.sum(32n,base,520n)},W.EmptyStack{}},live()} ==
       W.Run{saved(ls),W.Push{W.Full32{_},W.EmptyStack{}},live()} : W.Flow}
    {==})

# Offset 512 is aligned and in bounds but still addresses the preceding row.
def prior_fits() -> {W.room(512n,520n,3120n) == True{} : Bool}: {==}
def prior(ls: W.Locals) ->
  {row(W.Run{ls,W.Push{W.Large{512n},W.Push{W.Frame{0n},W.EmptyStack{}}},live()},
       W.Frame{512n}) == False{} : Bool}: {==}

def past() -> {W.room(3120n,8n,3120n) == False{} : Bool}: {==}
def crosses() -> {W.room(2608n,520n,3120n) == False{} : Bool}: {==}
def unaligned() -> {W.room(521n,520n,3120n) == False{} : Bool}: {==}
def scalar(ls: W.Locals) ->
  {row(W.Run{ls,W.Push{W.Large{520n},W.Push{W.Full32{0n},W.EmptyStack{}}},live()},
       W.Frame{520n}) == False{} : Bool}: {==}
def wrong_local(ls: W.Locals) ->
  {row(W.Run{saved(ls),W.Push{W.Large{520n},W.Push{W.get(saved(ls),22n),W.EmptyStack{}}},live()},
       W.Frame{520n}) == False{} : Bool}: {==}
def displaced(ls: W.Locals) ->
  {row(W.Run{ls,W.Push{W.Large{520n},W.Push{W.Frame{8n},W.EmptyStack{}}},live()},
       W.Frame{520n}) == False{} : Bool}: {==}

# Any unsigned carry at the selected add contradicts the reservation.
def wrapping(+base: Nat, fits: Z.Below(Nat.add(base,3120n),Z.weight(32n)),
    carry: {Nat.is_lt(Nat.add(base,520n),Z.weight(32n)) == False{} : Bool}) -> Empty:
  +address = Nat.add(base,520n)
  +bound = Z.weight(32n)
  %carry : B.Truth(_)
  %Equal.sym(Bool,Nat.is_lt(address,bound),True{},
    R.smaller(address,bound,P.factor(base,520n,3120n,bound,Unit{},fits))) : B.Truth(_)
  Unit{}
