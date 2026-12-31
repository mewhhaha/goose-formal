import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as F
import ./Target.bend as T

# Each backtick is emitted by a separate byte push. The two
# publications use different temporaries, around the call to token_text.
def split() ->
  {J.emit(J.prefix(T.type_test()),
    W.Block{W.Block{T.literal(),W.Block{J.emit(J.prefix(T.identifier()),
      J.emit(J.prefix(T.tick_left()),J.emit(J.prefix(T.ident_text()),
        J.emit(J.prefix(T.tick_right()),T.labelled())))),W.End{}}},W.End{}}) == T.label() : W.Code}:
  {==}

def header(xs: List<&2,Nat>) -> W.Slot:
  W.Output{0n,xs,1n,W.Unknown{}}

def start(+xs: List<&2,Nat>,ls: W.Locals) -> W.Flow:
  +out = header(xs)
  W.Run{W.SetAt{15n,out,ls},W.EmptyStack{},W.initial(out)}

def written(xs: List<&2,Nat>) -> W.State:
  W.Writing{W.Saved{},xs,[96n],1n,1n,1n,W.Area{0n,W.BaseLocals{},W.Unknown{}}}

def locals(+j: Nat,+xs: List<&2,Nat>,ls: W.Locals) -> W.Locals:
  +out = header(xs)
  +base : W.Locals = W.SetAt{23n,out,W.SetAt{15n,out,ls}}
  +len : W.Locals = W.SetAt{1n+j,W.Used{1n,1n},W.SetAt{j,W.Small{96n},base}}
  +at : W.Locals = W.SetAt{2n+j,W.Pool{},W.SetAt{10n,W.Long{1n},len}}
  W.SetAt{4n+j,W.Frontier{1n,1n},W.SetAt{3n+j,W.Frontier{0n,1n},at}}

def push(code: W.Code,xs: List<&2,Nat>,ls: W.Locals,m: Nat) -> W.Flow:
  F.path(W.exec(code,start(xs,ls),m))

def left(+xs: List<&2,Nat>,+ls: W.Locals,+m: Nat) ->
  {push(T.tick_left(),xs,ls,m) == W.Run{locals(25n,xs,ls),W.EmptyStack{},written(xs)} : W.Flow}:
  {==}

def right(+xs: List<&2,Nat>,+ls: W.Locals,+m: Nat) ->
  {push(T.tick_right(),xs,ls,m) == W.Run{locals(24n,xs,ls),W.EmptyStack{},written(xs)} : W.Flow}:
  {==}

# There is one writable 24-byte header at frame offset zero and a
# separate free byte in its channel. Reinterpret that one header as
# Output while the push runs, retaining its prefix and the rest of the
# saved frame. A stale cursor or length cannot re-enter the text path.
def commit(f: W.Flow,version: Nat,base: W.State) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},W.Writing{W.Saved{},xs,b <> Nil{},1n,1n,1n,W.Area{0n,W.BaseLocals{},W.Unknown{}}}}:
      W.Run{W.SetAt{15n,W.Frame{0n},ls},W.EmptyStack{},W.text_state(S.Good{S.Buffer{Nil{},S.append(xs,b)}},1n+version,base)}
    case _: W.Trap{}

def send(home: W.Slot,code: W.Code,ls: W.Locals,xs: List<&2,Nat>,version: Nat,base: W.State,m: Nat) -> W.Flow:
  match home:
    case W.Frame{0n}: commit(push(code,xs,ls,m),version,base)
    case _: W.Trap{}

def execute(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  match f:
    case W.Run{+ls,W.EmptyStack{},W.Stores{W.Revising{W.Listed{W.TextOpen{S.Good{S.Buffer{Nil{},xs}}}},Nil{},v,W.Frame{0n}},base}}:
      send(W.get(ls,15n),code,ls,xs,v,base,m)
    case _: W.Trap{}

def entry(ls: W.Locals,xs: List<&2,Nat>,version: Nat,base: W.State) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.text_state(S.Good{S.Buffer{Nil{},xs}},version,base)}

def finish(j: Nat,+xs: List<&2,Nat>,ls: W.Locals,version: Nat,base: W.State) -> W.Flow:
  entry(W.SetAt{15n,W.Frame{0n},locals(j,xs,ls)},S.append(xs,96n),1n+version,base)

def opening(+xs: List<&2,Nat>,+ls: W.Locals,+version: Nat,+base: W.State,+m: Nat,
            home: {W.get(ls,15n) == W.Frame{0n} : W.Slot}) ->
  {execute(T.tick_left(),entry(ls,xs,version,base),m) == finish(25n,xs,ls,version,base) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,15n),W.Frame{0n},home) :
    {send(_,T.tick_left(),ls,xs,version,base,m) == finish(25n,xs,ls,version,base) : W.Flow}
  %Equal.sym(W.Flow,push(T.tick_left(),xs,ls,m),W.Run{locals(25n,xs,ls),W.EmptyStack{},written(xs)},left(xs,ls,m)) :
    {commit(_,version,base) == finish(25n,xs,ls,version,base) : W.Flow}
  {==}

def closing(+xs: List<&2,Nat>,+ls: W.Locals,+version: Nat,+base: W.State,+m: Nat,
            home: {W.get(ls,15n) == W.Frame{0n} : W.Slot}) ->
  {execute(T.tick_right(),entry(ls,xs,version,base),m) == finish(24n,xs,ls,version,base) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,15n),W.Frame{0n},home) :
    {send(_,T.tick_right(),ls,xs,version,base,m) == finish(24n,xs,ls,version,base) : W.Flow}
  %Equal.sym(W.Flow,push(T.tick_right(),xs,ls,m),W.Run{locals(24n,xs,ls),W.EmptyStack{},written(xs)},right(xs,ls,m)) :
    {commit(_,version,base) == finish(24n,xs,ls,version,base) : W.Flow}
  {==}
