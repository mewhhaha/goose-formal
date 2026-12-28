import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./TextCopy.bend as C
import ./Target.bend as T
import ./Record.bend as R
import ./Write.bend as O
import ./Visit.bend as V
import ./Position.bend as P

# Split both sides of the actual call. The length check after the
# append belongs to init, not to the skipped block.
def split() ->
  {J.emit(J.prefix(T.alloc()),W.Block{J.emit(J.prefix(T.init()),
    W.Block{J.emit(J.prefix(T.guard()),T.notes()),
      J.emit(J.prefix(T.args()),W.Call{T.target(),7n,T.record_body(),T.drop_channel()})}),T.restore()}) == T.direct() : W.Code}:
  {==}

def frames() ->
  {W.allowance(T.direct()) == 72n : Nat} &
  {W.allowance(T.record_body()) == 128n : Nat}:
  ({==},{==})

# The depth and diagnostic table are additional cells of this very
# program. The copy is passed from a fresh address, not the incoming q.
def site(+s: V.Site,+d: Nat) -> V.Site:
  cells : W.Slot = W.Cell{221n,W.Long{d},W.Cell{52n,V.table(s),V.others(s)}}
  V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    cells,V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),V.message(s),1n}

# The same header and array operations as the report rule. The header
# occupies bytes 0..24 of a larger frame here.
def step(i: W.Instr,s: W.Stack,ls: W.Locals,st: W.State,m: Nat,budget: Nat) -> W.Flow:
  match st:
    case W.Stores{W.Revising{W.Listed{W.ListSetUp{0n}},Nil{},0n,W.Frame{0n}},W.Copying{W.Saved{},72n,W.Unknown{}}}:
      W.work_step(i,s,ls,W.ListSetUp{0n},Nil{},0n,W.Frame{0n},W.Copying{W.Saved{},72n,W.Unknown{}},m,budget)
    case state: W.text_step(i,s,ls,state,m,budget)

def ran(+code: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  F.path(W.dispatch(~step,~W.text_loop,~W.text_call,code,f,m,10n,10n,72n))

def base() -> W.State:
  W.Copying{W.Saved{},72n,W.Unknown{}}

def before(st: W.State) -> W.State:
  W.work_state(W.ListBefore{},Nil{},0n,W.Unknown{},st)

def frame(ls: W.Locals) -> W.Locals:
  W.SetAt{17n,W.Frame{40n},W.SetAt{16n,W.Frame{24n},W.SetAt{15n,W.Frame{0n},W.SetAt{14n,W.Listed{W.ListChannels{}},
    W.SetAt{14n,W.Frame{72n},W.SetAt{13n,W.Frame{0n},ls}}}}}}

def allocated(+ls: W.Locals,+m: Nat) ->
  {ran(T.alloc(),W.Run{ls,W.EmptyStack{},before(W.Plain{W.Saved{}})},m) ==
   W.Run{frame(ls),W.EmptyStack{},before(base())} : W.Flow}:
  {==}

def view(+q: Nat,+xs: List<&2,Nat>) -> W.Slot:
  W.Packed{q,S.count(xs),xs}

def opened(ls: W.Locals) -> W.Locals:
  W.SetAt{19n,W.Frame{0n},W.SetAt{20n,W.Listed{W.ListInitial{}},W.SetAt{21n,W.Listed{W.ListStart{}},
    W.SetAt{6n,W.Unknown{},W.SetAt{22n,W.Unknown{},W.SetAt{20n,W.Frame{0n},W.SetAt{19n,W.Frame{0n},
    W.SetAt{18n,W.Listed{W.ListChannels{}},frame(ls)}}}}}}}}

def ready(+q: Nat,+xs: List<&2,Nat>,ls: W.Locals) -> W.Locals:
  W.SetAt{22n,W.Unknown{},W.SetAt{23n,W.Unknown{},W.SetAt{24n,W.Unknown{},W.SetAt{7n,W.Unknown{},
    W.SetAt{20n,W.Unknown{},W.SetAt{21n,W.Unknown{},W.SetAt{6n,view(q,xs),opened(W.SetAt{4n,view(q,xs),ls})}}}}}}}

def stored(xs: List<&2,Nat>) -> W.State:
  W.text_state(S.Good{S.Buffer{Nil{},xs}},1n,base())

def fragment(+xs: List<&2,Nat>) ->
  {S.take_bytes(S.count(xs),xs) == xs : List<&2,Nat>}:
  match xs:
    case Nil{}: {==}
    case +x <> +rest:
      %Equal.sym(List<&2,Nat>,S.take_bytes(S.count(rest),rest),rest,fragment(rest)) : {x <> _ == x <> rest : List<&2,Nat>}
      {==}

def appended(+q: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+m: Nat) ->
  {ran(T.init(),W.Run{frame(W.SetAt{4n,view(q,xs),ls}),W.EmptyStack{},before(base())},m) ==
    W.Run{ready(q,xs,ls),W.EmptyStack{},W.text_state(S.apply(~S.splice,S.buffer(Nil{}),S.part(S.view(xs))),1n,base())} : W.Flow}:
  {==}

def input(+s: V.Site,+d: Nat) -> W.Locals:
  W.SetAt{3n,W.Long{V.end(s)},W.SetAt{2n,W.Long{V.start(s)},W.SetAt{1n,W.Long{V.source(s)},
    W.SetAt{0n,V.program(site(s,d)),W.BaseLocals{}}}}}

def prepared(+s: V.Site,+d: Nat,+q: Nat) -> W.Locals:
  ready(q,V.message(s),input(s,d))

def copied(+q: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+m: Nat) ->
  {ran(T.init(),W.Run{frame(W.SetAt{4n,view(q,xs),ls}),W.EmptyStack{},before(base())},m) ==
   W.Run{ready(q,xs,ls),W.EmptyStack{},stored(xs)} : W.Flow}:
  %fragment(xs) : {ran(T.init(),W.Run{frame(W.SetAt{4n,view(q,xs),ls}),W.EmptyStack{},before(base())},m) ==
    W.Run{ready(q,xs,ls),W.EmptyStack{},stored(_)} : W.Flow}
  %C.whole(xs) : {ran(T.init(),W.Run{frame(W.SetAt{4n,view(q,xs),ls}),W.EmptyStack{},before(base())},m) ==
    W.Run{ready(q,xs,ls),W.EmptyStack{},W.text_state(S.apply(~S.splice,S.buffer(Nil{}),_),1n,base())} : W.Flow}
  appended(q,xs,ls,m)

def pending(+s: V.Site,+d: Nat,+q: Nat) -> W.Flow:
  W.Run{prepared(s,d,q),W.EmptyStack{},stored(V.message(s))}

def skipped(+s: V.Site,+d: Nat,+q: Nat) -> W.Flow:
  W.Jump{0n,prepared(s,d,q),stored(V.message(s))}

def tested(+s: V.Site,+d: Nat,+q: Nat,+m: Nat) ->
  {ran(T.guard(),pending(s,d,q),m) ==
    Bool.pick(W.Flow,Cmp.is_le(Z.compare(d,0n)),skipped(s,d,q),pending(s,d,q)) : W.Flow}:
  {==}

def stack(+s: V.Site,+d: Nat) -> W.Stack:
  W.Push{W.Long{1n},W.Push{W.Listed{W.TextView{1n}},W.Push{W.Long{V.end(s)},W.Push{W.Long{V.start(s)},
    W.Push{W.Long{V.source(s)},W.Push{V.table(s),W.Push{V.program(site(s,d)),W.EmptyStack{}}}}}}}}

def at_call(+s: V.Site,+d: Nat,+q: Nat) -> W.Locals:
  W.SetAt{15n,W.Frame{0n},prepared(s,d,q)}

def sent(+s: V.Site,+d: Nat,+q: Nat) -> W.Flow:
  W.Run{at_call(s,d,q),stack(s,d),stored(V.message(s))}

def operands(+s: V.Site,+d: Nat,+q: Nat,+m: Nat) ->
  {ran(T.args(),pending(s,d,q),m) == sent(s,d,q) : W.Flow}:
  {==}

# A fallthrough is the entry into note construction. This rule
# continues only after a branch to the end of that block.
def follow(f: W.Flow,+m: Nat) -> W.Flow:
  match f:
    case W.Jump{0n,ls,st}: ran(T.args(),W.Run{ls,W.EmptyStack{},st},m)
    case _: W.Trap{}

def start(+s: V.Site,+d: Nat,+q: Nat) -> W.Locals:
  W.SetAt{4n,view(q,V.message(s)),input(s,d)}

def guard(ls: W.Locals,+m: Nat) -> W.Flow:
  initial : W.Flow = W.Run{ls,W.EmptyStack{},before(W.Plain{W.Saved{}})}
  ran(T.guard(),ran(T.init(),ran(T.alloc(),initial,m),m),m)

def guarded(+s: V.Site,+d: Nat,+q: Nat,+m: Nat) -> W.Flow:
  guard(start(s,d,q),m)

def inspected(+s: V.Site,+d: Nat,+q: Nat,+m: Nat) ->
  {guarded(s,d,q,m) == Bool.pick(W.Flow,Cmp.is_le(Z.compare(d,0n)),skipped(s,d,q),pending(s,d,q)) : W.Flow}:
  +ls = start(s,d,q)
  +initial : W.Flow = W.Run{ls,W.EmptyStack{},before(W.Plain{W.Saved{}})}
  +next : W.Flow = W.Run{frame(ls),W.EmptyStack{},before(base())}
  +chosen = Bool.pick(W.Flow,Cmp.is_le(Z.compare(d,0n)),skipped(s,d,q),pending(s,d,q))
  %Equal.sym(W.Flow,ran(T.alloc(),initial,m),next,allocated(ls,m)) :
    {ran(T.guard(),ran(T.init(),_,m),m) == chosen : W.Flow}
  %Equal.sym(W.Flow,ran(T.init(),next,m),pending(s,d,q),copied(q,V.message(s),input(s,d),m)) :
    {ran(T.guard(),_,m) == chosen : W.Flow}
  tested(s,d,q,m)

def reached(+s: V.Site,+d: Nat,+q: Nat,+m: Nat) -> W.Flow:
  follow(guarded(s,d,q,m),m)

def passed(+s: V.Site,+d: Nat,+q: Nat,+m: Nat,ok: {Cmp.is_le(Z.compare(d,0n)) == True{} : Bool}) ->
  {reached(s,d,q,m) == sent(s,d,q) : W.Flow}:
  %Equal.sym(W.Flow,guarded(s,d,q,m),
    Bool.pick(W.Flow,Cmp.is_le(Z.compare(d,0n)),skipped(s,d,q),pending(s,d,q)),inspected(s,d,q,m)) :
    {follow(_,m) == sent(s,d,q) : W.Flow}
  %Equal.sym(Bool,Cmp.is_le(Z.compare(d,0n)),True{},ok) :
    {follow(Bool.pick(W.Flow,_,skipped(s,d,q),pending(s,d,q)),m) == sent(s,d,q) : W.Flow}
  operands(s,d,q,m)

# Pop all seven operands. Only a view of the current revision can
# supply the packed message, with exactly its bytes at the fresh address.
def handoff_at(+version: Nat,f: W.Flow,+fresh: Nat) -> W.Locals:
  match f:
    case W.Run{_,W.Push{level,W.Push{W.Listed{W.TextView{seen}},W.Push{hi,W.Push{lo,W.Push{src,W.Push{table,W.Push{p,W.EmptyStack{}}}}}}}},
               W.Stores{W.Revising{W.Listed{W.TextOpen{S.Good{S.Buffer{Nil{},xs}}}},Nil{},current,W.Frame{0n}},W.Copying{W.Saved{},72n,W.Unknown{}}}}:
      args : W.Locals = W.SetAt{6n,level,W.SetAt{5n,view(fresh,xs),W.SetAt{4n,hi,W.SetAt{3n,lo,W.SetAt{2n,src,
        W.SetAt{1n,table,W.SetAt{0n,p,W.BaseLocals{}}}}}}}}
      Bool.pick(W.Locals,Bool.and(Nat.is_eq(seen,version),Nat.is_eq(current,version)),args,W.BaseLocals{})
    case _: W.BaseLocals{}

def handoff(f: W.Flow,fresh: Nat) -> W.Locals:
  handoff_at(1n,f,fresh)

def entered(+s: V.Site,+d: Nat,+q: Nat,+m: Nat,ok: {Cmp.is_le(Z.compare(d,0n)) == True{} : Bool}) ->
  {handoff(reached(s,d,q,m),V.message_at(s)) == R.inputs(site(s,d)) : W.Locals}:
  %Equal.sym(W.Flow,reached(s,d,q,m),sent(s,d,q),passed(s,d,q,m,ok)) :
    {handoff(_,V.message_at(s)) == R.inputs(site(s,d)) : W.Locals}
  {==}

# The code following a normal return restores the saved channels
# and frame. No operand of the call is read after the channel closes.
def exits() ->
  {T.drop_channel() == W.Step{W.Get{18n},W.Step{W.WriteChannels{},W.End{}}} : W.Code} &
  {T.restore() == W.Step{W.Get{14n},W.Step{W.WriteChannels{},W.Step{W.Get{13n},W.Step{W.WriteFrame{},W.End{}}}}} : W.Code}:
  ({==},{==})

def saved(+s: V.Site,+d: Nat,+q: Nat) ->
  {W.get(at_call(s,d,q),18n) == W.Listed{W.ListChannels{}} : W.Slot} &
  {W.get(at_call(s,d,q),14n) == W.Listed{W.ListChannels{}} : W.Slot} &
  {W.get(at_call(s,d,q),13n) == W.Frame{0n} : W.Slot}:
  ({==},{==},{==})

# At non-positive depth the only append to full is the original
# message. Run the linked record_diagnostic with the resulting locals.
def recorded(+s: V.Site,+d: Nat,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             +skip: {Cmp.is_le(Z.compare(d,0n)) == True{} : Bool},
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(s)))) == True{} : Bool},
             +ok: {P.valid(V.text(s),V.sources(s),V.source(s),V.start(s)) == True{} : Bool},
             +room: {Nat.is_le(S.count(V.message(s)),spare) == True{} : Bool}) ->
  {R.runs(handoff(reached(s,d,q,m),V.message_at(s)),1n+Nat.add(S.rows(V.rows(s)),y),
     Nat.add(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),x),spare,m) ==
   R.source(S.rows(V.rows(s)),V.text(s),V.messages(s),V.sources(s),V.source(s),V.start(s),V.end(s),V.message(s),1n,V.rows(s),0n) : O.Left}:
  %Equal.sym(W.Locals,handoff(reached(s,d,q,m),V.message_at(s)),R.inputs(site(s,d)),entered(s,d,q,m,skip)) :
    {R.runs(_,1n+Nat.add(S.rows(V.rows(s)),y),Nat.add(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),x),spare,m) ==
     R.source(S.rows(V.rows(s)),V.text(s),V.messages(s),V.sources(s),V.source(s),V.start(s),V.end(s),V.message(s),1n,V.rows(s),0n) : O.Left}
  R.recorded(site(s,d),x,y,spare,m,small,ok,room)
