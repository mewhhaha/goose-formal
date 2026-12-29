import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./DiagnosticMessage.bend as D
import ./Visit.bend as V
import ./Record.bend as R
import ./Write.bend as O
import ./Position.bend as P

# The loop starts after the signed branch. Either continue leaves one
# block and goes back to the loop, while its ordinary exit leaves two.
def split() ->
  {J.emit(J.prefix(T.begin()),W.Block{W.Loop{
    J.emit(J.prefix(T.countdown()),J.emit(J.prefix(T.read_site()),W.Block{T.unused(),
      J.emit(J.prefix(T.read_token()),W.Block{T.same_place(),T.emit_note()})})),
    W.End{}},W.End{}}) == T.notes() : W.Code}:
  {==}

type Context is Data:
  Chain{site: V.Site,d: Nat,fh: Nat,fp: Nat,frames: List<&2,List<&2,Nat>>,th: Nat,tp: Nat,tokens: List<&2,List<&2,Nat>>}

def site(c: Context) -> V.Site:
  match c:
    case Chain{s,_,_,_,_,_,_,_}: s

def depth(c: Context) -> Nat:
  match c:
    case Chain{_,d,_,_,_,_,_,_}: d

def stacks(c: Context) -> Nat:
  match c:
    case Chain{_,_,fh,_,_,_,_,_}: fh

def data(c: Context) -> Nat:
  match c:
    case Chain{_,_,_,fp,_,_,_,_}: fp

def frames(c: Context) -> List<&2,List<&2,Nat>>:
  match c:
    case Chain{_,_,_,_,xs,_,_,_}: xs

def table(c: Context) -> Nat:
  match c:
    case Chain{_,_,_,_,_,th,_,_}: th

def base(c: Context) -> Nat:
  match c:
    case Chain{_,_,_,_,_,_,tp,_}: tp

def tokens(c: Context) -> List<&2,List<&2,Nat>>:
  match c:
    case Chain{_,_,_,_,_,_,_,xs}: xs

def frame_fields() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}}

def token_fields() -> W.Slot:
  # The caller needs end, and naming a declaration can inspect kind.
  W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},W.Column{28n,6n,W.Unsigned16{},W.Column{30n,7n,W.Byte{},W.Unknown{}}}}}

def sites(+c: Context) -> W.Slot:
  W.Rows{data(c),16n,frame_fields(),frames(c)}

def entries(+c: Context) -> W.Slot:
  W.Rows{base(c),32n,token_fields(),tokens(c)}

def stack(+c: Context) -> W.Slot:
  W.Header{stacks(c),sites(c)}

def rows(+c: Context) -> W.Slot:
  W.Header{table(c),entries(c)}

def with_fields(+c: Context,others: W.Slot) -> V.Site:
  +s = site(c)
  fields : W.Slot = W.Cell{12n,rows(c),W.Cell{217n,stack(c),others}}
  V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    fields,V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),V.message(s),1n}

def given(+c: Context) -> V.Site:
  with_fields(c,V.others(site(c)))

def program(+c: Context) -> W.Slot:
  V.program(D.site(given(c),depth(c)))

def stored(+c: Context) -> W.State:
  D.stored(V.message(site(c)))

def initial(+c: Context,+q: Nat) -> W.Locals:
  W.SetAt{20n,W.Flag{False{}},W.SetAt{19n,W.Listed{W.TextLive{}},W.SetAt{8n,W.Long{depth(c)},W.SetAt{7n,W.Limit{True{},0n},
    W.SetAt{6n,W.Long{0n},D.prepared(given(c),depth(c),q)}}}}}

def begins(+c: Context,+q: Nat,+m: Nat) ->
  {D.ran(T.begin(),D.pending(given(c),depth(c),q),m) ==
   W.Run{initial(c,q),W.EmptyStack{},stored(c)} : W.Flow}:
  {==}

# Bring the live locals to the front of the chain without changing their
# values. No older binding is needed for either row lookup.
def refresh(+ls: W.Locals) -> W.Locals:
  W.SetAt{20n,W.get(ls,20n),W.SetAt{19n,W.get(ls,19n),W.SetAt{18n,W.get(ls,18n),W.SetAt{17n,W.get(ls,17n),
  W.SetAt{16n,W.get(ls,16n),W.SetAt{15n,W.get(ls,15n),W.SetAt{14n,W.get(ls,14n),W.SetAt{13n,W.get(ls,13n),
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),W.SetAt{3n,W.get(ls,3n),
  W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,W.get(ls,0n),ls}}}}}}}}}}}}}}}

def live_at(+c: Context,+i: Nat,prev: W.Slot,shown: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{20n,W.Flag{False{}},W.SetAt{19n,W.Listed{W.TextLive{}},W.SetAt{18n,W.Listed{W.ListChannels{}},W.SetAt{17n,W.Frame{40n},
  W.SetAt{16n,W.Frame{24n},W.SetAt{15n,W.Frame{0n},W.SetAt{14n,W.Listed{W.ListChannels{}},W.SetAt{13n,W.Frame{0n},
  W.SetAt{8n,W.Long{i},W.SetAt{7n,prev,W.SetAt{6n,W.Long{shown},W.SetAt{3n,W.Long{V.end(site(c))},
  W.SetAt{2n,W.Long{V.start(site(c))},W.SetAt{1n,W.Long{V.source(site(c))},W.SetAt{0n,program(c),ls}}}}}}}}}}}}}}}

def live(c: Context,i: Nat,ls: W.Locals) -> W.Locals:
  live_at(c,i,W.Limit{True{},0n},0n,ls)

def first(+c: Context,+q: Nat) ->
  {refresh(initial(c,q)) == live(c,depth(c),initial(c,q)) : W.Locals}:
  {==}

def active(+c: Context,+i: Nat,+ls: W.Locals) -> W.Flow:
  W.Run{live(c,i,ls),W.EmptyStack{},stored(c)}

# Also check the second exit with an arbitrary count. In the proof
# below shown remains zero because every considered site continues.
def limit(+c: Context,+i: Nat,+shown: Nat,+ls: W.Locals,+m: Nat) ->
  {D.ran(T.countdown(),W.Run{W.SetAt{6n,W.Long{shown},live(c,i,ls)},W.EmptyStack{},stored(c)},m) ==
   Bool.pick(W.Flow,Cmp.is_le(Z.compare(i,0n)),W.Jump{1n,W.SetAt{6n,W.Long{shown},live(c,i,ls)},stored(c)},
     Bool.pick(W.Flow,Cmp.is_ge(Z.compare(shown,8n)),W.Jump{1n,W.SetAt{6n,W.Long{shown},live(c,i,ls)},stored(c)},
       W.Run{W.SetAt{6n,W.Long{shown},live(c,i,ls)},W.EmptyStack{},stored(c)})) : W.Flow}:
  {==}

def counted(+c: Context,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {D.ran(T.countdown(),active(c,i,ls),m) ==
   Bool.pick(W.Flow,Cmp.is_le(Z.compare(i,0n)),W.Jump{1n,live(c,i,ls),stored(c)},active(c,i,ls)) : W.Flow}:
  {==}

# A complete row copy may write the temporary at 24 or 40. The ordinary
# copy rule checks width and available frame space and discards stale
# projections. Neither destination touches the header at 0.
def transfer(s: W.Stack,ls: W.Locals,st: W.State,m: Nat,budget: Nat) -> W.Flow:
  match st:
    case W.Stores{saved,base}: W.beside(saved,W.advance_step(W.Copy{},s,ls,base,m,budget))
    case _: W.Trap{}

# The token copy writes [40,72). Keep the two words of the earlier
# site at [24,40) and nothing else from the old projection. In particular
# a failed copy cannot leave a previous token available to the tests.
def kept(node: Nat,t: Nat,row: W.Slot) -> W.Slot:
  W.Cell{24n,W.Long{node},W.Cell{32n,W.Long{t},row}}

def retain(+node: Nat,+t: Nat,f: W.Flow) -> W.Flow:
  match f:
    case W.Fork{b,x,y}: W.Fork{b,retain(node,t,x),retain(node,t,y)}
    case W.Run{ls,W.EmptyStack{},W.Stores{buffer,W.Copying{W.Saved{},72n,row}}}:
      W.Run{ls,W.EmptyStack{},W.Stores{buffer,W.Copying{W.Saved{},72n,kept(node,t,row)}}}
    case _: W.Trap{}

def second(src: W.Slot,ls: W.Locals,+st: W.State,m: Nat,budget: Nat) -> W.Flow:
  match st:
    case W.Stores{_,W.Copying{W.Saved{},72n,W.Cell{24n,W.Long{node},W.Cell{32n,W.Long{t},W.Unknown{}}}}}:
      dest : W.Stack = W.Push{W.Frame{40n},W.EmptyStack{}}
      retain(node,t,transfer(W.Push{W.Small{32n},W.Push{src,dest}},ls,st,m,budget))
    case _: W.Trap{}

def step(i: W.Instr,s: W.Stack,ls: W.Locals,st: W.State,m: Nat,budget: Nat) -> W.Flow:
  match i s:
    case W.Copy{} W.Push{W.Small{16n},W.Push{src,W.Push{W.Frame{24n},W.EmptyStack{}}}}:
      transfer(W.Push{W.Small{16n},W.Push{src,W.Push{W.Frame{24n},W.EmptyStack{}}}},ls,st,m,budget)
    case W.Copy{} W.Push{W.Small{32n},W.Push{src,W.Push{W.Frame{40n},W.EmptyStack{}}}}:
      second(src,ls,st,m,budget)
    case op stack: W.text_step(op,stack,ls,st,m,budget)

def ran(+code: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  F.path(W.dispatch(~step,~W.text_loop,~W.text_call,code,f,m,10n,10n,72n))

def saved(+c: Context,at: Nat,fields: W.Slot) -> W.State:
  W.text_state(S.Good{S.Buffer{Nil{},V.message(site(c))}},1n,W.Copying{W.Saved{},72n,W.frame_cells(at,fields)})

def copied(+c: Context,+i: Nat) -> W.State:
  saved(c,24n,W.project(frame_fields(),S.row_at(frames(c),i)))

def id(+c: Context,+i: Nat) -> Nat:
  S.cell(S.row_at(frames(c),i),1n)

def read_at(+c: Context,+i: Nat,ls: W.Locals) -> W.Locals:
  ptr = W.row_pointer(data(c),16n,frame_fields(),frames(c),i)
  W.SetAt{9n,W.Long{id(c,i)},W.SetAt{22n,ptr,W.SetAt{9n,sites(c),W.SetAt{22n,stack(c),
    W.SetAt{21n,W.Frame{24n},W.SetAt{8n,W.Long{i},ls}}}}}}

def at_site(+c: Context,+i: Nat,ls: W.Locals) -> W.Locals:
  read_at(c,i,live(c,1n+i,ls))

def loaded(+c: Context,+i: Nat,+ls: W.Locals) -> W.Flow:
  W.Run{at_site(c,i,ls),W.EmptyStack{},copied(c,i)}

def read(+c: Context,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {ran(T.read_site(),active(c,1n+i,ls),m) ==
   Bool.pick(W.Flow,Nat.is_ge(i,S.rows(frames(c))),W.Trap{},
     Bool.pick(W.Flow,Nat.is_lt(i,S.rows(frames(c))),loaded(c,i,ls),W.Trap{})) : W.Flow}:
  match i:
    case 0n: {==}
    case 1n+j: {==}

def low(+c: Context,+i: Nat) -> Bool:
  Cmp.is_lt(Z.compare(id(c,i),0n))

def high(+c: Context,+i: Nat) -> Bool:
  Cmp.is_ge(Z.compare(id(c,i),S.rows(tokens(c))))

def previous(+c: Context,+i: Nat) -> Bool:
  S.negative_equal(0n,id(c,i))

def visited(+c: Context,+i: Nat,+ls: W.Locals) -> W.Locals:
  W.SetAt{21n,rows(c),at_site(c,i,ls)}

def choice(lo: Bool,hi: Bool,prev: Bool,+c: Context,+i: Nat,+ls: W.Locals) -> W.Flow:
  +again : W.Flow = W.Jump{1n,visited(c,i,ls),copied(c,i)}
  Bool.pick(W.Flow,lo,W.Jump{1n,at_site(c,i,ls),copied(c,i)},
    Bool.pick(W.Flow,hi,again,
      Bool.pick(W.Flow,Bool.not(prev),W.Jump{0n,visited(c,i,ls),copied(c,i)},again)))

def filtered(+c: Context,+i: Nat,+ls: W.Locals) -> W.Flow:
  choice(low(c,i),high(c,i),previous(c,i),c,i,ls)

def unused(+c: Context,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {ran(T.unused(),loaded(c,i,ls),m) == filtered(c,i,ls) : W.Flow}:
  {==}

def token(+c: Context,+i: Nat) -> List<&2,Nat>:
  S.row_at(tokens(c),id(c,i))

def decl(+c: Context,+i: Nat) -> Nat:
  S.cell(S.row_at(frames(c),i),0n)

def cells(+c: Context,+i: Nat) -> W.Slot:
  W.frame_cells(40n,W.project(token_fields(),token(c,i)))

def token_saved(+c: Context,+i: Nat) -> W.State:
  W.text_state(S.Good{S.Buffer{Nil{},V.message(site(c))}},1n,
    W.Copying{W.Saved{},72n,kept(decl(c,i),id(c,i),cells(c,i))})

def token_locals(+c: Context,+i: Nat,ls: W.Locals) -> W.Locals:
  ptr = W.row_pointer(base(c),32n,token_fields(),tokens(c),id(c,i))
  W.SetAt{22n,ptr,W.SetAt{11n,W.Long{id(c,i)},W.SetAt{10n,entries(c),W.SetAt{22n,rows(c),
    W.SetAt{21n,W.Frame{40n},ls}}}}}

def at_token(+c: Context,+i: Nat,ls: W.Locals) -> W.Locals:
  token_locals(c,i,visited(c,i,ls))

def found(+c: Context,+i: Nat,+ls: W.Locals) -> W.Flow:
  W.Run{at_token(c,i,ls),W.EmptyStack{},token_saved(c,i)}

def read_token(+c: Context,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {ran(T.read_token(),W.Run{visited(c,i,ls),W.EmptyStack{},copied(c,i)},m) ==
   Bool.pick(W.Flow,Nat.is_lt(id(c,i),S.rows(tokens(c))),found(c,i,ls),W.Trap{}) : W.Flow}:
  {==}

def different_source(+c: Context,+i: Nat) -> Bool:
  Nat.is_ne(S.cell(token(c,i),6n),V.source(site(c)))

def different_start(+c: Context,+i: Nat) -> Bool:
  Nat.is_ne(B.extend(31n,32n,S.cell(token(c,i),1n)),V.start(site(c)))

def position(+c: Context,+i: Nat,+ls: W.Locals,+st: W.State) -> W.Flow:
  +emit : W.Flow = W.Jump{0n,ls,st}
  Bool.pick(W.Flow,different_source(c,i),emit,
    Bool.pick(W.Flow,different_start(c,i),emit,W.Jump{1n,ls,st}))

def checked(+c: Context,+i: Nat,+ls: W.Locals) -> W.Flow:
  position(c,i,at_token(c,i,ls),token_saved(c,i))

def same_place(+c: Context,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {ran(T.same_place(),found(c,i,ls),m) == checked(c,i,ls) : W.Flow}:
  {==}

# A continue leaves the current inner block and returns to the loop.
# No projected frame field survives it. The next visit loads a new row.
# Stop if neither guard took a continue, before any text for a note.
def back(f: W.Flow) -> W.Flow:
  match f:
    case W.Jump{1n,ls,W.Stores{buffer,W.Copying{sp,72n,_}}}:
      W.Run{refresh(ls),W.EmptyStack{},W.Stores{buffer,W.Copying{sp,72n,W.Unknown{}}}}
    case _: W.Trap{}

def place(f: W.Flow,+m: Nat) -> W.Flow:
  match f:
    case W.Jump{0n,ls,st}: ran(T.same_place(),ran(T.read_token(),W.Run{ls,W.EmptyStack{},st},m),m)
    case other: other

def inspect(f: W.Flow,+m: Nat) -> W.Flow:
  back(place(f,m))

def select(f: W.Flow,+m: Nat) -> W.Flow:
  ran(T.unused(),ran(T.read_site(),f,m),m)

def visit(f: W.Flow,+m: Nat) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},st}: inspect(select(W.Run{ls,W.EmptyStack{},st},m),m)
    case W.Jump{1n,ls,st}: W.Jump{1n,ls,st}
    case _: W.Trap{}

def turn(f: W.Flow,+m: Nat) -> W.Flow:
  visit(D.ran(T.countdown(),f,m),m)

def walk(fuel: Nat,f: W.Flow,+m: Nat) -> W.Flow:
  match fuel f:
    case 1n+n W.Run{ls,W.EmptyStack{},st}: walk(n,turn(W.Run{ls,W.EmptyStack{},st},m),m)
    case _ W.Jump{1n,ls,st}: D.ran(T.args(),W.Run{ls,W.EmptyStack{},st},m)
    case _ _: W.Trap{}

# State the scope on source values, independently of target execution.
# A negative or out-of-range token needs no matching row. Each other
# token must be at the diagnostic's position, so prev_tok stays -1.
def Same(+c: Context,+i: Nat) -> Type:
  {Nat.is_lt(id(c,i),S.rows(tokens(c))) == True{} : Bool} &
  {different_source(c,i) == False{} : Bool} & {different_start(c,i) == False{} : Bool}

def Skip(lo: Bool,hi: Bool,prev: Bool,c: Context,i: Nat) -> Type:
  Bool.pick(Type,lo,Unit,Bool.pick(Type,hi,Unit,Bool.pick(Type,prev,Unit,Same(c,i))))

def Skips(+c: Context,+base: Nat,n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+ +j:
      +i = Nat.add(base,j)
      {Cmp.is_le(Z.compare(1n+i,0n)) == False{} : Bool} &
      {Nat.is_ge(i,S.rows(frames(c))) == False{} : Bool} &
      {Nat.is_lt(i,S.rows(frames(c))) == True{} : Bool} &
      Skip(low(c,i),high(c,i),previous(c,i),c,i) & Skips(c,base,j)

def Quiet(c: Context,n: Nat) -> Type:
  Skips(c,0n,n)

def Next(+c: Context,+i: Nat,+f: W.Flow) -> Type:
  &ls: W.Locals -> {f == active(c,i,ls) : W.Flow}

def compared(+c: Context,+i: Nat,+ls: W.Locals,+m: Nat,
             valid: {Nat.is_lt(id(c,i),S.rows(tokens(c))) == True{} : Bool}) ->
  {place(W.Jump{0n,visited(c,i,ls),copied(c,i)},m) == checked(c,i,ls) : W.Flow}:
  +start : W.Flow = W.Run{visited(c,i,ls),W.EmptyStack{},copied(c,i)}
  +next = found(c,i,ls)
  +in_range = Nat.is_lt(id(c,i),S.rows(tokens(c)))
  %Equal.sym(W.Flow,ran(T.read_token(),start,m),Bool.pick(W.Flow,in_range,next,W.Trap{}),read_token(c,i,ls,m)) :
    {ran(T.same_place(),_,m) == checked(c,i,ls) : W.Flow}
  %Equal.sym(Bool,in_range,True{},valid) :
    {ran(T.same_place(),Bool.pick(W.Flow,_,next,W.Trap{}),m) == checked(c,i,ls) : W.Flow}
  same_place(c,i,ls,m)

def same(+c: Context,+i: Nat,+ls: W.Locals,+m: Nat,ok: Same(c,i)) ->
  Next(c,i,inspect(W.Jump{0n,visited(c,i,ls),copied(c,i)},m)):
  (valid,src,at) = ok
  %Equal.sym(W.Flow,place(W.Jump{0n,visited(c,i,ls),copied(c,i)},m),checked(c,i,ls),compared(c,i,ls,m,valid)) :
    Next(c,i,back(_))
  +emit : W.Flow = W.Jump{0n,at_token(c,i,ls),token_saved(c,i)}
  +continue : W.Flow = W.Jump{1n,at_token(c,i,ls),token_saved(c,i)}
  %Equal.sym(Bool,different_source(c,i),False{},src) :
    Next(c,i,back(Bool.pick(W.Flow,_,emit,Bool.pick(W.Flow,different_start(c,i),emit,continue))))
  %Equal.sym(Bool,different_start(c,i),False{},at) :
    Next(c,i,back(Bool.pick(W.Flow,_,emit,continue)))
  (at_token(c,i,ls),{==})

def skip(+lo: Bool,+hi: Bool,+prev: Bool,+c: Context,+i: Nat,+ls: W.Locals,+m: Nat,ok: Skip(lo,hi,prev,c,i)) ->
  Next(c,i,inspect(choice(lo,hi,prev,c,i,ls),m)):
  match lo hi prev:
    case True{} _ _: (at_site(c,i,ls),{==})
    case False{} True{} _: (visited(c,i,ls),{==})
    case False{} False{} True{}: (visited(c,i,ls),{==})
    case False{} False{} False{}: same(c,i,ls,m,ok)

def selected(+c: Context,+i: Nat,+ls: W.Locals,+m: Nat,
             below: {Nat.is_ge(i,S.rows(frames(c))) == False{} : Bool},
             inside: {Nat.is_lt(i,S.rows(frames(c))) == True{} : Bool}) ->
  {select(active(c,1n+i,ls),m) == filtered(c,i,ls) : W.Flow}:
  +before = active(c,1n+i,ls)
  +hit = loaded(c,i,ls)
  +bound = S.rows(frames(c))
  +taken = Bool.pick(W.Flow,Nat.is_lt(i,bound),hit,W.Trap{})
  %Equal.sym(W.Flow,ran(T.read_site(),before,m),Bool.pick(W.Flow,Nat.is_ge(i,bound),W.Trap{},taken),read(c,i,ls,m)) :
    {ran(T.unused(),_,m) == filtered(c,i,ls) : W.Flow}
  %Equal.sym(Bool,Nat.is_ge(i,bound),False{},below) :
    {ran(T.unused(),Bool.pick(W.Flow,_,W.Trap{},taken),m) == filtered(c,i,ls) : W.Flow}
  %Equal.sym(Bool,Nat.is_lt(i,bound),True{},inside) :
    {ran(T.unused(),Bool.pick(W.Flow,_,hit,W.Trap{}),m) == filtered(c,i,ls) : W.Flow}
  unused(c,i,ls,m)

def counted_down(+c: Context,+i: Nat,+ls: W.Locals,+m: Nat,
                 positive: {Cmp.is_le(Z.compare(1n+i,0n)) == False{} : Bool},
                 below: {Nat.is_ge(i,S.rows(frames(c))) == False{} : Bool},
                 inside: {Nat.is_lt(i,S.rows(frames(c))) == True{} : Bool},
                 ok: Skip(low(c,i),high(c,i),previous(c,i),c,i)) ->
  Next(c,i,turn(active(c,1n+i,ls),m)):
  +before = active(c,1n+i,ls)
  +end : W.Flow = W.Jump{1n,live(c,1n+i,ls),stored(c)}
  +done = Cmp.is_le(Z.compare(1n+i,0n))
  %Equal.sym(W.Flow,D.ran(T.countdown(),before,m),Bool.pick(W.Flow,done,end,before),counted(c,1n+i,ls,m)) :
    Next(c,i,visit(_,m))
  %Equal.sym(Bool,done,False{},positive) : Next(c,i,visit(Bool.pick(W.Flow,_,end,before),m))
  %Equal.sym(W.Flow,select(before,m),filtered(c,i,ls),selected(c,i,ls,m,below,inside)) :
    Next(c,i,inspect(_,m))
  skip(low(c,i),high(c,i),previous(c,i),c,i,ls,m,ok)

# Keep the saved caller channels and frame live across all visits.
def restored(a: W.Slot,b: W.Slot,frame: W.Slot,f: W.Flow) -> W.Flow:
  match a b frame:
    case W.Listed{W.ListChannels{}} W.Listed{W.ListChannels{}} W.Frame{0n}: f
    case _ _ _: W.Trap{}

def returns(f: W.Flow) -> W.Flow:
  match f:
    case W.Run{+ls,s,st}: restored(W.get(ls,18n),W.get(ls,14n),W.get(ls,13n),W.Run{ls,s,st})
    case _: W.Trap{}

def inputs(+c: Context) -> W.Locals:
  R.inputs(D.site(given(c),depth(c)))

def send(+c: Context,f: W.Flow) -> W.Locals:
  D.handoff(returns(f),V.message_at(site(c)))

def finished(+c: Context,+ls: W.Locals,+m: Nat) ->
  {send(c,D.ran(T.args(),active(c,0n,ls),m)) == inputs(c) : W.Locals}:
  {==}

def Goal(+n: Nat,+c: Context,+m: Nat) -> Type:
  @+ls: W.Locals -> @ok: Quiet(c,n) ->
  {send(c,walk(1n+n,active(c,n,ls),m)) == inputs(c) : W.Locals}

def repeat(+i: Nat,+c: Context,+ls: W.Locals,+m: Nat,ih: Goal(i,c,m),
           step: Next(c,i,turn(active(c,1n+i,ls),m)),rest: Quiet(c,i)) ->
  {send(c,walk(2n+i,active(c,1n+i,ls),m)) == inputs(c) : W.Locals}:
  (+next,back) = step
  %Equal.sym(W.Flow,turn(active(c,1n+i,ls),m),active(c,i,next),back) :
    {send(c,walk(1n+i,_,m)) == inputs(c) : W.Locals}
  ih(next,rest)

def one(+i: Nat,+c: Context,+m: Nat,ih: Goal(i,c,m),+ls: W.Locals,ok: Quiet(c,1n+i)) ->
  {send(c,walk(2n+i,active(c,1n+i,ls),m)) == inputs(c) : W.Locals}:
  (positive,below,inside,skip,rest) = ok
  repeat(i,c,ls,m,ih,counted_down(c,i,ls,m,positive,below,inside,skip),rest)

def looped(+n: Nat,+c: Context,+m: Nat) -> Goal(n,c,m):
  match n:
    case 0n: +ls => ok => finished(c,ls,m)
    case 1n+ +i: +ls => ok => one(i,c,m,looped(i,c,m),ls,ok)

def start(f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},st}: W.Run{refresh(ls),W.EmptyStack{},st}
    case _: W.Trap{}

def follow(f: W.Flow,+m: Nat) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},st}: start(D.ran(T.begin(),W.Run{ls,W.EmptyStack{},st},m))
    case _: W.Trap{}

def opening(+c: Context,+q: Nat,+m: Nat) -> W.Flow:
  follow(D.guarded(given(c),depth(c),q,m),m)

def reached(+c: Context,+q: Nat,+m: Nat) -> W.Flow:
  walk(1n+depth(c),opening(c,q,m),m)

def opened(+c: Context,+q: Nat,+m: Nat,positive: {Cmp.is_le(Z.compare(depth(c),0n)) == False{} : Bool}) ->
  {opening(c,q,m) == active(c,depth(c),initial(c,q)) : W.Flow}:
  +s = given(c)
  +d = depth(c)
  +done = Cmp.is_le(Z.compare(d,0n))
  +next = D.pending(s,d,q)
  +goal = active(c,d,initial(c,q))
  %Equal.sym(W.Flow,D.guarded(s,d,q,m),Bool.pick(W.Flow,done,D.skipped(s,d,q),next),D.inspected(s,d,q,m)) :
    {follow(_,m) == goal : W.Flow}
  %Equal.sym(Bool,done,False{},positive) :
    {follow(Bool.pick(W.Flow,_,D.skipped(s,d,q),next),m) == goal : W.Flow}
  %Equal.sym(W.Flow,D.ran(T.begin(),next,m),W.Run{initial(c,q),W.EmptyStack{},stored(c)},begins(c,q,m)) :
    {start(_) == goal : W.Flow}
  %Equal.sym(W.Locals,refresh(initial(c,q)),live(c,d,initial(c,q)),first(c,q)) :
    {W.Run{_,W.EmptyStack{},stored(c)} == goal : W.Flow}
  {==}

def entered(+c: Context,+q: Nat,+m: Nat,positive: {Cmp.is_le(Z.compare(depth(c),0n)) == False{} : Bool},ok: Quiet(c,depth(c))) ->
  {send(c,reached(c,q,m)) == inputs(c) : W.Locals}:
  %Equal.sym(W.Flow,opening(c,q,m),active(c,depth(c),initial(c,q)),opened(c,q,m,positive)) :
    {send(c,walk(1n+depth(c),_,m)) == inputs(c) : W.Locals}
  looped(depth(c),c,m)(initial(c,q),ok)

# Run the same recording body on the locals actually handed over after
# walking the active stack. No changes to the caller's message or level.
def recorded(+c: Context,+q: Nat,+x: Nat,+y: Nat,+spare: Nat,+m: Nat,
             +positive: {Cmp.is_le(Z.compare(depth(c),0n)) == False{} : Bool},quiet: Quiet(c,depth(c)),
             +small: {Bool.not(Z.high(63n,S.rows(V.rows(site(c))))) == True{} : Bool},
             +ok: {P.valid(V.text(site(c)),V.sources(site(c)),V.source(site(c)),V.start(site(c))) == True{} : Bool},
             +room: {Nat.is_le(S.count(V.message(site(c))),spare) == True{} : Bool}) ->
  {R.runs(send(c,reached(c,q,m)),1n+Nat.add(S.rows(V.rows(site(c))),y),
     Nat.add(Nat.sub(V.start(site(c)),S.cell(S.row_at(V.sources(site(c)),V.source(site(c))),2n)),x),spare,m) ==
   R.source(S.rows(V.rows(site(c))),V.text(site(c)),V.messages(site(c)),V.sources(site(c)),V.source(site(c)),
     V.start(site(c)),V.end(site(c)),V.message(site(c)),1n,V.rows(site(c)),0n) : O.Left}:
  +s = site(c)
  %Equal.sym(W.Locals,send(c,reached(c,q,m)),inputs(c),entered(c,q,m,positive,quiet)) :
    {R.runs(_,1n+Nat.add(S.rows(V.rows(s)),y),Nat.add(Nat.sub(V.start(s),S.cell(S.row_at(V.sources(s),V.source(s)),2n)),x),spare,m) ==
     R.source(S.rows(V.rows(s)),V.text(s),V.messages(s),V.sources(s),V.source(s),V.start(s),V.end(s),V.message(s),1n,V.rows(s),0n) : O.Left}
  R.recorded(D.site(given(c),depth(c)),x,y,spare,m,small,ok,room)
