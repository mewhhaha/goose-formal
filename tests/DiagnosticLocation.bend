import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./LocationTarget.bend as Q
import ./Visit.bend as V
import ./DiagnosticMessage.bend as D
import ./DiagnosticSites.bend as N
import ./LocationAppend.bend as O
import ./LocationCases.bend as X
import ./LocationKnown.bend as K
import ./LocationCode.bend as L

def split() ->
  {J.emit(J.prefix(T.describe()),J.emit(J.prefix(T.location_args()),W.Call{Q.index(),3n,Q.code(),T.displayed()})) ==
   T.emit_note() : W.Code}:
  {==}

# The bytes read for the two fallback messages are those in the
# active data segments at their actual addresses.
def images(+i0: Nat,+i1: Nat) ->
  {Q.images(i0,i1) == X.literals(i0,i1) : W.Locals}:
  {==}

# Read only the fields needed by format_token_location. The first
# three source-file words are path start, path size and text start.
def files(v: W.Slot) -> W.Slot:
  match v:
    case W.Header{h,W.Rows{p,65n,W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Word{},_}}},xs}}:
      W.Header{h,X.files(p,xs)}
    case _: W.Unknown{}

# The diagnostic preserves token end and kind. The location call reads
# just the start and source of rows in this same table.
def tokens(v: W.Slot) -> W.Slot:
  match v:
    case W.Header{h,W.Rows{p,32n,W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},W.Column{28n,6n,W.Unsigned16{},W.Column{30n,7n,W.Byte{},W.Unknown{}}}}},xs}}:
      W.Header{h,X.words(p,xs)}
    case _: W.Unknown{}

def owner(v: W.Slot) -> W.Slot:
  match v:
    case W.Record{p,0n,+fields}:
      W.Record{p,0n,W.Cell{0n,W.field(fields,0n),W.Cell{8n,files(W.field(fields,8n)),W.Cell{12n,tokens(W.field(fields,12n)),W.Unknown{}}}}}
    case _: W.Unknown{}

def holding(+c: N.Context) -> X.Program:
  +s = N.site(c)
  X.Holding{V.text(s),V.sources(s),N.tokens(c),V.owner(s),V.text_at(s),V.text_at(s),
    V.files_data(s),V.files_at(s),N.base(c),N.table(c)}

def projected(+c: N.Context) ->
  {owner(N.program(c)) == X.slot(holding(c)) : W.Slot}:
  {==}

def call(f: W.Flow,+text: List<&2,Nat>,ptr: Nat,i0: Nat,i1: Nat,m: Nat) -> S.Value:
  match f:
    case W.Run{_,W.Push{W.Frame{0n},W.Push{W.Long{t},W.Push{receiver,W.EmptyStack{}}}},
              W.Stores{W.Revising{W.Listed{W.TextOpen{S.Good{S.Buffer{Nil{},xs}}}},Nil{},_,W.Frame{0n}},W.Copying{W.Saved{},72n,_}}}:
      +out = O.out(ptr,xs,K.capacity(text))
      ls : W.Locals = W.SetAt{2n,out,W.SetAt{1n,W.Long{t},W.SetAt{0n,owner(receiver),X.literals(i0,i1)}}}
      W.observe(L.part(Q.code(),O.running(ls,W.initial(out)),m,Nat.add(S.count(text),11n)))
    case _: S.Fault{}

def live(+c: N.Context,t: Nat,n: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{15n,W.Frame{0n},W.SetAt{9n,W.Long{t},W.SetAt{6n,W.Long{n},W.SetAt{0n,N.program(c),ls}}}}

def store(xs: List<&2,Nat>,version: Nat,fields: W.Slot) -> W.State:
  W.text_state(S.Good{S.Buffer{Nil{},xs}},version,W.Copying{W.Saved{},72n,fields})

def operands(+c: N.Context,t: Nat) -> W.Stack:
  W.Push{W.Frame{0n},W.Push{W.Long{t},W.Push{N.program(c),W.EmptyStack{}}}}

def prepared(+c: N.Context,t: Nat,n: Nat,ls: W.Locals,xs: List<&2,Nat>,version: Nat,fields: W.Slot) -> W.Flow:
  W.Run{live(c,t,n,ls),W.EmptyStack{},store(xs,version,fields)}

def sent(+c: N.Context,+t: Nat,n: Nat,ls: W.Locals,xs: List<&2,Nat>,version: Nat,fields: W.Slot) -> W.Flow:
  W.Run{live(c,t,n,ls),operands(c,t),store(xs,version,fields)}

def handed(+c: N.Context,+t: Nat,+n: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+version: Nat,+fields: W.Slot,+m: Nat) ->
  {D.ran(T.location_args(),prepared(c,t,n,ls,xs,version,fields),m) == sent(c,t,n,ls,xs,version,fields) : W.Flow}:
  {==}

def called(+c: N.Context,+t: Nat,+n: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+version: Nat,+fields: W.Slot,
           +ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat) ->
  {call(D.ran(T.location_args(),prepared(c,t,n,ls,xs,version,fields),m),V.text(N.site(c)),ptr,i0,i1,m) ==
   X.answer(holding(c),t,xs) : S.Value}:
  %Equal.sym(W.Flow,D.ran(T.location_args(),prepared(c,t,n,ls,xs,version,fields),m),sent(c,t,n,ls,xs,version,fields),handed(c,t,n,ls,xs,version,fields,m)) :
    {call(_,V.text(N.site(c)),ptr,i0,i1,m) == X.answer(holding(c),t,xs) : S.Value}
  X.compiled(holding(c),t,ptr,xs,i0,i1,m)

# The backedge increments exactly the number of notes that were shown.
def displayed(+c: N.Context,+t: Nat,+n: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+version: Nat,+fields: W.Slot,+m: Nat) ->
  {D.ran(T.displayed(),prepared(c,t,n,ls,xs,version,fields),m) ==
   W.Jump{0n,W.SetAt{6n,W.Long{S.sum(64n,n,1n)},live(c,t,n,ls)},store(xs,version,fields)} : W.Flow}:
  {==}

# A successful call must return a buffer. Start a new revision with
# both the prefix and all newly written bytes. Forget row snapshots.
def resume(f: W.Flow,v: S.Value,m: Nat) -> W.Flow:
  match f v:
    case W.Run{ls,_,W.Stores{W.Revising{_,_,revision,W.Frame{0n}},W.Copying{W.Saved{},72n,_}}} S.Good{S.Buffer{xs,ys}}:
      D.ran(T.displayed(),W.Run{ls,W.EmptyStack{},store(S.concat(xs,ys),1n+revision,W.Unknown{})},m)
    case _ _: W.Trap{}

def finish(+f: W.Flow,text: List<&2,Nat>,ptr: Nat,i0: Nat,i1: Nat,+m: Nat) -> W.Flow:
  resume(f,call(f,text,ptr,i0,i1,m),m)

def continued(+c: N.Context,+t: Nat,+n: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+version: Nat,+fields: W.Slot,
              +ptr: Nat,+i0: Nat,+i1: Nat,+m: Nat,+ys: List<&2,Nat>,
              ok: {X.answer(holding(c),t,xs) == S.Good{S.Buffer{xs,ys}} : S.Value}) ->
  {finish(D.ran(T.location_args(),prepared(c,t,n,ls,xs,version,fields),m),V.text(N.site(c)),ptr,i0,i1,m) ==
   W.Jump{0n,W.SetAt{6n,W.Long{S.sum(64n,n,1n)},live(c,t,n,ls)},store(S.concat(xs,ys),1n+version,W.Unknown{})} : W.Flow}:
  +f = D.ran(T.location_args(),prepared(c,t,n,ls,xs,version,fields),m)
  +end : W.Flow = W.Jump{0n,W.SetAt{6n,W.Long{S.sum(64n,n,1n)},live(c,t,n,ls)},store(S.concat(xs,ys),1n+version,W.Unknown{})}
  %Equal.sym(S.Value,call(f,V.text(N.site(c)),ptr,i0,i1,m),X.answer(holding(c),t,xs),called(c,t,n,ls,xs,version,fields,ptr,i0,i1,m)) :
    {resume(f,_,m) == end : W.Flow}
  %Equal.sym(S.Value,X.answer(holding(c),t,xs),S.Good{S.Buffer{xs,ys}},ok) :
    {resume(f,_,m) == end : W.Flow}
  %Equal.sym(W.Flow,f,sent(c,t,n,ls,xs,version,fields),handed(c,t,n,ls,xs,version,fields,m)) :
    {resume(_,S.Good{S.Buffer{xs,ys}},m) == end : W.Flow}
  displayed(c,t,n,ls,S.concat(xs,ys),1n+version,W.Unknown{},m)
