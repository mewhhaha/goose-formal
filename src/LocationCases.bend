import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./LocationAppend.bend as O
import ./LocationCode.bend as L
import ./LocationKnown.bend as Kn
import ./LocationLoop.bend as Lo
import ./LocationPath.bend as P
import ./LocationRest.bend as K
import ./LocationSign.bend as N
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

# The program's text and its tables of sources and tokens, with the
# addresses of the record, of each header and of each table.
type Program is Data:
  Holding{text: List<&2,Nat>,sources: List<&2,List<&2,Nat>>,tokens: List<&2,List<&2,Nat>>,record: Nat,d0: Nat,h0: Nat,d1: Nat,h1: Nat,d2: Nat,h2: Nat}

def bytes(p: Program) -> List<&2,Nat>:
  match p:
    case Holding{text,sources,tokens,record,d0,h0,d1,h1,d2,h2}: text

def sources(p: Program) -> List<&2,List<&2,Nat>>:
  match p:
    case Holding{text,sources,tokens,record,d0,h0,d1,h1,d2,h2}: sources

def tokens(p: Program) -> List<&2,List<&2,Nat>>:
  match p:
    case Holding{text,sources,tokens,record,d0,h0,d1,h1,d2,h2}: tokens

def files(d1: Nat,sources: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Rows{d1,65n,W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Word{},W.Unknown{}}}},sources}

def words(d2: Nat,tokens: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Rows{d2,32n,W.Column{8n,1n,W.Dword{},W.Column{28n,6n,W.Unsigned16{},W.Unknown{}}},tokens}

def tables(p: Program) -> W.Slot:
  match p:
    case Holding{text,sources,tokens,record,d0,h0,d1,h1,d2,h2}:
      W.Cell{8n,W.Header{h1,files(d1,sources)},W.Cell{12n,W.Header{h2,words(d2,tokens)},W.Unknown{}}}

def slot(p: Program) -> W.Slot:
  match p:
    case Holding{+text,+sources,+tokens,+record,+d0,+h0,+d1,+h1,+d2,+h2}:
      Lo.program(record,d0,h0,text,W.Cell{8n,W.Header{h1,files(d1,sources)},W.Cell{12n,W.Header{h2,words(d2,tokens)},W.Unknown{}}})

def UNKNOWN() -> List<&2,Nat>: [60n,117n,110n,107n,110n,111n,119n,110n,62n]
def SOURCE() -> List<&2,Nat>: [60n,115n,111n,117n,114n,99n,101n,62n]

def literals(i0: Nat,i1: Nat) -> W.Locals:
  W.ImageAt{65n,12n,2n,i1,UNKNOWN(),W.ImageAt{63n,89n,1n,i0,SOURCE(),W.BaseLocals{}}}

def given(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat) -> W.Locals:
  W.SetAt{2n,O.out(ptr,xs,Kn.capacity(bytes(p))),W.SetAt{1n,W.Long{t},W.SetAt{0n,slot(p),literals(i0,i1)}}}

# The locals once the frame is allocated.
def framed(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat) -> W.Locals:
  W.SetAt{4n,W.Frame{64n},W.SetAt{3n,W.Frame{0n},given(p,t,ptr,xs,i0,i1)}}

def empty(+p: Program,+xs: List<&2,Nat>) -> W.State: P.fresh(xs,Kn.capacity(bytes(p)),W.BaseLocals{})

def negative(+t: Nat) -> Bool: Cmp.is_lt(Z.order(Z.high(63n,t),False{},t,0n))
def beyond(+t: Nat,+n: Nat) -> Bool: Cmp.is_ge(Z.compare(t,n))

def enters(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat,+limit: Nat) ->
  {W.observe(L.part(T.code(),O.running(given(p,t,ptr,xs,i0,i1),W.initial(O.out(ptr,xs,Kn.capacity(bytes(p))))),m,limit)) ==
   L.closed(L.part(L.outer(),O.running(framed(p,t,ptr,xs,i0,i1),empty(p,xs)),m,limit),m,limit) : S.Value}:
  match p:
    case Holding{text,sources,tokens,record,d0,h0,d1,h1,d2,h2}: {==}

# Go on behind the block that handles an unknown token.
def go(f: W.Flow,+m: Nat,+limit: Nat) -> S.Value:
  L.closed(L.part(C.after(1n,L.outer()),W.leave(f),m,limit),m,limit)

def picked(+f: W.Flow,+m: Nat,+limit: Nat) -> {go(f,m,limit) == go(F.path(f),m,limit) : S.Value}:
  match f:
    case W.Fork{True{},+x,+y}: picked(x,m,limit)
    case W.Fork{False{},+x,+y}: picked(y,m,limit)
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def opens(+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat) ->
  {L.closed(L.part(L.outer(),O.running(ls,st),m,limit),m,limit) == go(L.part(L.unknown(),O.running(ls,st),m,limit),m,limit) : S.Value}: {==}

# The first block writes "<unknown>" or leaves with the token's table.
def searched(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat) -> W.Locals:
  match p:
    case Holding{text,sources,+tokens,record,d0,h0,d1,h1,+d2,+h2}: W.SetAt{4n,W.Header{h2,words(d2,tokens)},framed(p,t,ptr,xs,i0,i1)}

def literal(+view: W.Slot,+n: Nat,+out: W.Slot,+cap: Nat,+ls: W.Locals) -> W.Locals:
  +l1 : W.Locals = W.SetAt{5n,W.Offset{n},W.SetAt{12n,view,W.SetAt{4n,out,ls}}}
  +l2 : W.Locals = W.SetAt{13n,W.Long{n},W.SetAt{6n,W.Used{n,cap},W.SetAt{13n,W.Used64{n,cap},l1}}}
  W.SetAt{9n,W.Frontier{n,cap},W.SetAt{8n,W.Frontier{0n,cap},W.SetAt{7n,W.Pool{},l2}}}

def unnamed(+p: Program,+ptr: Nat,+xs: List<&2,Nat>,+i1: Nat,+ls: W.Locals) -> W.Flow:
  +cap = Kn.capacity(bytes(p))
  W.Jump{1n,literal(W.Packed{i1,9n,UNKNOWN()},9n,O.out(ptr,xs,cap),cap,ls),O.writing(xs,UNKNOWN(),9n,cap,W.BaseLocals{})}

def first(+a: Bool,+b: Bool,+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat) -> W.Flow:
  Bool.pick(W.Flow,a,unnamed(p,ptr,xs,i1,framed(p,t,ptr,xs,i0,i1)),
    Bool.pick(W.Flow,Bool.not(b),W.Jump{0n,searched(p,t,ptr,xs,i0,i1),empty(p,xs)},unnamed(p,ptr,xs,i1,searched(p,t,ptr,xs,i0,i1))))

def asks(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat,+limit: Nat) ->
  {F.path(L.part(L.unknown(),O.running(framed(p,t,ptr,xs,i0,i1),empty(p,xs)),m,limit)) ==
   first(negative(t),beyond(t,S.rows(tokens(p))),p,t,ptr,xs,i0,i1) : W.Flow}:
  match p:
    case Holding{text,sources,tokens,record,d0,h0,d1,h1,d2,h2}: {==}

def closes(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat,+limit: Nat) ->
  {go(unnamed(p,ptr,xs,i1,framed(p,t,ptr,xs,i0,i1)),m,limit) == S.Good{S.Buffer{xs,UNKNOWN()}} : S.Value}: {==}

def closed(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat,+limit: Nat) ->
  {go(unnamed(p,ptr,xs,i1,searched(p,t,ptr,xs,i0,i1)),m,limit) == S.Good{S.Buffer{xs,UNKNOWN()}} : S.Value}:
  match p:
    case Holding{text,sources,tokens,record,d0,h0,d1,h1,d2,h2}: {==}

# The value behind the first test, from the locals that hold the table.
def behind(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat,+limit: Nat) -> S.Value:
  L.closed(L.part(C.after(1n,L.outer()),O.running(searched(p,t,ptr,xs,i0,i1),empty(p,xs)),m,limit),m,limit)

def chooses(+a: Bool,+b: Bool,+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat,+limit: Nat) ->
  {go(first(a,b,p,t,ptr,xs,i0,i1),m,limit) == Bool.pick(S.Value,Bool.or(a,b),S.Good{S.Buffer{xs,UNKNOWN()}},behind(p,t,ptr,xs,i0,i1,m,limit)) : S.Value}:
  match a b:
    case True{} _: closes(p,t,ptr,xs,i0,i1,m,limit)
    case False{} True{}: closed(p,t,ptr,xs,i0,i1,m,limit)
    case False{} False{}: {==}

# The whole code up to the first test, as a choice.
def start(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat,+limit: Nat) ->
  {W.observe(L.part(T.code(),O.running(given(p,t,ptr,xs,i0,i1),W.initial(O.out(ptr,xs,Kn.capacity(bytes(p))))),m,limit)) ==
   Bool.pick(S.Value,Bool.or(negative(t),beyond(t,S.rows(tokens(p)))),S.Good{S.Buffer{xs,UNKNOWN()}},behind(p,t,ptr,xs,i0,i1,m,limit)) : S.Value}:
  +f = O.running(framed(p,t,ptr,xs,i0,i1),empty(p,xs))
  +a = negative(t)
  +b = beyond(t,S.rows(tokens(p)))
  +u = L.part(L.unknown(),f,m,limit)
  +want = Bool.pick(S.Value,Bool.or(a,b),S.Good{S.Buffer{xs,UNKNOWN()}},behind(p,t,ptr,xs,i0,i1,m,limit))
  Equal.trans(S.Value,W.observe(L.part(T.code(),O.running(given(p,t,ptr,xs,i0,i1),W.initial(O.out(ptr,xs,Kn.capacity(bytes(p))))),m,limit)),
    L.closed(L.part(L.outer(),f,m,limit),m,limit),want,enters(p,t,ptr,xs,i0,i1,m,limit),
    Equal.trans(S.Value,L.closed(L.part(L.outer(),f,m,limit),m,limit),go(u,m,limit),want,opens(framed(p,t,ptr,xs,i0,i1),empty(p,xs),m,limit),
      Equal.trans(S.Value,go(u,m,limit),go(F.path(u),m,limit),want,picked(u,m,limit),
        %Equal.sym(W.Flow,F.path(u),first(a,b,p,t,ptr,xs,i0,i1),asks(p,t,ptr,xs,i0,i1,m,limit)) : {go(_,m,limit) == want : S.Value}
        chooses(a,b,p,t,ptr,xs,i0,i1,m,limit))))

def observed(+f: W.Flow,+m: Nat,+limit: Nat) -> {L.closed(f,m,limit) == L.closed(F.path(f),m,limit) : S.Value}:
  match f:
    case W.Fork{True{},+x,+y}: observed(x,m,limit)
    case W.Fork{False{},+x,+y}: observed(y,m,limit)
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

# Straight code in the outer block.
def onward(+p: J.Prefix,+tail: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,+limit: Nat,ok: {F.path(L.part(J.emit(p,W.End{}),f,m,limit)) == g : W.Flow}) ->
  {L.closed(L.part(J.emit(p,tail),f,m,limit),m,limit) == L.closed(L.part(tail,g,m,limit),m,limit) : S.Value}:
  +a = L.part(J.emit(p,W.End{}),f,m,limit)
  +x = L.part(tail,a,m,limit)
  +y = L.part(tail,F.path(a),m,limit)
  %Equal.sym(W.Flow,L.part(J.emit(p,tail),f,m,limit),x,J.compose_in(p,tail,f,m,limit,L.budget())) :
    {L.closed(_,m,limit) == L.closed(L.part(tail,g,m,limit),m,limit) : S.Value}
  %ok : {L.closed(x,m,limit) == L.closed(L.part(tail,_,m,limit),m,limit) : S.Value}
  %Equal.sym(S.Value,L.closed(x,m,limit),L.closed(F.path(x),m,limit),observed(x,m,limit)) : {_ == L.closed(y,m,limit) : S.Value}
  %Equal.sym(S.Value,L.closed(y,m,limit),L.closed(F.path(y),m,limit),observed(y,m,limit)) : {L.closed(F.path(x),m,limit) == _ : S.Value}
  %F.through_limit(tail,a,m,L.budget(),limit) : {L.closed(F.path(x),m,limit) == L.closed(_,m,limit) : S.Value}
  {==}

def position(+p: Program,+t: Nat) -> Nat: S.cell(S.row_at(tokens(p),t),1n)
def source(+p: Program,+t: Nat) -> Nat: S.cell(S.row_at(tokens(p),t),6n)

def token(p: Program,+t: Nat) -> W.Slot:
  match p:
    case Holding{+text,+sources,+tokens,+record,+d0,+h0,+d1,+h1,+d2,+h2}:
      K.token_row(Nat.add(d2,Nat.mul(t,32n)),S.cell(S.row_at(tokens,t),1n),S.cell(S.row_at(tokens,t),6n))

def found(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat) -> W.Locals:
  match p:
    case Holding{text,sources,+tokens,record,d0,h0,d1,h1,+d2,+h2}:
      W.SetAt{4n,token(p,t),W.SetAt{12n,words(d2,tokens),W.SetAt{4n,W.Header{h2,words(d2,tokens)},searched(p,t,ptr,xs,i0,i1)}}}

def bounded(+t: Nat,+n: Nat,x: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_ge(t,n),W.Trap{},Bool.pick(W.Flow,Nat.is_lt(t,n),x,W.Trap{}))

def loads(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat,+limit: Nat) ->
  {F.path(L.part(J.emit(J.prefix(C.take(31n,C.after(1n,L.outer()),W.End{})),W.End{}),O.running(searched(p,t,ptr,xs,i0,i1),empty(p,xs)),m,limit)) ==
   bounded(t,S.rows(tokens(p)),O.running(found(p,t,ptr,xs,i0,i1),empty(p,xs))) : W.Flow}:
  match p:
    case Holding{text,sources,tokens,record,d0,h0,d1,h1,d2,h2}: {==}

def compared(+c: Cmp,+x: W.Flow,-go: W.Flow -> S.Value,none: {go(W.Trap{}) == S.Fault{} : S.Value}) ->
  {go(Bool.pick(W.Flow,Cmp.is_ge(c),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(c),x,W.Trap{}))) == S.within(Cmp.is_lt(c),go(x)) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: none
    case GT{}: none

def decides(+t: Nat,+n: Nat,+x: W.Flow,-go: W.Flow -> S.Value,none: {go(W.Trap{}) == S.Fault{} : S.Value}) ->
  {go(bounded(t,n,x)) == S.within(Nat.is_lt(t,n),go(x)) : S.Value}:
  compared(Nat.cmp(t,n),x,go,none)

# The test of the token's file, and the row of a file inside the table.
def first_file(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat) -> W.Locals:
  match p:
    case Holding{text,+sources,tokens,record,d0,h0,+d1,+h1,d2,h2}: W.SetAt{5n,W.Header{h1,files(d1,sources)},found(p,t,ptr,xs,i0,i1)}

def lower(+k: Nat,+n: Nat) -> Bool: Cmp.is_lt(Z.compare(k,n))

def tests(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat,+limit: Nat) ->
  {F.path(L.part(J.emit(J.prefix(L.piece(0n,32n)),W.End{}),O.running(found(p,t,ptr,xs,i0,i1),empty(p,xs)),m,limit)) ==
   Bool.pick(W.Flow,Bool.not(lower(source(p,t),S.rows(sources(p)))),W.Jump{0n,first_file(p,t,ptr,xs,i0,i1),empty(p,xs)},
     O.running(first_file(p,t,ptr,xs,i0,i1),empty(p,xs))) : W.Flow}:
  match p:
    case Holding{text,sources,tokens,record,d0,h0,d1,h1,d2,h2}: {==}

def file_cell(+p: Program,+t: Nat,+j: Nat) -> Nat: S.cell(S.row_at(sources(p),source(p,t)),j)

def address(+p: Program,+t: Nat) -> Nat:
  match p:
    case Holding{text,sources,tokens,record,d0,h0,+d1,h1,d2,h2}: Nat.add(d1,Nat.mul(source(p,t),65n))

def file_table(p: Program) -> W.Slot:
  match p:
    case Holding{text,sources,tokens,record,d0,h0,d1,h1,d2,h2}: files(d1,sources)

def file_header(p: Program) -> W.Slot:
  match p:
    case Holding{text,sources,tokens,record,d0,h0,d1,h1,d2,h2}: W.Header{h1,files(d1,sources)}

def chosen(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat) -> W.Locals:
  W.SetAt{13n,W.Long{source(p,t)},W.SetAt{12n,file_table(p),W.SetAt{5n,file_header(p),first_file(p,t,ptr,xs,i0,i1)}}}

def picks(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat,+limit: Nat) ->
  {F.path(L.part(J.emit(J.prefix(L.piece(32n,42n)),W.End{}),O.running(first_file(p,t,ptr,xs,i0,i1),empty(p,xs)),m,limit)) ==
   bounded(source(p,t),S.rows(sources(p)),O.running(W.SetAt{5n,K.source_row(address(p,t),file_cell(p,t,0n),file_cell(p,t,1n),file_cell(p,t,2n)),
     chosen(p,t,ptr,xs,i0,i1)},empty(p,xs))) : W.Flow}:
  match p:
    case Holding{text,sources,tokens,record,d0,h0,d1,h1,d2,h2}: {==}

# A token without a file.
def unplaced(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat,+limit: Nat) ->
  {L.from(C.after(32n,L.line()),W.Jump{0n,first_file(p,t,ptr,xs,i0,i1),empty(p,xs)},m,limit) == S.Good{S.Buffer{xs,SOURCE()}} : S.Value}:
  match p:
    case Holding{text,sources,tokens,record,d0,h0,d1,h1,d2,h2}: {==}

def path_start(+p: Program,+t: Nat) -> Nat: file_cell(p,t,0n)
def path_len(+p: Program,+t: Nat) -> Nat: file_cell(p,t,1n)
def text_start(+p: Program,+t: Nat) -> Nat: file_cell(p,t,2n)

def placed(+p: Program,+t: Nat,+xs: List<&2,Nat>) -> S.Value:
  Kn.placed(bytes(p),xs,path_start(p,t),path_len(p,t),text_start(p,t),position(p,t))

def located(+p: Program,+t: Nat,+xs: List<&2,Nat>) -> S.Value:
  Bool.pick(S.Value,lower(source(p,t),S.rows(sources(p))),S.within(Nat.is_lt(source(p,t),S.rows(sources(p))),placed(p,t,xs)),
    S.Good{S.Buffer{xs,SOURCE()}})

# The bytes that the function writes for every token.
def answer(+p: Program,+t: Nat,+xs: List<&2,Nat>) -> S.Value:
  Bool.pick(S.Value,Bool.or(negative(t),beyond(t,S.rows(tokens(p)))),S.Good{S.Buffer{xs,UNKNOWN()}},
    S.within(Nat.is_lt(t,S.rows(tokens(p))),located(p,t,xs)))

def same(+b: Bool,+x: S.Value,+y: S.Value,eq: {x == y : S.Value}) -> {S.within(b,x) == S.within(b,y) : S.Value}:
  %eq : {S.within(b,x) == S.within(b,_) : S.Value}
  {==}

def rowed(p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat) ->
  {L.from(C.after(74n,L.line()),O.running(W.SetAt{5n,K.source_row(address(p,t),path_start(p,t),path_len(p,t),text_start(p,t)),chosen(p,t,ptr,xs,i0,i1)},empty(p,xs)),m,1n+Kn.visits(bytes(p))) ==
   placed(p,t,xs) : S.Value}:
  match p:
    case Holding{+text,+sources,+tokens,+record,+d0,+h0,+d1,+h1,+d2,+h2}:
      +q : Program = Holding{text,sources,tokens,record,d0,h0,d1,h1,d2,h2}
      +a = path_start(q,t)
      +b = path_len(q,t)
      Kn.known(Nat.is_le(a,Kn.end(a,b)),Nat.is_le(Kn.end(a,b),S.count(text)),chosen(q,t,ptr,xs,i0,i1),address(q,t),a,b,text_start(q,t),
        Nat.add(d2,Nat.mul(t,32n)),position(q,t),source(q,t),record,d0,h0,text,W.Cell{8n,W.Header{h1,files(d1,sources)},W.Cell{12n,W.Header{h2,words(d2,tokens)},W.Unknown{}}},
        ptr,xs,W.BaseLocals{},m,{==},{==},{==},{==},{==},{==})

def branched(+b: Bool,+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat,
             inside: {L.from(C.after(32n,L.line()),O.running(first_file(p,t,ptr,xs,i0,i1),empty(p,xs)),m,1n+Kn.visits(bytes(p))) ==
               S.within(Nat.is_lt(source(p,t),S.rows(sources(p))),placed(p,t,xs)) : S.Value}) ->
  {L.from(C.after(32n,L.line()),Bool.pick(W.Flow,Bool.not(b),W.Jump{0n,first_file(p,t,ptr,xs,i0,i1),empty(p,xs)},O.running(first_file(p,t,ptr,xs,i0,i1),empty(p,xs))),m,1n+Kn.visits(bytes(p))) ==
   Bool.pick(S.Value,b,S.within(Nat.is_lt(source(p,t),S.rows(sources(p))),placed(p,t,xs)),S.Good{S.Buffer{xs,SOURCE()}}) : S.Value}:
  match b:
    case True{}: inside
    case False{}: unplaced(p,t,ptr,xs,i0,i1,m,1n+Kn.visits(bytes(p)))

def lines(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat) ->
  {L.from(L.line(),O.running(found(p,t,ptr,xs,i0,i1),empty(p,xs)),m,1n+Kn.visits(bytes(p))) == located(p,t,xs) : S.Value}:
  +limit : Nat = 1n+Kn.visits(bytes(p))
  +k = source(p,t)
  +n = S.rows(sources(p))
  +f = O.running(found(p,t,ptr,xs,i0,i1),empty(p,xs))
  +g = O.running(first_file(p,t,ptr,xs,i0,i1),empty(p,xs))
  +x = O.running(W.SetAt{5n,K.source_row(address(p,t),path_start(p,t),path_len(p,t),text_start(p,t)),chosen(p,t,ptr,xs,i0,i1)},empty(p,xs))
  +c = Bool.pick(W.Flow,Bool.not(lower(k,n)),W.Jump{0n,first_file(p,t,ptr,xs,i0,i1),empty(p,xs)},g)
  +tail = C.after(74n,L.line())
  Equal.trans(S.Value,L.from(L.line(),f,m,limit),L.from(C.after(32n,L.line()),c,m,limit),located(p,t,xs),
    L.forward(J.prefix(L.piece(0n,32n)),C.after(32n,L.line()),f,c,m,limit,tests(p,t,ptr,xs,i0,i1,m,limit)),
    branched(lower(k,n),p,t,ptr,xs,i0,i1,m,
      Equal.trans(S.Value,L.from(C.after(32n,L.line()),g,m,limit),L.from(tail,bounded(k,n,x),m,limit),S.within(Nat.is_lt(k,n),placed(p,t,xs)),
        L.forward(J.prefix(L.piece(32n,42n)),tail,g,bounded(k,n,x),m,limit,picks(p,t,ptr,xs,i0,i1,m,limit)),
        Equal.trans(S.Value,L.from(tail,bounded(k,n,x),m,limit),S.within(Nat.is_lt(k,n),L.from(tail,x,m,limit)),S.within(Nat.is_lt(k,n),placed(p,t,xs)),
          decides(k,n,x,h => L.from(tail,h,m,limit),{==}),
          same(Nat.is_lt(k,n),L.from(tail,x,m,limit),placed(p,t,xs),rowed(p,t,ptr,xs,i0,i1,m))))))

def inner(+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat) ->
  {L.closed(L.part(C.after(32n,L.outer()),O.running(ls,st),m,limit),m,limit) == L.from(L.line(),O.running(ls,st),m,limit) : S.Value}: {==}

def follows(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat) ->
  {behind(p,t,ptr,xs,i0,i1,m,1n+Kn.visits(bytes(p))) == S.within(Nat.is_lt(t,S.rows(tokens(p))),located(p,t,xs)) : S.Value}:
  +limit : Nat = 1n+Kn.visits(bytes(p))
  +n = S.rows(tokens(p))
  +f = O.running(searched(p,t,ptr,xs,i0,i1),empty(p,xs))
  +x = O.running(found(p,t,ptr,xs,i0,i1),empty(p,xs))
  +tail = C.after(32n,L.outer())
  +want = S.within(Nat.is_lt(t,n),located(p,t,xs))
  Equal.trans(S.Value,behind(p,t,ptr,xs,i0,i1,m,limit),L.closed(L.part(tail,bounded(t,n,x),m,limit),m,limit),want,
    onward(J.prefix(C.take(31n,C.after(1n,L.outer()),W.End{})),tail,f,bounded(t,n,x),m,limit,loads(p,t,ptr,xs,i0,i1,m,limit)),
    Equal.trans(S.Value,L.closed(L.part(tail,bounded(t,n,x),m,limit),m,limit),S.within(Nat.is_lt(t,n),L.closed(L.part(tail,x,m,limit),m,limit)),want,
      decides(t,n,x,h => L.closed(L.part(tail,h,m,limit),m,limit),{==}),
      same(Nat.is_lt(t,n),L.closed(L.part(tail,x,m,limit),m,limit),located(p,t,xs),
        Equal.trans(S.Value,L.closed(L.part(tail,x,m,limit),m,limit),L.from(L.line(),x,m,limit),located(p,t,xs),
          inner(found(p,t,ptr,xs,i0,i1),empty(p,xs),m,limit),lines(p,t,ptr,xs,i0,i1,m)))))

def limited(+c: Nat) -> {Nat.add(c,11n) == 1n+Nat.add(c,10n) : Nat}: A.right_succ(c,10n)

# The compiled code writes the answer for every program, token and buffer.
def compiled(+p: Program,+t: Nat,+ptr: Nat,+xs: List<&2,Nat>,+i0: Nat,+i1: Nat,+m: Nat) ->
  {W.observe(L.part(T.code(),O.running(given(p,t,ptr,xs,i0,i1),W.initial(O.out(ptr,xs,Kn.capacity(bytes(p))))),m,Nat.add(S.count(bytes(p)),11n))) == answer(p,t,xs) : S.Value}:
  +limit : Nat = 1n+Kn.visits(bytes(p))
  +f = O.running(given(p,t,ptr,xs,i0,i1),W.initial(O.out(ptr,xs,Kn.capacity(bytes(p)))))
  +un = Bool.or(negative(t),beyond(t,S.rows(tokens(p))))
  %Equal.sym(Nat,Nat.add(S.count(bytes(p)),11n),limit,limited(S.count(bytes(p)))) : {W.observe(L.part(T.code(),f,m,_)) == answer(p,t,xs) : S.Value}
  Equal.trans(S.Value,W.observe(L.part(T.code(),f,m,limit)),Bool.pick(S.Value,un,S.Good{S.Buffer{xs,UNKNOWN()}},behind(p,t,ptr,xs,i0,i1,m,limit)),answer(p,t,xs),
    start(p,t,ptr,xs,i0,i1,m,limit),
    %follows(p,t,ptr,xs,i0,i1,m) : {Bool.pick(S.Value,un,S.Good{S.Buffer{xs,UNKNOWN()}},behind(p,t,ptr,xs,i0,i1,m,limit)) == Bool.pick(S.Value,un,S.Good{S.Buffer{xs,UNKNOWN()}},_) : S.Value}
    {==})
