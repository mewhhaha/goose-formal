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
