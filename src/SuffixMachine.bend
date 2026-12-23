import Base
import ./Backedge.bend as Edge
import ./DecimalAgreement.bend as A
import ./DecimalScan.bend as D
import ./DecimalTrip.bend as E
import ./Iteration.bend as I
import ./NumberTrip.bend as P
import ./Semantics.bend as S
import ./SuffixAgreement.bend as Y
import ./SuffixScan.bend as Scan
import ./SuffixTrip.bend as X
import ./Target.bend as T
import ./Wasm.bend as W

# The quoted body in the order of the source, one block after another.
def start() -> W.Code: P.inside(P.region(T.code()))
def trimmed() -> W.Code: P.past(start())
def lettered() -> W.Code: P.past(trimmed())
def ranged() -> W.Code: P.past(P.past(lettered()))
def sliced() -> W.Code: P.past(ranged())
def judged() -> W.Code: P.past(sliced())

def caller() -> W.Code: P.call(P.inside(P.seek(sliced())))
def reader() -> W.Code: P.callee(caller())

def outer(f: W.Flow, +m: Nat, +limit: Nat) -> S.Value:
  W.observe(W.limited(P.last(P.region(T.code())),W.leave(f),m,limit))

def run(code: W.Code, ls: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  outer(W.limited(code,W.Run{ls,W.EmptyStack{},W.Copying{W.Saved{},8n,W.Unknown{}}},m,limit),m,limit)

def base(+xs: List<&2,Nat>, +ptr: Nat) -> W.Locals:
  W.SetAt{10n,W.Frame{0n},W.SetAt{10n,W.Frame{8n},W.SetAt{9n,W.Frame{0n},
    W.SetAt{0n,W.DirectSlice{ptr,S.count(xs),xs},W.SetAt{0n,W.Packed{ptr,S.count(xs),xs},W.BaseLocals{}}}}}}

# Local 3 holds the end. The first store of it stays below when a byte
# was dropped.
def ended(cut: Bool, e: Nat, +xs: List<&2,Nat>, +ptr: Nat) -> W.Locals:
  match cut:
    case False{}: W.SetAt{3n,W.Long{e},base(xs,ptr)}
    case True{}: W.SetAt{3n,W.Long{e},W.SetAt{3n,W.Long{S.count(xs)},base(xs,ptr)}}

# Local 4 holds the shift. A letter stores it again and moves the end.
def scaled(+l: Scan.Letter, at: Nat, ls: W.Locals) -> W.Locals:
  match l:
    case Scan.Absent{}: ls
    case other: W.SetAt{3n,W.Long{at},W.SetAt{4n,W.Long{Scan.shift(other)},ls}}

def locals(l: Scan.Letter, cut: Bool, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat) -> W.Locals:
  scaled(l,S.difference(64n,e,1n),
    W.SetAt{11n,W.Small{W.byte(xs,S.difference(64n,e,1n))},W.SetAt{6n,W.Long{S.difference(64n,e,1n)},
      W.SetAt{5n,W.DirectSlice{ptr,S.count(xs),xs},W.SetAt{4n,W.Long{0n},ended(cut,e,xs,ptr)}}}})

def finish(f: W.Flow, +e: Nat, ls: W.Locals, +xs: List<&2,Nat>, +ptr: Nat, +m: Nat, +limit: Nat) -> S.Value:
  waiting : W.Locals = W.SetAt{5n,W.Long{0n},W.SetAt{11n,W.Frame{0n},W.SetAt{3n,W.Region{ptr,0n,e,xs},
    W.SetAt{5n,W.DirectSlice{ptr,S.count(xs),xs},ls}}}}
  back = W.limited(P.last(reader()),W.leave(W.limited(P.after(reader()),W.leave(f),m,limit)),m,limit)
  outer(W.limited(judged(),W.leave(W.limited(P.following(caller()),W.resume(back,waiting),m,limit)),m,limit),m,limit)

def attempt(+k: Nat, +l: Scan.Letter, +cut: Bool, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  +ops = Edge.body(reader())
  +home : E.Home = E.Front{X.end(l,e)}
  finish(W.rounds(k,ops,W.scheduled(k,ops,E.ready(xs,ptr,home,0n,n,ls),E.holding(home,v),m),m),
    X.end(l,e),locals(l,cut,e,xs,ptr),xs,ptr,m,limit)

def stop(+l: Scan.Letter, +cut: Bool, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {attempt(0n,l,cut,e,xs,ptr,v,n,ls,m,limit) == X.trip(l,X.end(l,e),xs,v,n,S.Fault{}) : S.Value}:
  match l cut:
    case Scan.Absent{} False{}: {==}
    case Scan.Absent{} True{}: {==}
    case Scan.Kilo{} False{}: {==}
    case Scan.Kilo{} True{}: {==}
    case Scan.Mega{} False{}: {==}
    case Scan.Mega{} True{}: {==}
    case Scan.Giga{} False{}: {==}
    case Scan.Giga{} True{}: {==}
    case Scan.Tera{} False{}: {==}
    case Scan.Tera{} True{}: {==}

def next(+k: Nat, +l: Scan.Letter, +cut: Bool, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  attempt(k,l,cut,e,xs,ptr,E.moved(v),E.grown(n,E.digit(W.byte(xs,v))),
    E.advance(xs,ptr,E.Front{X.end(l,e)},0n,v,n,ls),m,limit)

def step(+k: Nat, +l: Scan.Letter, +cut: Bool, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {attempt(1n+k,l,cut,e,xs,ptr,v,n,ls,m,limit) ==
    X.trip(l,X.end(l,e),xs,v,n,next(k,l,cut,e,xs,ptr,v,n,ls,m,limit)) : S.Value}:
  match l cut:
    case Scan.Absent{} False{}: {==}
    case Scan.Absent{} True{}: {==}
    case Scan.Kilo{} False{}: {==}
    case Scan.Kilo{} True{}: {==}
    case Scan.Mega{} False{}: {==}
    case Scan.Mega{} True{}: {==}
    case Scan.Giga{} False{}: {==}
    case Scan.Giga{} True{}: {==}
    case Scan.Tera{} False{}: {==}
    case Scan.Tera{} True{}: {==}

# The loop inlined twice agrees with the source reader on the front of
# the text, for any amount of fuel.
def walk(+k: Nat, +l: Scan.Letter, +cut: Bool, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {attempt(k,l,cut,e,xs,ptr,v,n,ls,m,limit) == X.whole(m,l,X.end(l,e),
    D.trip(1n+k,S.Modulo{m},A.front(X.end(l,e),xs),S.word(0n),S.word(v),S.word(n))) : S.Value}:
  match k:
    case 0n:
      +len = X.end(l,e)
      %A.agree(0n,len,xs,0n,v,n,m) : {attempt(0n,l,cut,e,xs,ptr,v,n,ls,m,limit) == X.whole(m,l,len,_) : S.Value}
      %X.closed(l,len,xs,v,n,m,S.Fault{}) : {attempt(0n,l,cut,e,xs,ptr,v,n,ls,m,limit) == _ : S.Value}
      stop(l,cut,e,xs,ptr,v,n,ls,m,limit)
    case 1n+ +i:
      +len = X.end(l,e)
      +b = W.byte(xs,v)
      +tail = A.next(1n+i,A.front(len,xs),0n,v,n,b,m)
      %A.agree(1n+i,len,xs,0n,v,n,m) : {attempt(1n+i,l,cut,e,xs,ptr,v,n,ls,m,limit) == X.whole(m,l,len,_) : S.Value}
      %X.closed(l,len,xs,v,n,m,tail) : {attempt(1n+i,l,cut,e,xs,ptr,v,n,ls,m,limit) == _ : S.Value}
      %walk(i,l,cut,e,xs,ptr,E.moved(v),E.grown(n,E.digit(b)),E.advance(xs,ptr,E.Front{len},0n,v,n,ls),m,limit) :
        {attempt(1n+i,l,cut,e,xs,ptr,v,n,ls,m,limit) == X.trip(l,len,xs,v,n,_) : S.Value}
      step(i,l,cut,e,xs,ptr,v,n,ls,m,limit)

# The reader's locals when control first reaches its loop header.
def entry(+e: Nat, +xs: List<&2,Nat>, +ptr: Nat) -> W.Locals:
  +text : W.Slot = W.Region{ptr,0n,e,xs}
  W.SetAt{5n,W.Length{e},W.SetAt{8n,W.Address{ptr,0n,xs},W.SetAt{5n,text,W.SetAt{4n,W.Long{0n},
    W.SetAt{3n,W.Long{0n},W.SetAt{0n,text,W.SetAt{1n,W.Frame{0n},W.BaseLocals{}}}}}}}}

def loop(+l: Scan.Letter, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat, +m: Nat) -> W.Flow:
  +k = S.count(xs)
  +ops = Edge.body(reader())
  +home : E.Home = E.Front{X.end(l,e)}
  W.rounds(k,ops,W.scheduled(k,ops,E.ready(xs,ptr,home,0n,0n,entry(X.end(l,e),xs,ptr)),E.holding(home,0n),m),m)

def tail(+l: Scan.Letter, +cut: Bool, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat, +m: Nat) -> S.Value:
  run(ranged(),locals(l,cut,e,xs,ptr),m,1n+S.count(xs))

def first(+l: Scan.Letter, +cut: Bool, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat, +m: Nat, f: W.Flow) -> S.Value:
  Y.ranged(X.end(l,e),xs,finish(f,X.end(l,e),locals(l,cut,e,xs,ptr),xs,ptr,m,1n+S.count(xs)))

def entered(+l: Scan.Letter, +cut: Bool, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat, +m: Nat) ->
  {tail(l,cut,e,xs,ptr,m) == first(l,cut,e,xs,ptr,m,W.limited(W.End{},loop(l,e,xs,ptr,m),m,1n+S.count(xs))) : S.Value}:
  match l cut:
    case Scan.Absent{} False{}: {==}
    case Scan.Absent{} True{}: {==}
    case Scan.Kilo{} False{}: {==}
    case Scan.Kilo{} True{}: {==}
    case Scan.Mega{} False{}: {==}
    case Scan.Mega{} True{}: {==}
    case Scan.Giga{} False{}: {==}
    case Scan.Giga{} True{}: {==}
    case Scan.Tera{} False{}: {==}
    case Scan.Tera{} True{}: {==}

def source(+l: Scan.Letter, +e: Nat, +xs: List<&2,Nat>, +m: Nat) -> S.Value:
  Scan.ranged(S.Modulo{m},S.view(xs),S.word(X.end(l,e)),S.word(Scan.shift(l)))

def finished(+l: Scan.Letter, +cut: Bool, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat, +m: Nat) ->
  {tail(l,cut,e,xs,ptr,m) == source(l,e,xs,m) : S.Value}:
  +n = S.count(xs)
  +len = X.end(l,e)
  +go = tail(l,cut,e,xs,ptr,m)
  %Y.agree(m,l,len,xs) : {go == _ : S.Value}
  %walk(n,l,cut,e,xs,ptr,0n,0n,entry(len,xs,ptr),m,1n+n) : {go == Y.ranged(len,xs,_) : S.Value}
  %I.ended_with(loop(l,e,xs,ptr,m),m,1n+n) : {go == first(l,cut,e,xs,ptr,m,_) : S.Value}
  entered(l,cut,e,xs,ptr,m)

def letters(+cut: Bool, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat, +m: Nat) -> S.Value:
  Y.lettered(e,xs,tail(Scan.Kilo{},cut,e,xs,ptr,m),tail(Scan.Mega{},cut,e,xs,ptr,m),tail(Scan.Giga{},cut,e,xs,ptr,m),
    tail(Scan.Tera{},cut,e,xs,ptr,m),tail(Scan.Absent{},cut,e,xs,ptr,m))

def split(+cut: Bool, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat, +m: Nat) ->
  {run(trimmed(),ended(cut,e,xs,ptr),m,1n+S.count(xs)) == Y.trimmed(e,letters(cut,e,xs,ptr,m)) : S.Value}:
  match cut:
    case False{}: {==}
    case True{}: {==}

def part(+cut: Bool, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat, +m: Nat) -> S.Value:
  run(trimmed(),ended(cut,e,xs,ptr),m,1n+S.count(xs))

def begun(+xs: List<&2,Nat>, +ptr: Nat, +m: Nat) ->
  {W.span(T.code(),T.inputs(xs,ptr),m,0n) == Y.started(xs,part(True{},S.difference(64n,S.count(xs),1n),xs,ptr,m),
    part(False{},S.count(xs),xs,ptr,m)) : S.Value}:
  {==}

def suffix(+cut: Bool, +e: Nat, +xs: List<&2,Nat>, +ptr: Nat, +m: Nat) ->
  {part(cut,e,xs,ptr,m) == Scan.suffix(S.Modulo{m},S.view(xs),S.word(e)) : S.Value}:
  +go = part(cut,e,xs,ptr,m)
  +kilo = source(Scan.Kilo{},e,xs,m)
  +mega = source(Scan.Mega{},e,xs,m)
  +giga = source(Scan.Giga{},e,xs,m)
  +tera = source(Scan.Tera{},e,xs,m)
  %Y.suffix(m,e,xs) : {go == _ : S.Value}
  %finished(Scan.Kilo{},cut,e,xs,ptr,m) : {go == Y.trimmed(e,Y.lettered(e,xs,_,mega,giga,tera,source(Scan.Absent{},e,xs,m))) : S.Value}
  +a = tail(Scan.Kilo{},cut,e,xs,ptr,m)
  %finished(Scan.Mega{},cut,e,xs,ptr,m) : {go == Y.trimmed(e,Y.lettered(e,xs,a,_,giga,tera,source(Scan.Absent{},e,xs,m))) : S.Value}
  +b = tail(Scan.Mega{},cut,e,xs,ptr,m)
  %finished(Scan.Giga{},cut,e,xs,ptr,m) : {go == Y.trimmed(e,Y.lettered(e,xs,a,b,_,tera,source(Scan.Absent{},e,xs,m))) : S.Value}
  +c = tail(Scan.Giga{},cut,e,xs,ptr,m)
  %finished(Scan.Tera{},cut,e,xs,ptr,m) : {go == Y.trimmed(e,Y.lettered(e,xs,a,b,c,_,source(Scan.Absent{},e,xs,m))) : S.Value}
  +d = tail(Scan.Tera{},cut,e,xs,ptr,m)
  %finished(Scan.Absent{},cut,e,xs,ptr,m) : {go == Y.trimmed(e,Y.lettered(e,xs,a,b,c,d,_)) : S.Value}
  split(cut,e,xs,ptr,m)

def whole(+xs: List<&2,Nat>, +ptr: Nat, +m: Nat) ->
  {W.span(T.code(),T.inputs(xs,ptr),m,0n) == Scan.size(S.Modulo{m},S.view(xs)) : S.Value}:
  +n = S.count(xs)
  +at = S.difference(64n,n,1n)
  +go = W.span(T.code(),T.inputs(xs,ptr),m,0n)
  %Y.size(m,xs) : {go == _ : S.Value}
  %suffix(True{},at,xs,ptr,m) : {go == Y.started(xs,_,Scan.suffix(S.Modulo{m},S.view(xs),S.word(n))) : S.Value}
  %suffix(False{},n,xs,ptr,m) : {go == Y.started(xs,part(True{},at,xs,ptr,m),_) : S.Value}
  begun(xs,ptr,m)
