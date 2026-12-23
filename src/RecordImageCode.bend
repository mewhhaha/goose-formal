import Base
import ./ByteCallCode.bend as C
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# One level of the record-image question. The byte-record query and the
# question about the next type stay open: the proof uses only what the
# two calls return.
def main() -> W.Code:
  A.body(T.code())

def callee(b: W.Code,c: W.Code) -> W.Code:
  match c:
    case W.Call{i,n,_,t}: W.Call{i,n,b,t}
    case _: W.End{}

def answer(next: W.Code,c: W.Code) -> W.Code:
  match c:
    case W.If32{yes,_,t}: W.If32{yes,next,t}
    case _: W.End{}

def other(c: W.Code) -> W.Code:
  match c:
    case W.If32{_,no,_}: no
    case _: W.End{}

# The tests that can settle the answer without the cache.
def early() -> W.Code:
  A.block(0n,main())

def calling(+k: Nat,+c: W.Code,b: W.Code) -> W.Code:
  A.take(k,c,callee(b,A.after(k,c)))

def asking(b: W.Code) -> W.Code:
  calling(2n,other(A.after(4n,early())),b)

def head(b: W.Code) -> W.Code:
  A.take(4n,early(),answer(asking(b),A.after(4n,early())))

def cache() -> W.Code:
  A.take(12n,A.after(1n,main()),W.End{})

def settling() -> W.Code:
  A.block(93n,main())

def array(set: W.Code) -> W.Code:
  A.take(80n,A.after(13n,main()),W.Block{calling(60n,settling(),set),W.End{}})

def image() -> W.Code:
  A.take(7n,A.after(94n,main()),W.End{})

def deeper(child: W.Code) -> W.Code:
  calling(3n,other(A.after(101n,main())),child)

def saving(set: W.Code) -> W.Code:
  callee(set,A.after(102n,main()))

def pending(set: W.Code,c: W.Code) -> W.Code:
  match c:
    case W.If32{yes,no,_}: W.If32{yes,no,saving(set)}
    case _: W.End{}

def storing(set: W.Code,child: W.Code) -> W.Code:
  answer(deeper(child),pending(set,A.after(101n,main())))

def written(c: W.Code) -> W.Code:
  match c:
    case W.Call{_,_,b,_}: b
    case _: W.End{}

def setter() -> W.Code:
  written(A.after(102n,main()))

def body(b: W.Code,+set: W.Code,child: W.Code) -> W.Code:
  J.emit(J.prefix(W.Block{head(b),W.End{}}),J.emit(J.prefix(cache()),J.emit(J.prefix(array(set)),J.emit(J.prefix(image()),
    storing(set,child)))))

def level(b: W.Code,set: W.Code,child: W.Code) -> W.Code:
  A.swap(0n,T.code(),body(b,set,child))

def program(+depth: Nat,+visits: Nat) -> W.Code:
  W.embedded(T.code(),T.queries(),1n+depth,visits)

def query(xs: List<&2,List<&2,Nat>>) -> W.Code:
  C.whole(W.unroll(1n+S.rows(xs),C.ops()))

def linked(+depth: Nat,+visits: Nat,+child: W.Code) ->
  {W.relink_as(program(depth,visits),T.recursion(),2n,child,visits) == level(C.whole(W.unroll(visits,C.ops())),setter(),child) : W.Code}:
  {==}

# What the caller sees, given the flow of each part of the body.
def done(+xs: List<&2,List<&2,Nat>>,f: W.Flow,m: Nat) -> S.Value:
  C.observe(xs,W.exec(A.after(1n,T.code()),W.leave(f),m))

def stored(+xs: List<&2,List<&2,Nat>>,+set: W.Code,+child: W.Code,f: W.Flow,+m: Nat) -> S.Value:
  done(xs,W.exec(storing(set,child),f,m),m)

def imaged(+xs: List<&2,List<&2,Nat>>,+set: W.Code,+child: W.Code,f: W.Flow,+m: Nat) -> S.Value:
  stored(xs,set,child,W.exec(image(),f,m),m)

def sorted(+xs: List<&2,List<&2,Nat>>,+set: W.Code,+child: W.Code,f: W.Flow,+m: Nat) -> S.Value:
  imaged(xs,set,child,W.exec(array(set),f,m),m)

def cached(+xs: List<&2,List<&2,Nat>>,+set: W.Code,+child: W.Code,f: W.Flow,+m: Nat) -> S.Value:
  sorted(xs,set,child,W.exec(cache(),f,m),m)

# Only the selected path of a part matters to the parts after it.
def seen(+xs: List<&2,List<&2,Nat>>,f: W.Flow) -> {C.observe(xs,f) == C.observe(xs,G.path(f)) : S.Value}:
  match f:
    case W.Fork{True{},x,y}: seen(xs,x)
    case W.Fork{False{},x,y}: seen(xs,y)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def same(+xs: List<&2,List<&2,Nat>>,+f: W.Flow,+g: W.Flow,ok: {G.path(f) == G.path(g) : W.Flow}) ->
  {C.observe(xs,f) == C.observe(xs,g) : S.Value}:
  %Equal.sym(S.Value,C.observe(xs,g),C.observe(xs,G.path(g)),seen(xs,g)) : {C.observe(xs,f) == _ : S.Value}
  %ok : {C.observe(xs,f) == C.observe(xs,_) : S.Value}
  seen(xs,f)

def joined(+code: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,ok: {G.path(f) == G.path(g) : W.Flow}) ->
  {G.path(W.exec(code,f,m)) == G.path(W.exec(code,g,m)) : W.Flow}:
  %Equal.sym(W.Flow,G.path(W.exec(code,g,m)),G.path(W.exec(code,G.path(g),m)),G.through(code,g,m)) :
    {G.path(W.exec(code,f,m)) == _ : W.Flow}
  %ok : {G.path(W.exec(code,f,m)) == G.path(W.exec(code,_,m)) : W.Flow}
  G.through(code,f,m)

def left(+f: W.Flow,+g: W.Flow,ok: {G.path(f) == G.path(g) : W.Flow}) ->
  {G.path(W.leave(f)) == G.path(W.leave(g)) : W.Flow}:
  %Equal.sym(W.Flow,G.path(W.leave(g)),G.path(W.leave(G.path(g))),G.leaving(g)) : {G.path(W.leave(f)) == _ : W.Flow}
  G.leave(f,G.path(g),ok)

def finished(+xs: List<&2,List<&2,Nat>>,+f: W.Flow,+g: W.Flow,+m: Nat,ok: {G.path(f) == G.path(g) : W.Flow}) ->
  {done(xs,f,m) == done(xs,g,m) : S.Value}:
  +end = A.after(1n,T.code())
  same(xs,W.exec(end,W.leave(f),m),W.exec(end,W.leave(g),m),joined(end,W.leave(f),W.leave(g),m,left(f,g,ok)))

def putting(+xs: List<&2,List<&2,Nat>>,+set: W.Code,+child: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,ok: {G.path(f) == G.path(g) : W.Flow}) ->
  {stored(xs,set,child,f,m) == stored(xs,set,child,g,m) : S.Value}:
  +c = storing(set,child)
  finished(xs,W.exec(c,f,m),W.exec(c,g,m),m,joined(c,f,g,m,ok))

def imaging(+xs: List<&2,List<&2,Nat>>,+set: W.Code,+child: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,ok: {G.path(f) == G.path(g) : W.Flow}) ->
  {imaged(xs,set,child,f,m) == imaged(xs,set,child,g,m) : S.Value}:
  putting(xs,set,child,W.exec(image(),f,m),W.exec(image(),g,m),m,joined(image(),f,g,m,ok))

def sorting(+xs: List<&2,List<&2,Nat>>,+set: W.Code,+child: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,ok: {G.path(f) == G.path(g) : W.Flow}) ->
  {sorted(xs,set,child,f,m) == sorted(xs,set,child,g,m) : S.Value}:
  imaging(xs,set,child,W.exec(array(set),f,m),W.exec(array(set),g,m),m,joined(array(set),f,g,m,ok))

def caching(+xs: List<&2,List<&2,Nat>>,+set: W.Code,+child: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,ok: {G.path(f) == G.path(g) : W.Flow}) ->
  {cached(xs,set,child,f,m) == cached(xs,set,child,g,m) : S.Value}:
  sorting(xs,set,child,W.exec(cache(),f,m),W.exec(cache(),g,m),m,joined(cache(),f,g,m,ok))

# Run the parts one after the other.
def split(+xs: List<&2,List<&2,Nat>>,+b: W.Code,+set: W.Code,+child: W.Code,+ls: W.Locals,+st: W.State,+m: Nat) ->
  {C.observe(xs,W.exec(level(b,set,child),W.Run{ls,W.EmptyStack{},st},m)) ==
   cached(xs,set,child,W.exec(W.Block{head(b),W.End{}},W.Run{ls,W.EmptyStack{},st},m),m) : S.Value}:
  +f : W.Flow = W.Run{ls,W.EmptyStack{},st}
  +one : W.Code = W.Block{head(b),W.End{}}
  +a = W.exec(one,f,m)
  +c = W.exec(cache(),a,m)
  +d = W.exec(array(set),c,m)
  +whole = done(xs,W.exec(body(b,set,child),f,m),m)
  +t3 = J.emit(J.prefix(image()),storing(set,child))
  +t2 = J.emit(J.prefix(array(set)),t3)
  +t1 = J.emit(J.prefix(cache()),t2)
  %J.compose(J.prefix(image()),storing(set,child),d,m) : {whole == done(xs,_,m) : S.Value}
  %J.compose(J.prefix(array(set)),t3,c,m) : {whole == done(xs,_,m) : S.Value}
  %J.compose(J.prefix(cache()),t2,a,m) : {whole == done(xs,_,m) : S.Value}
  %J.compose(J.prefix(one),t1,f,m) : {whole == done(xs,_,m) : S.Value}
  {==}
