import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./Target.bend as T
import ./SizeCode.bend as D
import ./ImageCode.bend as I
import ./ImageTypeCode.bend as X

def main() -> W.Code:
  A.body(T.code())

def choice() -> W.Code:
  A.block(4n,main())

def dispatch() -> W.Code:
  A.block(32n,choice())

def array() -> W.Code:
  A.body(dispatch())

def fields() -> W.Code:
  A.body(A.block(1n,dispatch()))

def items() -> W.Code:
  A.body(A.block(1n,A.block(1n,dispatch())))

def variants() -> W.Code:
  A.block(1n,A.block(1n,A.block(1n,dispatch())))

def ops(mode: Nat) -> W.Code:
  match mode:
    case 0n: A.body(A.block(74n,fields()))
    case 1n: A.body(A.block(22n,items()))
    case _: A.body(A.block(74n,variants()))

def index(c: W.Code) -> W.Immediate:
  match c:
    case W.Call{i,_,_,_}: i
    case _: T.recursion()

def target() -> W.Immediate:
  index(A.after(2n,A.body(choice())))

def call(query: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{1n},W.Call{target(),2n,query,A.after(3n,A.body(choice()))}}}

def image(+d: Nat,+n: Nat) -> W.Code:
  X.whole(D.linked(d,n),I.linked(d,n))

# The image calculation is linked once using the original table bounds.
# Recursive width queries inherit this same code, even at smaller depths.
def original(query: W.Code) -> W.Code:
  A.swap(0n,T.code(),A.swap(4n,main(),A.swap(0n,choice(),call(query))))

def embedded(+d: Nat,+n: Nat) ->
  {W.embedded(T.code(),T.queries(),d,n) == original(image(d,n)) : W.Code}:
  %X.linked(d,n) : {W.embedded(T.code(),T.queries(),d,n) == original(_) : W.Code}
  {==}

def body(mode: Nat,child: W.Code) -> W.Code:
  W.relink(ops(mode),T.recursion(),child,0n)

def step(mode: Nat,child: W.Code,next: W.Code) -> W.Code:
  W.rewind(body(mode,child),next)

# Each of the three paths has a break block around the loop's label.
def scan(mode: Nat,loop: W.Code) -> W.Code:
  match mode:
    case 0n: A.swap(74n,fields(),W.Block{loop,W.End{}})
    case 1n: A.swap(22n,items(),W.Block{loop,W.End{}})
    case _: A.swap(74n,variants(),W.Block{loop,W.End{}})

def cases(a: W.Code,b: W.Code,c: W.Code) -> W.Code:
  last : W.Code = W.Block{scan(1n,b),W.Block{scan(2n,c),W.End{}}}
  pair : W.Code = W.Block{scan(0n,a),W.Block{last,W.End{}}}
  W.Block{array(),W.Block{pair,W.End{}}}

def branch(query: W.Code,a: W.Code,b: W.Code,c: W.Code) -> W.Code:
  A.swap(32n,A.swap(0n,choice(),call(query)),cases(a,b,c))

def whole(query: W.Code,a: W.Code,b: W.Code,c: W.Code) -> W.Code:
  A.swap(0n,T.code(),A.swap(4n,main(),branch(query,a,b,c)))

def relink(+query: W.Code,+links: Nat,+child: W.Code) ->
  {W.relink(original(query),T.recursion(),child,links) ==
   whole(query,W.unroll(links,body(0n,child)),W.unroll(links,body(1n,child)),
    W.unroll(links,body(2n,child))) : W.Code}:
  {==}

def code(s: S.Schedule,+mode: Nat,+query: W.Code) -> W.Code:
  match s:
    case S.Query{+fields}:
      whole(query,code(fields,0n,query),code(fields,1n,query),code(fields,2n,query))
    case S.Visit{head,rest}: step(mode,code(head,1n,query),code(rest,mode,query))
    case _: W.exhausted()

def visits(n: Nat,+s: S.Schedule,+mode: Nat,+query: W.Code,+child: W.Code,
           +ok: {code(s,1n,query) == child : W.Code}) ->
  {code(S.passes(n,s),mode,query) == W.unroll(n,body(mode,child)) : W.Code}:
  match n:
    case 0n: {==}
    case 1n++n:
      +rest = code(S.passes(n,s),mode,query)
      %ok : {step(mode,code(s,1n,query),rest) == step(mode,_,W.unroll(n,body(mode,child))) : W.Code}
      %visits(n,s,mode,query,child,ok) : {step(mode,code(s,1n,query),rest) == step(mode,code(s,1n,query),_) : W.Code}
      {==}

def linked(n: Nat,links: Nat,query: W.Code) -> W.Code:
  W.descend(n,links,T.recursion(),original(query))

def descent(n: Nat,+links: Nat,+query: W.Code) ->
  {code(S.schedule(n,links),1n,query) == linked(n,links,query) : W.Code}:
  match n:
    case 0n: {==}
    case 1n++n:
      +s = S.schedule(n,links)
      +fields = S.passes(links,s)
      +child = linked(n,links,query)
      +ok = descent(n,links,query)
      +a = code(fields,0n,query)
      +b = code(fields,1n,query)
      +c = code(fields,2n,query)
      +x = W.unroll(links,body(0n,child))
      +y = W.unroll(links,body(1n,child))
      +z = W.unroll(links,body(2n,child))
      %Equal.sym(W.Code,linked(1n+n,links,query),whole(query,x,y,z),relink(query,links,child)) :
        {whole(query,a,b,c) == _ : W.Code}
      %visits(links,s,0n,query,child,ok) : {whole(query,a,b,c) == whole(query,_,y,z) : W.Code}
      %visits(links,s,1n,query,child,ok) : {whole(query,a,b,c) == whole(query,a,_,z) : W.Code}
      %visits(links,s,2n,query,child,ok) : {whole(query,a,b,c) == whole(query,a,b,_) : W.Code}
      {==}

def schedule(+d: Nat,+n: Nat) ->
  {code(S.schedule(d,n),1n,image(d,n)) == W.descend(d,n,T.recursion(),W.embedded(T.code(),T.queries(),d,n)) : W.Code}:
  %Equal.sym(W.Code,W.embedded(T.code(),T.queries(),d,n),original(image(d,n)),embedded(d,n)) :
    {code(S.schedule(d,n),1n,image(d,n)) == W.descend(d,n,T.recursion(),_) : W.Code}
  descent(d,n,image(d,n))
