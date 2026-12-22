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

def dispatch() -> W.Code:
  A.block(48n,main())

def array(child: W.Code) -> W.Code:
  W.relink_as(A.body(dispatch()),T.recursion(),3n,child,0n)

def fields() -> W.Code:
  A.body(A.block(1n,dispatch()))

def variants() -> W.Code:
  A.body(A.block(1n,A.block(1n,dispatch())))

def items() -> W.Code:
  A.block(1n,A.block(1n,A.block(1n,dispatch())))

def ops(mode: Nat) -> W.Code:
  match mode:
    case 0n: A.body(A.block(76n,fields()))
    case 1n: A.body(A.block(76n,variants()))
    case _: A.body(A.block(24n,items()))

def index(c: W.Code) -> W.Immediate:
  match c:
    case W.Call{i,_,_,_}: i
    case _: T.recursion()

def target() -> W.Immediate:
  index(A.after(2n,A.block(11n,main())))

def call(query: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{1n},W.Call{target(),2n,query,A.after(3n,A.block(11n,main()))}}}

def image(+d: Nat,+n: Nat) -> W.Code:
  X.whole(D.linked(d,n),I.linked(d,n))

# Recursive clone calls always inherit the image query's original budgets.
def original(query: W.Code) -> W.Code:
  A.swap(0n,T.code(),A.swap(11n,main(),call(query)))

def embedded(+d: Nat,+n: Nat) ->
  {W.embedded(T.code(),T.queries(),d,n) == original(image(d,n)) : W.Code}:
  %X.linked(d,n) : {W.embedded(T.code(),T.queries(),d,n) == original(_) : W.Code}
  {==}

def body(mode: Nat,child: W.Code) -> W.Code:
  W.relink_as(ops(mode),T.recursion(),3n,child,0n)

def step(mode: Nat,child: W.Code,next: W.Code) -> W.Code:
  W.rewind(body(mode,child),next)

def scan(mode: Nat,loop: W.Code) -> W.Code:
  match mode:
    case 0n: A.swap(76n,fields(),W.Block{loop,W.End{}})
    case 1n: A.swap(76n,variants(),W.Block{loop,W.End{}})
    case _: A.swap(24n,items(),W.Block{loop,W.End{}})

def cases(child: W.Code,a: W.Code,b: W.Code,c: W.Code) -> W.Code:
  last : W.Code = W.Block{scan(1n,b),W.Block{scan(2n,c),W.End{}}}
  pair : W.Code = W.Block{scan(0n,a),W.Block{last,W.End{}}}
  W.Block{array(child),W.Block{pair,W.End{}}}

def aggregate(child: W.Code,a: W.Code,b: W.Code,c: W.Code) -> W.Code:
  A.take(35n,A.after(13n,main()),W.Block{cases(child,a,b,c),W.End{}})

def inner(query: W.Code,child: W.Code,a: W.Code,b: W.Code,c: W.Code) -> W.Code:
  A.swap(48n,A.swap(11n,main(),call(query)),cases(child,a,b,c))

def whole(query: W.Code,child: W.Code,a: W.Code,b: W.Code,c: W.Code) -> W.Code:
  A.swap(0n,T.code(),inner(query,child,a,b,c))

def relink(+query: W.Code,+links: Nat,+child: W.Code) ->
  {W.relink_as(original(query),T.recursion(),3n,child,links) ==
   whole(query,child,W.unroll(links,body(0n,child)),W.unroll(links,body(1n,child)),
    W.unroll(links,body(2n,child))) : W.Code}:
  {==}

# Every query has at least one visit in a linked schedule. The array
# branch takes its child directly from that visit, with no cursor step.
def build(s: S.Schedule,+mode: Nat,+query: W.Code,direct: Bool) -> W.Code:
  match s:
    case S.Query{+fields}:
      whole(query,build(fields,1n,query,True{}),build(fields,0n,query,False{}),
        build(fields,1n,query,False{}),build(fields,2n,query,False{}))
    case S.Visit{+head,rest}:
      +child = build(head,1n,query,False{})
      Bool.pick(W.Code,direct,child,step(mode,child,build(rest,mode,query,False{})))
    case _: W.exhausted()

def code(s: S.Schedule,mode: Nat,query: W.Code) -> W.Code:
  build(s,mode,query,False{})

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

def linked(depth: Nat,n: Nat,query: W.Code) -> W.Code:
  W.descend_as(depth,1n+n,T.recursion(),3n,original(query))

def descent(depth: Nat,+n: Nat,+query: W.Code) ->
  {code(S.schedule(depth,1n+n),1n,query) == linked(depth,n,query) : W.Code}:
  match depth:
    case 0n: {==}
    case 1n++depth:
      +links : Nat = 1n+n
      +s = S.schedule(depth,links)
      +fields = S.passes(links,s)
      +child = linked(depth,n,query)
      +ok = descent(depth,n,query)
      +a = code(fields,0n,query)
      +b = code(fields,1n,query)
      +c = code(fields,2n,query)
      +x = W.unroll(links,body(0n,child))
      +y = W.unroll(links,body(1n,child))
      +z = W.unroll(links,body(2n,child))
      %Equal.sym(W.Code,linked(1n+depth,n,query),whole(query,child,x,y,z),relink(query,links,child)) :
        {whole(query,code(s,1n,query),a,b,c) == _ : W.Code}
      %ok : {whole(query,code(s,1n,query),a,b,c) == whole(query,_,x,y,z) : W.Code}
      %visits(links,s,0n,query,child,ok) : {whole(query,code(s,1n,query),a,b,c) == whole(query,code(s,1n,query),_,y,z) : W.Code}
      %visits(links,s,1n,query,child,ok) : {whole(query,code(s,1n,query),a,b,c) == whole(query,code(s,1n,query),a,_,z) : W.Code}
      %visits(links,s,2n,query,child,ok) : {whole(query,code(s,1n,query),a,b,c) == whole(query,code(s,1n,query),a,b,_) : W.Code}
      {==}

def schedule(+d: Nat,+n: Nat,+depth: Nat) ->
  {code(S.schedule(depth,1n+n),1n,image(d,1n+n)) ==
   W.descend_as(depth,1n+n,T.recursion(),3n,W.embedded(T.code(),T.queries(),d,1n+n)) : W.Code}:
  %Equal.sym(W.Code,W.embedded(T.code(),T.queries(),d,1n+n),original(image(d,1n+n)),embedded(d,1n+n)) :
    {code(S.schedule(depth,1n+n),1n,image(d,1n+n)) == W.descend_as(depth,1n+n,T.recursion(),3n,_) : W.Code}
  descent(depth,n,image(d,1n+n))
