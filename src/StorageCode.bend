import Base
import ./CodeSplit.bend as A
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# The optimized query is one labelled body: entry and cache read, the
# four kind tests, then the cache write. Only the kind tests recurse.
def main() -> W.Code:
  A.body(T.cc_fixed_storage_body())

def dispatch() -> W.Code:
  A.block(46n,main())

def other() -> W.Code:
  A.block(1n,A.block(1n,dispatch()))

def fields() -> W.Code:
  A.block(1n,other())

def scan() -> W.Code:
  A.block(6n,fields())

# An array asks for its element and never touches the field cursor.
def array(child: W.Code) -> W.Code:
  W.relink_as(A.body(other()),T.cc_fixed_storage_index(),2n,child,0n)

def body(child: W.Code) -> W.Code:
  W.relink_as(A.body(scan()),T.cc_fixed_storage_index(),2n,child,0n)

def step(child: W.Code,next: W.Code) -> W.Code:
  W.rewind(body(child),next)

def rest(loop: W.Code) -> W.Code:
  A.swap(6n,fields(),W.Block{loop,W.End{}})

def cases(child: W.Code,loop: W.Code) -> W.Code:
  last : W.Code = W.Block{array(child),W.Block{rest(loop),W.End{}}}
  A.swap(1n,dispatch(),A.swap(1n,A.block(1n,dispatch()),last))

def inner(child: W.Code,loop: W.Code) -> W.Code:
  A.swap(46n,main(),cases(child,loop))

def whole(child: W.Code,loop: W.Code) -> W.Code:
  A.swap(0n,T.cc_fixed_storage_body(),inner(child,loop))

def relink(+links: Nat,+child: W.Code) ->
  {W.relink_as(T.cc_fixed_storage_body(),T.cc_fixed_storage_index(),2n,child,links) ==
   whole(child,W.unroll(links,body(child))) : W.Code}:
  {==}

# An array takes its child from the first visit of the field schedule,
# so both callers of a query share one budget.
def build(s: S.Schedule,direct: Bool) -> W.Code:
  match s:
    case S.Query{+fields}: whole(build(fields,True{}),build(fields,False{}))
    case S.Visit{+head,rest}:
      +child = build(head,False{})
      Bool.pick(W.Code,direct,child,step(child,build(rest,False{})))
    case _: W.exhausted()

def code(s: S.Schedule) -> W.Code:
  build(s,False{})

def visits(n: Nat,+s: S.Schedule,+child: W.Code,+ok: {code(s) == child : W.Code}) ->
  {code(S.passes(n,s)) == W.unroll(n,body(child)) : W.Code}:
  match n:
    case 0n: {==}
    case 1n++n:
      +rest = code(S.passes(n,s))
      %ok : {step(code(s),rest) == step(_,W.unroll(n,body(child))) : W.Code}
      %visits(n,s,child,ok) : {step(code(s),rest) == step(code(s),_) : W.Code}
      {==}

def linked(depth: Nat,n: Nat) -> W.Code:
  W.descend(depth,1n+n,T.cc_fixed_storage_index(),T.cc_fixed_storage_body())

def descent(depth: Nat,+n: Nat) -> {code(S.schedule(depth,1n+n)) == linked(depth,n) : W.Code}:
  match depth:
    case 0n: {==}
    case 1n++depth:
      +links : Nat = 1n+n
      +s = S.schedule(depth,links)
      +child = linked(depth,n)
      +ok = descent(depth,n)
      +a = code(S.passes(links,s))
      +x = W.unroll(links,body(child))
      %Equal.sym(W.Code,linked(1n+depth,n),whole(child,x),relink(links,child)) : {whole(code(s),a) == _ : W.Code}
      %ok : {whole(code(s),a) == whole(_,x) : W.Code}
      %visits(links,s,child,ok) : {whole(code(s),a) == whole(code(s),_) : W.Code}
      {==}
