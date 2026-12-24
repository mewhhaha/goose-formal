import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./Target.bend as T

def main() -> W.Code:
  A.body(T.cc_relative_fields_body())

# The reference test leaves this block directly. Its remaining part
# selects the array arm or the scan of a declaration's first links.
def decision() -> W.Code:
  A.block(53n,main())

def cases() -> W.Code:
  A.body(A.after(1n,decision()))

def array(child: W.Code) -> W.Code:
  W.relink_as(A.body(cases()),T.cc_relative_fields_index(),3n,child,0n)

def scan() -> W.Code:
  A.after(1n,cases())

def ops() -> W.Code:
  A.body(A.block(5n,scan()))

def body(child: W.Code) -> W.Code:
  W.relink_as(ops(),T.cc_relative_fields_index(),3n,child,0n)

def step(child: W.Code,next: W.Code) -> W.Code:
  W.rewind(body(child),next)

def fields(loop: W.Code) -> W.Code:
  A.swap(5n,scan(),W.Block{loop,W.End{}})

def choice(child: W.Code,loop: W.Code) -> W.Code:
  A.take(1n,decision(),W.Block{W.Block{array(child),fields(loop)},W.End{}})

def whole(child: W.Code,loop: W.Code) -> W.Code:
  A.swap(0n,T.cc_relative_fields_body(),A.swap(53n,main(),choice(child,loop)))

def relink(+links: Nat,+child: W.Code) ->
  {W.relink_as(T.cc_relative_fields_body(),T.cc_relative_fields_index(),3n,child,links) == whole(child,W.unroll(links,body(child))) : W.Code}:
  {==}

# Every query has at least one visit in a linked schedule. The array
# arm takes its child directly from that visit, with no cursor step.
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
  W.descend_as(depth,1n+n,T.cc_relative_fields_index(),3n,T.cc_relative_fields_body())

def schedule(depth: Nat,+n: Nat) ->
  {code(S.schedule(depth,1n+n)) == linked(depth,n) : W.Code}:
  match depth:
    case 0n: {==}
    case 1n++depth:
      +links : Nat = 1n+n
      +s = S.schedule(depth,links)
      +fields = S.passes(links,s)
      +child = linked(depth,n)
      +ok = schedule(depth,n)
      +a = code(fields)
      +x = W.unroll(links,body(child))
      %Equal.sym(W.Code,linked(1n+depth,n),whole(child,x),relink(links,child)) : {whole(code(s),a) == _ : W.Code}
      %ok : {whole(code(s),a) == whole(_,x) : W.Code}
      %visits(links,s,child,ok) : {whole(code(s),a) == whole(code(s),_) : W.Code}
      {==}
