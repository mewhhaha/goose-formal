import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./Target.bend as T

def main() -> W.Code:
  A.block(2n,T.cc_image_fields_body())

def ops() -> W.Code:
  A.body(A.block(38n,main()))

def body(child: W.Code) -> W.Code:
  W.relink(ops(),T.cc_image_fields_index(),child,0n)

def step(child: W.Code,tail: W.Code) -> W.Code:
  W.rewind(body(child),tail)

def region(child: W.Code,loop: W.Code) -> W.Code:
  A.swap(38n,W.relink(main(),T.cc_image_fields_index(),child,0n),W.Block{loop,W.End{}})

def whole(child: W.Code,loop: W.Code) -> W.Code:
  A.swap(2n,T.cc_image_fields_body(),region(child,loop))

def relink(+links: Nat,+child: W.Code) ->
  {W.relink(T.cc_image_fields_body(),T.cc_image_fields_index(),child,links) ==
   whole(child,W.unroll(links,body(child))) : W.Code}:
  {==}

# The first visit of a query holds its direct array child. Only the
# remaining visits represent the field loop. Every child gets both.
def code(s: S.Schedule) -> W.Code:
  match s:
    case S.Query{S.Visit{head,rest}}: whole(code(head),code(rest))
    case S.Visit{head,rest}: step(code(head),code(rest))
    case _: W.exhausted()

def visits(n: Nat,+s: S.Schedule,+child: W.Code,+ok: {code(s) == child : W.Code}) ->
  {code(S.passes(n,s)) == W.unroll(n,body(child)) : W.Code}:
  match n:
    case 0n: {==}
    case 1n++n:
      %ok : {step(code(s),code(S.passes(n,s))) == step(_,W.unroll(n,body(child))) : W.Code}
      %visits(n,s,child,ok) : {step(code(s),code(S.passes(n,s))) == step(code(s),_) : W.Code}
      {==}

def linked(n: Nat,+links: Nat) -> W.Code:
  W.descend(n,links,T.cc_image_fields_index(),T.cc_image_fields_body())

def schedule(n: Nat,+links: Nat) ->
  {code(S.schedule(n,1n+links)) == linked(n,links) : W.Code}:
  match n:
    case 0n: {==}
    case 1n++n:
      +child = linked(n,links)
      +sub = S.schedule(n,1n+links)
      +fields = S.passes(links,sub)
      +ih = schedule(n,links)
      %Equal.sym(W.Code,linked(1n+n,links),whole(child,W.unroll(links,body(child))),relink(links,child)) :
        {whole(code(sub),code(fields)) == _ : W.Code}
      %ih : {whole(code(sub),code(fields)) == whole(_,W.unroll(links,body(child))) : W.Code}
      %visits(links,sub,child,ih) : {whole(code(sub),code(fields)) == whole(code(sub),_) : W.Code}
      {==}
