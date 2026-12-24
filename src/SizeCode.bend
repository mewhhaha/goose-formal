import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./Target.bend as T

def main() -> W.Code:
  A.body(T.cc_size_class_body())

def branch() -> W.Code:
  A.block(44n,main())

def seven() -> W.Code:
  A.block(1n,branch())

def five() -> W.Code:
  A.block(1n,seven())

def fields() -> W.Code:
  A.block(1n,five())

def ops() -> W.Code:
  A.body(A.block(5n,fields()))

# The only changes here are those made by the regular recursive linker.
# Replace the loop with one block (for its original label) inside the
# break block. The equality below also checks every surrounding step.
def whole(loop: W.Code) -> W.Code:
  f = A.swap(5n,fields(),W.Block{loop,W.End{}})
  b = A.swap(1n,branch(),A.swap(1n,seven(),A.swap(1n,five(),f)))
  A.swap(0n,T.cc_size_class_body(),A.swap(44n,main(),b))

def body(child: W.Code) -> W.Code:
  W.relink(ops(),T.cc_size_class_index(),child,0n)

def step(child: W.Code,next: W.Code) -> W.Code:
  W.rewind(body(child),next)

def relink(+links: Nat,+child: W.Code) ->
  {W.relink(T.cc_size_class_body(),T.cc_size_class_index(),child,links) ==
   whole(W.unroll(links,body(child))) : W.Code}:
  {==}

def code(s: S.Schedule) -> W.Code:
  match s:
    case S.Query{fields}: whole(code(fields))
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
  W.descend(n,links,T.cc_size_class_index(),T.cc_size_class_body())

def schedule(n: Nat,+links: Nat) ->
  {code(S.schedule(n,links)) == linked(n,links) : W.Code}:
  match n:
    case 0n: {==}
    case 1n++n:
      +child = linked(n,links)
      +fields = S.passes(links,S.schedule(n,links))
      %Equal.sym(W.Code,linked(1n+n,links),whole(W.unroll(links,body(child))),relink(links,child)) :
        {whole(code(fields)) == _ : W.Code}
      %visits(links,S.schedule(n,links),child,schedule(n,links)) :
        {whole(code(fields)) == whole(_) : W.Code}
      {==}
