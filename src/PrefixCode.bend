import Base
import ./CodeSplit.bend as A
import ./Wasm.bend as W
import ./Target.bend as T
import ./Semantics.bend as V
import ./SizeCode.bend as S
import ./ImageCode.bend as I
import ./ImageTypeCode.bend as Y

# Expand the nested size and image queries independently of the
# prefix recursion. The self-call marker only occurs in the raw quote.
def nested(d: Nat,n: Nat) -> W.Code:
  W.embedded(T.code(),T.queries(),d,n)

def image(+d: Nat,+n: Nat) -> W.Code:
  Y.whole(S.linked(d,n),I.linked(d,n))

def image_index() -> W.Immediate:
  W.Groups{110n,21n}

def caller(+d: Nat,+n: Nat,+child: W.Code,+visits: Nat) -> W.Code:
  W.relink(nested(d,n),T.recursion(),child,visits)

def main() -> W.Code:
  A.body(T.code())

def loop(code: W.Code) -> W.Code:
  A.after(53n,A.block(41n,A.block(15n,A.body(code))))

def fields(code: W.Code) -> W.Code:
  A.body(A.body(loop(code)))

def ops() -> W.Code:
  fields(T.code())

def guard() -> W.Code:
  A.block(37n,ops())

def first() -> W.Code:
  A.body(A.block(15n,guard()))

def second() -> W.Code:
  A.after(1n,A.block(15n,guard()))

def left(size: W.Code,image: W.Code) -> W.Code:
  last : W.Code = W.Call{image_index(),2n,image,A.after(29n,first())}
  rest = A.take(15n,A.after(13n,first()),last)
  A.take(12n,first(),W.Call{T.fold_index(),2n,size,rest})

def right(child: W.Code) -> W.Code:
  A.take(12n,second(),W.Call{T.recursion(),2n,child,A.after(13n,second())})

def choose(x: W.Code,y: W.Code,z: W.Code) -> W.Code:
  A.swap(15n,guard(),W.Block{left(x,y),right(z)})

def body(x: W.Code,y: W.Code,z: W.Code) -> W.Code:
  A.swap(37n,ops(),choose(x,y,z))

def linked(+d: Nat,+n: Nat,child: W.Code) -> W.Code:
  body(S.linked(d,n),image(d,n),child)

# Isolate one pass using the same backedge replacement as W.unroll.
# A taken backedge now resumes the supplied continuation with an empty
# stack. A break remains a jump across the loop and the entire tail.
def one(x: W.Code,y: W.Code,z: W.Code) -> W.Code:
  W.rewind(body(x,y,z),W.End{})

# The query itself, with its size call and the unrolled scan put back.
def query() -> W.Code:
  A.block(15n,main())

def scan(ops: W.Code) -> W.Code:
  W.Block{W.Block{ops,W.End{}},W.End{}}

def record(ops: W.Code) -> W.Code:
  A.take(53n,A.block(41n,query()),scan(ops))

# The class test, the root call and the load of the type row.
def rooted(ops: W.Code) -> W.Code:
  A.take(38n,A.after(3n,query()),W.Block{record(ops),W.End{}})

def search(size: W.Code,ops: W.Code) -> W.Code:
  A.take(2n,query(),W.Call{T.fold_index(),2n,size,rooted(ops)})

def inner(size: W.Code,ops: W.Code) -> W.Code:
  A.swap(15n,main(),search(size,ops))

def whole(size: W.Code,ops: W.Code) -> W.Code:
  A.swap(0n,T.code(),inner(size,ops))

def relink(+d: Nat,+n: Nat,+child: W.Code,+visits: Nat) ->
  {caller(d,n,child,visits) == whole(S.linked(d,n),W.unroll(visits,linked(d,n,child))) : W.Code}:
  {==}

# Follow the schedule of the rule. Every nested query keeps the two
# budgets of the root.
def code(s: V.Schedule,+d: Nat,+n: Nat) -> W.Code:
  match s:
    case V.Query{fields}: whole(S.linked(d,n),code(fields,d,n))
    case V.Visit{head,rest}: W.rewind(linked(d,n,code(head,d,n)),code(rest,d,n))
    case _: W.exhausted()

def visits(+count: Nat,+s: V.Schedule,+d: Nat,+n: Nat,+child: W.Code,+same: {code(s,d,n) == child : W.Code}) ->
  {code(V.passes(count,s),d,n) == W.unroll(count,linked(d,n,child)) : W.Code}:
  match count:
    case 0n: {==}
    case 1n++k:
      +rest = code(V.passes(k,s),d,n)
      +goal = W.unroll(1n+k,linked(d,n,child))
      %Equal.sym(W.Code,code(s,d,n),child,same) : {W.rewind(linked(d,n,_),rest) == goal : W.Code}
      %Equal.sym(W.Code,rest,W.unroll(k,linked(d,n,child)),visits(k,s,d,n,child,same)) :
        {W.rewind(linked(d,n,child),_) == goal : W.Code}
      {==}

def descent(+depth: Nat,+links: Nat,+d: Nat,+n: Nat) ->
  {code(V.schedule(depth,links),d,n) == W.descend(depth,links,T.recursion(),nested(d,n)) : W.Code}:
  match depth:
    case 0n: {==}
    case 1n++k:
      +s = V.schedule(k,links)
      +child = W.descend(k,links,T.recursion(),nested(d,n))
      +size = S.linked(d,n)
      +goal = caller(d,n,child,links)
      %Equal.sym(W.Code,code(V.passes(links,s),d,n),W.unroll(links,linked(d,n,child)),
        visits(links,s,d,n,child,descent(k,links,d,n))) : {whole(size,_) == goal : W.Code}
      {==}
