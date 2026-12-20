import Base
import ./CodeSplit.bend as A
import ./Wasm.bend as W
import ./Target.bend as T
import ./PrefixTarget.bend as P
import ./SizeCode.bend as S

# Expand the nested size and image queries independently of the
# prefix recursion. The self-call marker only occurs in the raw quote.
def nested(d: Nat,n: Nat) -> W.Code:
  W.embedded(P.code(),T.queries(),d,n)

def image(d: Nat,n: Nat) -> W.Code:
  W.embedded(T.code(),T.queries(),d,n)

def child(d: Nat,n: Nat,depth: Nat,visits: Nat) -> W.Code:
  W.descend(depth,visits,P.self_index(),nested(d,n))

def caller(+d: Nat,+n: Nat,depth: Nat,+visits: Nat) -> W.Code:
  W.relink(nested(d,n),P.self_index(),child(d,n,depth,visits),visits)

def loop(code: W.Code) -> W.Code:
  A.after(53n,A.block(41n,A.block(15n,A.body(code))))

def fields(code: W.Code) -> W.Code:
  A.body(A.body(loop(code)))

def ops() -> W.Code:
  fields(P.code())

def guard() -> W.Code:
  A.block(37n,ops())

def first() -> W.Code:
  A.body(A.block(15n,guard()))

def second() -> W.Code:
  A.after(1n,A.block(15n,guard()))

def left(size: W.Code,image: W.Code) -> W.Code:
  last : W.Code = W.Call{P.image_index(),2n,image,A.after(29n,first())}
  rest = A.take(15n,A.after(13n,first()),last)
  A.take(12n,first(),W.Call{T.fold_index(),2n,size,rest})

def right(child: W.Code) -> W.Code:
  A.take(12n,second(),W.Call{P.self_index(),2n,child,A.after(13n,second())})

def choose(x: W.Code,y: W.Code,z: W.Code) -> W.Code:
  A.swap(15n,guard(),W.Block{left(x,y),right(z)})

def body(x: W.Code,y: W.Code,z: W.Code) -> W.Code:
  A.swap(37n,ops(),choose(x,y,z))

def linked(+d: Nat,+n: Nat,depth: Nat,visits: Nat) -> W.Code:
  body(S.linked(d,n),image(d,n),child(d,n,depth,visits))

def schedule(+d: Nat,+n: Nat,+depth: Nat,+visits: Nat) ->
  {fields(caller(d,n,depth,visits)) == W.unroll(visits,linked(d,n,depth,visits)) : W.Code}:
  {==}

def step(+d: Nat,+n: Nat,+depth: Nat,+visits: Nat) ->
  {W.relink(fields(nested(d,n)),P.self_index(),child(d,n,depth,visits),visits) ==
    linked(d,n,depth,visits) : W.Code}:
  {==}

def store() -> W.Code:
  A.take(11n,A.after(16n,A.body(P.code())),W.End{})

def tail(d: Nat,n: Nat,depth: Nat,visits: Nat) -> W.Code:
  A.after(16n,A.body(caller(d,n,depth,visits)))

# Isolate one pass using the same backedge replacement as W.unroll.
# A taken backedge now resumes the supplied continuation with an empty
# stack. A break remains a jump across the loop and the entire tail.
def one(x: W.Code,y: W.Code,z: W.Code) -> W.Code:
  W.rewind(body(x,y,z),W.End{})
