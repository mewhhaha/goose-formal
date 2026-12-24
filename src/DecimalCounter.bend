import Base
import ./Bits.bend as B
import ./DecimalParts.bend as P
import ./Semantics.bend as S

# A declaration of the C backend saves the next serial number, counts it
# up, writes the saved number between two fixed texts and returns it.
def body(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat) -> S.Atom:
  S.Field{0n,S.Buffer{xs,ys},S.Field{9n,S.Word{n},S.EmptyRecord{}}}

def entry(+xs: List<&2,Nat>,+n: Nat) -> S.Value:
  S.put(0n,S.buffer(xs),S.put(9n,S.word(n),S.blank()))

def text(+front: List<&2,Nat>,+n: Nat,+last: List<&2,Nat>) -> List<&2,Nat>:
  S.concat(S.concat(front,S.signed_digits(n)),last)

def saved(+xs: List<&2,Nat>,+n: Nat,+next: Nat,+front: List<&2,Nat>,+last: List<&2,Nat>) -> S.Value:
  S.Good{S.Pair{S.Word{n},body(xs,text(front,n,last),next)}}

# The unfolded source. The first value is the counted field.
def run(+next: S.Value,+xs: List<&2,Nat>,+n: Nat,+front: List<&2,Nat>,+last: List<&2,Nat>) -> S.Value:
  S.bind(S.update(next,entry(xs,n),9n),+v0 => S.bind(S.member(v0,0n),+v =>
    S.chain(P.name(v,front,n),+w => S.chain(P.put(w,last),+u => S.apply(~S.pair,S.word(n),S.update(u,v0,0n))))))

def closed(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+next: Nat,+last: List<&2,Nat>) ->
  {S.chain(P.put(P.result(xs,ys),last),+u => S.apply(~S.pair,S.word(n),S.update(u,S.Good{body(xs,Nil{},next)},0n))) ==
   S.Good{S.Pair{S.Word{n},body(xs,S.concat(ys,last),next)}} : S.Value}:
  %Equal.sym(S.Value,P.put(P.result(xs,ys),last),P.result(xs,S.concat(ys,last)),P.placed(xs,ys,last)) :
    {S.chain(_,+u => S.apply(~S.pair,S.word(n),S.update(u,S.Good{body(xs,Nil{},next)},0n))) ==
     S.Good{S.Pair{S.Word{n},body(xs,S.concat(ys,last),next)}} : S.Value}
  {==}

law written:
  for +xs: List<&2,Nat>
  for +n: Nat
  for +next: Nat
  for +front: List<&2,Nat>
  for +last: List<&2,Nat>
  for fit: {B.low(64n,n) == n : Nat}
  {run(S.word(next),xs,n,front,last) == saved(xs,n,next,front,last) : S.Value}

def written(xs,n,next,front,last,fit):
  +digits = S.concat(front,S.signed_digits(n))
  %Equal.sym(S.Value,P.name(P.result(xs,Nil{}),front,n),P.result(xs,digits),P.named(xs,Nil{},front,n,fit)) :
    {S.chain(_,+w => S.chain(P.put(w,last),+u => S.apply(~S.pair,S.word(n),S.update(u,S.Good{body(xs,Nil{},next)},0n)))) ==
     saved(xs,n,next,front,last) : S.Value}
  closed(xs,digits,n,next,last)
