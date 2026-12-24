import Base
import ./DecimalParts.bend as P
import ./ImageTypeRule.bend as X
import ./Parts.bend as Parts
import ./SearchCounter.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D

# A cached query on one record selects between two counting writers of
# another one. The queried record joins their answer.
def beside(+p: S.Value,answer: S.Value) -> S.Value:
  S.bind(answer,+y => S.apply(~S.pair,S.first(y),S.apply(~S.pair,p,S.second(y))))

def selected(+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+yes: S.Value,+no: S.Value) -> S.Value:
  match r:
    case X.Failed{}: S.Fault{}
    case X.Flagged{True{},+zs}: beside(S.Good{D.record(xs,zs)},yes)
    case X.Flagged{False{},+zs}: beside(S.Good{D.record(xs,zs)},no)

# The fixed texts "=0;" with a newline, "g_ref(" and ".base);" with a newline.
def zero() -> List<&2,Nat>:
  [61n,48n,59n,10n]

def opening() -> List<&2,Nat>:
  [103n,95n,114n,101n,102n,40n]

def base() -> List<&2,Nat>:
  [46n,98n,97n,115n,101n,41n,59n,10n]

# The declaration, the start of the assignment and its value.
def declared(+n: Nat) -> P.Parts:
  P.PlainName{Q.front(),n,P.ClosingBytes{zero()}}

def target(+n: Nat) -> P.Parts:
  P.PlainName{Q.value(),n,P.ClosingBytes{Q.equals()}}

def referred(+x: Nat) -> P.Parts:
  P.PlainBytes{opening(),P.PlainName{Q.value(),x,P.ClosingBytes{base()}}}

def text(+n: Nat,+x: Nat) -> List<&2,Nat>:
  S.concat(S.concat(P.text(declared(n)),P.text(target(n))),P.text(referred(x)))

# The writer for an array that is kept as an image.
def stored(+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> S.Atom:
  S.Pair{S.Word{n},Q.body(os,text(n,x),S.sum(64n,n,1n),t)}

# The text after each append.
def text1(+n: Nat) -> List<&2,Nat>:
  S.concat(Nil{},S.concat(Q.front(),S.signed_digits(n)))

def text2(+n: Nat) -> List<&2,Nat>:
  S.concat(text1(n),zero())

def text3(+n: Nat) -> List<&2,Nat>:
  S.concat(text2(n),S.concat(Q.value(),S.signed_digits(n)))

def text4(+n: Nat) -> List<&2,Nat>:
  S.concat(text3(n),Q.equals())

def text5(+n: Nat) -> List<&2,Nat>:
  S.concat(text4(n),opening())

def text6(+n: Nat,+x: Nat) -> List<&2,Nat>:
  S.concat(text5(n),S.concat(Q.value(),S.signed_digits(x)))

def text7(+n: Nat,+x: Nat) -> List<&2,Nat>:
  S.concat(text6(n,x),base())

def answer(+p: S.Atom,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> S.Atom:
  S.Pair{S.Word{n},S.Pair{p,Q.body(os,text7(n,x),S.sum(64n,n,1n),t)}}

# A count that does not fit is a fault under the exact policy.
def fits(b: Bool,+a: S.Atom) -> S.Value:
  S.choose(S.bit(b),S.Good{a},S.Fault{})

def three(+as: List<&2,Nat>,+bs: List<&2,Nat>,+cs: List<&2,Nat>,+ds: List<&2,Nat>) ->
  {S.concat(S.concat(S.concat(as,bs),cs),ds) == S.concat(as,S.concat(bs,S.concat(cs,ds))) : List<&2,Nat>}:
  Equal.trans(List<&2,Nat>,S.concat(S.concat(S.concat(as,bs),cs),ds),S.concat(S.concat(as,bs),S.concat(cs,ds)),
    S.concat(as,S.concat(bs,S.concat(cs,ds))),Parts.assoc(S.concat(as,bs),cs,ds),Parts.assoc(as,bs,S.concat(cs,ds)))

def two(+as: List<&2,Nat>,+bs: List<&2,Nat>,+cs: List<&2,Nat>,+ds: List<&2,Nat>) ->
  {S.concat(S.concat(as,S.concat(bs,cs)),ds) == S.concat(as,S.concat(bs,S.concat(cs,ds))) : List<&2,Nat>}:
  Equal.trans(List<&2,Nat>,S.concat(S.concat(as,S.concat(bs,cs)),ds),S.concat(as,S.concat(S.concat(bs,cs),ds)),
    S.concat(as,S.concat(bs,S.concat(cs,ds))),Parts.assoc(as,S.concat(bs,cs),ds),
    (%Parts.assoc(bs,cs,ds) : {S.concat(as,S.concat(S.concat(bs,cs),ds)) == S.concat(as,_) : List<&2,Nat>} {==}))

# The text after the last append, grouped by the three writers.
def whole(+n: Nat,+x: Nat) -> {text7(n,x) == text(n,x) : List<&2,Nat>}:
  +a = P.text(declared(n))
  +b = P.text(target(n))
  %two(Nil{},Q.front(),S.signed_digits(n),zero()) :
    {S.concat(S.concat(S.concat(S.concat(S.concat(text2(n),S.concat(Q.value(),S.signed_digits(n))),Q.equals()),opening()),S.concat(Q.value(),S.signed_digits(x))),base()) == S.concat(S.concat(_,b),P.text(referred(x))) : List<&2,Nat>}
  %two(text2(n),Q.value(),S.signed_digits(n),Q.equals()) :
    {S.concat(S.concat(S.concat(text4(n),opening()),S.concat(Q.value(),S.signed_digits(x))),base()) == S.concat(_,P.text(referred(x))) : List<&2,Nat>}
  Equal.trans(List<&2,Nat>,text7(n,x),S.concat(text4(n),S.concat(opening(),S.concat(S.concat(Q.value(),S.signed_digits(x)),base()))),S.concat(text4(n),P.text(referred(x))),
    three(text4(n),opening(),S.concat(Q.value(),S.signed_digits(x)),base()),
    (%Parts.assoc(Q.value(),S.signed_digits(x),base()) : {S.concat(text4(n),S.concat(opening(),S.concat(S.concat(Q.value(),S.signed_digits(x)),base()))) == S.concat(text4(n),S.concat(opening(),_)) : List<&2,Nat>} {==}))
