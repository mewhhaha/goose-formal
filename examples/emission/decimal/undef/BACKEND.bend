import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalField.bend as F
import ./DecimalName.bend as N
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Parts.bend as Parts
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def room(+n: Nat) -> N.Room(n,72n+n,65n+n):
  match n:
    case 0n: ({==},{==},{==})
    case 1n+k: room(k)

# One byte is left for the line break.
def left(+n: Nat) -> {Nat.sub(65n+n,Nat.add(n,64n)) == 1n : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: left(k)

def start(+prefix: List<&2,Nat>) -> List<&2,Nat>:
  S.concat(L.directive(),prefix)

def ended(+xs: List<&2,Nat>,+prefix: List<&2,Nat>,+x: Nat,+header: Nat,+text: Nat,+i0: Nat,+i1: Nat,+m: Nat) -> W.Ended:
  +args = Target.inputs(xs,prefix,x,header,text,i0,i1)
  W.buffer_ended(Target.code(),W.get(args,0n),args,m)

def remaining(+n: Nat) -> List<&2,Bool>:
  N.byte_tests(Nat.sub(65n+n,Nat.add(n,64n)))

def ran(+xs: List<&2,Nat>,+prefix: List<&2,Nat>,+x: Nat,+header: Nat,+text: Nat,+i0: Nat,+i1: Nat,+m: Nat) ->
  {ended(xs,prefix,x,header,text,i0,i1,m) ==
   N.guarded(S.count(prefix),72n+S.count(prefix),65n+S.count(prefix),remaining(S.count(prefix)),N.ending(N.one(start(prefix),x,header),[10n])) : W.Ended}:
  {==}

def text_of(+prefix: List<&2,Nat>,+word: List<&2,Nat>) ->
  {S.concat(S.concat(start(prefix),word),[10n]) == S.concat(L.directive(),S.concat(prefix,S.concat(word,[10n]))) : List<&2,Nat>}:
  %Parts.assoc(prefix,word,[10n]) :
    {S.concat(S.concat(start(prefix),word),[10n]) == S.concat(L.directive(),_) : List<&2,Nat>}
  {==}

def Target.execution(xs,prefix,x,header,text,i0,i1,m):
  +xs = xs
  +prefix = prefix
  +x = x
  +header = header
  +text = text
  +i0 = i0
  +i1 = i1
  +m = m
  +n = S.count(prefix)
  +end = ended(xs,prefix,x,header,text,i0,i1,m)
  +last = N.ending(N.one(start(prefix),x,header),[10n])
  +word = S.signed_digits(B.low(64n,x))
  +answer : S.Atom = S.Buffer{xs,S.concat(L.directive(),S.concat(prefix,S.concat(word,[10n])))}
  +source = G.eval(C.tree(),C.inputs(xs,prefix,x),S.Modulo{m})
  +whole = N.guarded(n,72n+n,65n+n,remaining(n),last)
  %Equal.sym(S.Value,source,S.Good{answer},R.returned(C.tree(),C.inputs(xs,prefix,x),m,answer,L.emit(xs,prefix,x))) :
    {W.field_result_of(end,xs,m) == _ : S.Value}
  %text_of(prefix,word) : {W.field_result_of(end,xs,m) == P.result(xs,_) : S.Value}
  N.written(end,start(prefix),x,header,[10n],xs,m,
    Equal.trans(W.Ended,end,whole,last,ran(xs,prefix,x,header,text,i0,i1,m),
      Equal.trans(W.Ended,whole,F.guarded(remaining(n),last),last,N.cleared(n,72n+n,65n+n,remaining(n),last,room(n)),
        N.byte_left(Nat.sub(65n+n,Nat.add(n,64n)),last,left(n)))))
