import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalName.bend as N
import ./DecimalParts.bend as P
import ./Fields.bend as Fields
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def room(+n: Nat) -> N.Room(n,64n+n,64n+n):
  match n:
    case 0n: ({==},{==},{==})
    case 1n+k: room(k)

def ended(+xs: List<&2,Nat>,+prefix: List<&2,Nat>,+x: Nat,+header: Nat,+text: Nat,+m: Nat) -> W.Ended:
  +args = Target.inputs(xs,prefix,x,header,text)
  W.buffer_ended(Target.code(),W.get(args,0n),args,m)

# One run: the prefix is appended here and the number is left to its call.
def ran(+xs: List<&2,Nat>,+prefix: List<&2,Nat>,+x: Nat,+header: Nat,+text: Nat,+m: Nat) ->
  {ended(xs,prefix,x,header,text,m) ==
   N.guarded(S.count(prefix),64n+S.count(prefix),64n+S.count(prefix),Nil{},N.ending(N.one(prefix,x,header),Nil{})) : W.Ended}:
  {==}

def Target.execution(xs,prefix,x,header,text,m):
  +xs = xs
  +prefix = prefix
  +x = x
  +header = header
  +text = text
  +m = m
  +end = ended(xs,prefix,x,header,text,m)
  +last = N.ending(N.one(prefix,x,header),Nil{})
  +n = S.count(prefix)
  +answer : S.Atom = S.Buffer{xs,S.concat(prefix,S.signed_digits(B.low(64n,x)))}
  +source = G.eval(C.tree(),C.inputs(xs,prefix,x),S.Modulo{m})
  %Equal.sym(S.Value,source,S.Good{answer},R.returned(C.tree(),C.inputs(xs,prefix,x),m,answer,L.emit(xs,prefix,x))) :
    {W.field_result_of(end,xs,m) == _ : S.Value}
  %Fields.empty(S.concat(prefix,S.signed_digits(B.low(64n,x)))) : {W.field_result_of(end,xs,m) == P.result(xs,_) : S.Value}
  N.written(end,prefix,x,header,Nil{},xs,m,
    Equal.trans(W.Ended,end,N.guarded(n,64n+n,64n+n,Nil{},last),last,ran(xs,prefix,x,header,text,m),N.cleared(n,64n+n,64n+n,Nil{},last,room(n))))
