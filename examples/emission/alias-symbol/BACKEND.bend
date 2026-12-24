import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalCaller.bend as Caller
import ./DecimalField.bend as D
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./PROOF.bend as User
import ./Refine.bend as F
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./StoredNumber.bend as N
import ./Target.bend as Target
import ./Wasm.bend as W

def ended(+symbols: List<&2,List<&2,Nat>>,+xs: List<&2,Nat>,+symbol: Nat,+target: Nat,+p: Nat,+r: Nat,+d: Nat,+h: Nat,
          +i0: Nat,+i1: Nat,+i2: Nat,+i3: Nat,+i4: Nat,+i5: Nat,+i6: Nat,+i7: Nat,+i8: Nat,+m: Nat) -> W.Ended:
  +ls = Target.inputs(symbols,xs,symbol,target,p,r,d,h,i0,i1,i2,i3,i4,i5,i6,i7,i8)
  W.beside_ended(Target.code(),W.get(ls,1n),ls,m,1n)

# The four numbers, the last one first, each with the text before it.
def calls(+s: Nat,+c: Nat,+t: Nat,+p: Nat) -> D.Calls:
  D.Pending{t,p,L.address(),D.Pending{c,p,L.cast(),D.Pending{s,p,L.define(),D.Pending{s,p,L.undef(),D.NoneLeft{}}}}}

def finish(+s: Nat,+c: Nat,+t: Nat,+p: Nat) -> W.Ended:
  W.Ended{D.slots(Target.writer0(),calls(s,c,t,p)),P.result(Nil{},L.close())}

def fault() -> W.Ended:
  W.Ended{W.Unknown{},S.Fault{}}

# The row is compared with the length before it is read.
def checked(order: Cmp,+end: W.Ended) -> W.Ended:
  +order = order
  Bool.pick(W.Ended,Cmp.is_ge(order),fault(),Bool.pick(W.Ended,Cmp.is_lt(order),end,fault()))

def ran(+symbols: List<&2,List<&2,Nat>>,+xs: List<&2,Nat>,+symbol: Nat,+target: Nat,+p: Nat,+r: Nat,+d: Nat,+h: Nat,
        +i0: Nat,+i1: Nat,+i2: Nat,+i3: Nat,+i4: Nat,+i5: Nat,+i6: Nat,+i7: Nat,+i8: Nat,+m: Nat) ->
  {ended(symbols,xs,symbol,target,p,r,d,h,i0,i1,i2,i3,i4,i5,i6,i7,i8,m) ==
   checked(Nat.cmp(S.bits64(symbol),S.rows(symbols)),
     finish(S.bits64(symbol),L.type_id(symbols,symbol),S.bits64(target),p)) : W.Ended}:
  {==}

def inner(order: Cmp,+end: W.Ended,inside: {Cmp.is_lt(order) == True{} : Bool}) -> {checked(order,end) == end : W.Ended}:
  match order:
    case LT{}: {==}
    case EQ{}: Empty.absurd({fault() == end : W.Ended},N.never(inside))
    case GT{}: Empty.absurd({fault() == end : W.Ended},N.never(inside))

# The machine prints the 64 bits of each number.
def meaning(+s: Nat,+c: Nat,+t: Nat,+p: Nat,one: {B.low(64n,s) == s : Nat},two: {B.low(64n,c) == c : Nat},
            three: {B.low(64n,t) == t : Nat}) ->
  {S.concat(D.text(calls(s,c,t,p)),L.close()) == L.lines(s,c,t) : List<&2,Nat>}:
  %Equal.sym(List<&2,Nat>,S.concat(D.text(calls(s,c,t,p)),L.close()),P.text(D.ordered(calls(s,c,t,p),P.ClosingBytes{L.close()})),
     D.in_order(calls(s,c,t,p),P.ClosingBytes{L.close()})) : {_ == L.lines(s,c,t) : List<&2,Nat>}
  %Equal.sym(Nat,B.low(64n,s),s,one) :
    {S.concat(L.undef(),S.concat(S.signed_digits(_),S.concat(L.define(),S.concat(S.signed_digits(_),
       S.concat(L.cast(),S.concat(S.signed_digits(B.low(64n,c)),S.concat(L.address(),
         S.concat(S.signed_digits(B.low(64n,t)),L.close())))))))) == L.lines(s,c,t) : List<&2,Nat>}
  %Equal.sym(Nat,B.low(64n,c),c,two) :
    {S.concat(L.undef(),S.concat(S.signed_digits(s),S.concat(L.define(),S.concat(S.signed_digits(s),
       S.concat(L.cast(),S.concat(S.signed_digits(_),S.concat(L.address(),
         S.concat(S.signed_digits(B.low(64n,t)),L.close())))))))) == L.lines(s,c,t) : List<&2,Nat>}
  %Equal.sym(Nat,B.low(64n,t),t,three) :
    {S.concat(L.undef(),S.concat(S.signed_digits(s),S.concat(L.define(),S.concat(S.signed_digits(s),
       S.concat(L.cast(),S.concat(S.signed_digits(c),S.concat(L.address(),
         S.concat(S.signed_digits(_),L.close())))))))) == L.lines(s,c,t) : List<&2,Nat>}
  {==}

def finished(+end: W.Ended,+order: Cmp,+s: Nat,+c: Nat,+t: Nat,+p: Nat,+xs: List<&2,Nat>,+m: Nat,
             same: {end == checked(order,finish(s,c,t,p)) : W.Ended},inside: {Cmp.is_lt(order) == True{} : Bool},
             one: {B.low(64n,s) == s : Nat},two: {B.low(64n,c) == c : Nat},three: {B.low(64n,t) == t : Nat}) ->
  {W.field_result_of(end,xs,m) == P.result(xs,L.lines(s,c,t)) : S.Value}:
  %meaning(s,c,t,p,one,two,three) : {W.field_result_of(end,xs,m) == P.result(xs,_) : S.Value}
  D.finished(end,calls(s,c,t,p),Target.writer0(),L.close(),xs,m,
    Equal.trans(W.Ended,end,checked(order,finish(s,c,t,p)),finish(s,c,t,p),same,inner(order,finish(s,c,t,p),inside)),
    Caller.written(calls(s,c,t,p),m))

def settled(+symbols: List<&2,List<&2,Nat>>,+xs: List<&2,Nat>,+symbol: Nat,+target: Nat,+p: Nat,+m: Nat,+end: W.Ended,
            same: {end == checked(Nat.cmp(S.bits64(symbol),S.rows(symbols)),
              finish(S.bits64(symbol),L.type_id(symbols,symbol),S.bits64(target),p)) : W.Ended},
            known: N.Known(Nat.is_lt(S.bits64(symbol),S.rows(symbols)),L.type_id(symbols,symbol))) ->
  {W.field_result_of(end,xs,m) == P.result(xs,L.lines(S.bits64(symbol),L.type_id(symbols,symbol),S.bits64(target))) : S.Value}:
  (inside,fits) = known
  finished(end,Nat.cmp(S.bits64(symbol),S.rows(symbols)),S.bits64(symbol),L.type_id(symbols,symbol),S.bits64(target),p,xs,m,
    same,inside,P.masked(64n,symbol),fits,P.masked(64n,target))

def Target.execution(symbols,xs,symbol,target,p,r,d,h,i0,i1,i2,i3,i4,i5,i6,i7,i8,m,allowed):
  +symbols = symbols
  +xs = xs
  +symbol = symbol
  +target = target
  +p = p
  +r = r
  +d = d
  +h = h
  +i0 = i0
  +i1 = i1
  +i2 = i2
  +i3 = i3
  +i4 = i4
  +i5 = i5
  +i6 = i6
  +i7 = i7
  +i8 = i8
  +m = m
  +allowed = allowed
  +env = C.inputs(symbols,xs,symbol,target)
  +source = G.eval(C.tree(),env,S.Exact{})
  +answer : S.Atom = S.Buffer{xs,L.lines(S.bits64(symbol),L.type_id(symbols,symbol),S.bits64(target))}
  +end = ended(symbols,xs,symbol,target,p,r,d,h,i0,i1,i2,i3,i4,i5,i6,i7,i8,m)
  %Equal.sym(S.Value,G.eval(C.tree(),env,S.Modulo{m}),S.Good{answer},
     F.returned(C.tree(),env,m,answer,
       Equal.trans(S.Value,source,Model.run(symbols,xs,symbol,target),S.Good{answer},
         Equal.sym(S.Value,Model.run(symbols,xs,symbol,target),source,User.translation(symbols,xs,symbol,target)),
         User.emitted(symbols,xs,symbol,target,User.given(symbols,xs,symbol,target,allowed))))) :
    {W.field_result_of(end,xs,m) == _ : S.Value}
  settled(symbols,xs,symbol,target,p,m,end,ran(symbols,xs,symbol,target,p,r,d,h,i0,i1,i2,i3,i4,i5,i6,i7,i8,m),
    User.given(symbols,xs,symbol,target,allowed))
