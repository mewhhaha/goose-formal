import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalCaller.bend as Caller
import ./DecimalField.bend as F
import ./DecimalParts.bend as P
import ./AppendSteps.bend as Steps
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

# The called bodies are variables here, so neither is evaluated.
def counted(+copy: G.Expr,+digits: G.Expr,+xs: List<&2,Nat>,+a: Nat,+b: Nat,+m: Nat) ->
  {G.execute(User.program(copy,digits,User.signed()),User.env(xs,a,b),S.Modulo{m}) == G.execute(User.program(copy,digits,User.count()),User.env(xs,a,b),S.Modulo{m}) : S.Value}:
  {==}

def same(+xs: List<&2,Nat>,+a: Nat,+b: Nat,+m: Nat) ->
  {G.eval(C.tree(),User.env(xs,a,b),S.Modulo{m}) == G.eval(User.tree(),User.env(xs,a,b),S.Modulo{m}) : S.Value}:
  +inputs = User.env(xs,a,b)
  +policy : S.Policy = S.Modulo{m}
  +old = User.expanded(User.signed(),inputs)
  +new = User.expanded(User.count(),inputs)
  Equal.trans(S.Value,G.eval(C.tree(),inputs,policy),G.execute(old,inputs,policy),G.eval(User.tree(),inputs,policy),
    Steps.prepared(C.tree(),old,inputs,policy,User.shape(inputs)),
    Equal.trans(S.Value,G.execute(old,inputs,policy),G.execute(new,inputs,policy),G.eval(User.tree(),inputs,policy),
      counted(G.expand(C.body1(),inputs),G.expand(C.body2(),inputs),xs,a,b,m),
      Equal.sym(S.Value,G.eval(User.tree(),inputs,policy),G.execute(new,inputs,policy),Steps.prepared(User.tree(),new,inputs,policy,User.wrapped(inputs)))))

def source(+xs: List<&2,Nat>,+a: Nat,+b: Nat,+m: Nat,fit: User.Masks(a,b)) ->
  {G.eval(C.tree(),User.env(xs,a,b),S.Modulo{m}) == P.result(xs,L.restored(User.kept(a,b),a,b)) : S.Value}:
  +answer : S.Atom = S.Buffer{xs,L.restored(User.kept(a,b),a,b)}
  %Equal.sym(S.Value,G.eval(C.tree(),User.env(xs,a,b),S.Modulo{m}),G.eval(User.tree(),User.env(xs,a,b),S.Modulo{m}),same(xs,a,b,m)) :
    {_ == S.Good{answer} : S.Value}
  R.returned(User.tree(),User.env(xs,a,b),m,answer,
    Equal.trans(S.Value,G.eval(User.tree(),User.env(xs,a,b),S.Exact{}),
      S.choose(S.bit(User.kept(a,b)),S.buffer(xs),P.run(L.call(a,b),S.buffer(xs))),S.Good{answer},
      User.exact(xs,a,b),User.written(User.kept(a,b),xs,a,b,fit)))

def last() -> List<&2,Nat>:
  [41n,59n,10n]

def calls(+a: Nat,+b: Nat,+header: Nat) -> F.Calls:
  F.Pending{b,header,L.watermarks(),F.Pending{S.difference(64n,a,b),header,[44n],F.Pending{b,header,L.restore(),F.NoneLeft{}}}}

def parts(+b: Nat,+d: Nat,+again: Nat) -> P.Parts:
  P.PlainBytes{L.restore(),P.PlainNumber{b,P.PlainBytes{[44n],P.PlainNumber{d,
    P.PlainBytes{L.watermarks(),P.PlainNumber{again,P.ClosingBytes{last()}}}}}}}

def reduced(+b: Nat,+d: Nat,+c: Nat,+e: Nat,first: {c == b : Nat},second: {c == b : Nat},gap: {e == d : Nat}) ->
  {P.text(parts(c,e,c)) == P.text(parts(b,d,b)) : List<&2,Nat>}:
  %first : {P.text(parts(c,e,c)) == P.text(parts(_,d,b)) : List<&2,Nat>}
  %second : {P.text(parts(c,e,c)) == P.text(parts(c,d,_)) : List<&2,Nat>}
  %gap : {P.text(parts(c,e,c)) == P.text(parts(c,_,c)) : List<&2,Nat>}
  {==}

# Each word that is passed is already its own 64-bit pattern.
def meaning(+a: Nat,+b: Nat,+header: Nat,fit: User.Masks(a,b)) ->
  {S.concat(F.text(calls(a,b,header)),last()) == P.text(L.call(a,b)) : List<&2,Nat>}:
  (first,second,gap) = fit
  +d = S.difference(64n,a,b)
  %Equal.sym(List<&2,Nat>,S.concat(F.text(calls(a,b,header)),last()),P.text(F.ordered(calls(a,b,header),P.ClosingBytes{last()})),
     F.in_order(calls(a,b,header),P.ClosingBytes{last()})) : {_ == P.text(L.call(a,b)) : List<&2,Nat>}
  reduced(b,d,S.bits64(b),S.bits64(d),first,second,gap)

# The locals for two words that are already reduced.
def locals(+xs: List<&2,Nat>,+a: Nat,+b: Nat,+record: Nat,+data: Nat,+header: Nat,+i0: Nat,+i1: Nat,+i2: Nat,+i3: Nat) -> W.Locals:
  W.SetAt{1n,W.Long{b},W.SetAt{0n,W.Record{record,0n,W.Cell{0n,W.Header{header,W.Packed{data,S.count(xs),xs}},
    W.Cell{42n,W.Long{a},W.Unknown{}}}},
    W.ImageAt{11n,64n,5n,i3,L.watermarks(),W.ImageAt{10n,64n,5n,i2,[44n],
      W.ImageAt{113n,63n,5n,i1,L.restore(),W.ImageAt{90n,63n,5n,i0,last(),W.BaseLocals{}}}}}}}

# The emitted test is the opposite one.
def ending(+more: Bool,+a: Nat,+b: Nat,+header: Nat) -> W.Ended:
  Bool.pick(W.Ended,more,W.Ended{F.slots(Target.writer0(),calls(a,b,header)),P.result(Nil{},last())},
    W.Ended{W.Unknown{},P.result(Nil{},Nil{})})

def ran(+xs: List<&2,Nat>,+a: Nat,+b: Nat,+record: Nat,+data: Nat,+header: Nat,+i0: Nat,+i1: Nat,+i2: Nat,+i3: Nat,+m: Nat) ->
  {W.field_ended(Target.code(),locals(xs,a,b,record,data,header,i0,i1,i2,i3),m,235n) == ending(Cmp.is_gt(Z.compare(a,b)),a,b,header) : W.Ended}:
  {==}

def called(+xs: List<&2,Nat>,+a: Nat,+b: Nat,+header: Nat,+m: Nat,fit: User.Masks(a,b)) ->
  {W.field_result_of(ending(True{},a,b,header),xs,m) == P.result(xs,P.text(L.call(a,b))) : S.Value}:
  %meaning(a,b,header,fit) : {W.field_result_of(ending(True{},a,b,header),xs,m) == P.result(xs,_) : S.Value}
  F.finished(ending(True{},a,b,header),calls(a,b,header),Target.writer0(),last(),xs,m,{==},Caller.written(calls(a,b,header),m))

def observed(+c: Cmp,+xs: List<&2,Nat>,+a: Nat,+b: Nat,+header: Nat,+m: Nat,fit: User.Masks(a,b)) ->
  {W.field_result_of(ending(Cmp.is_gt(c),a,b,header),xs,m) == P.result(xs,L.restored(Cmp.is_le(c),a,b)) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: called(xs,a,b,header,m,fit)

def emitted(+xs: List<&2,Nat>,+a: Nat,+b: Nat,+record: Nat,+data: Nat,+header: Nat,+i0: Nat,+i1: Nat,+i2: Nat,+i3: Nat,+m: Nat,
            fit: User.Masks(a,b)) ->
  {W.field_writer(Target.code(),locals(xs,a,b,record,data,header,i0,i1,i2,i3),m,235n) ==
   P.result(xs,L.restored(User.kept(a,b),a,b)) : S.Value}:
  %Equal.sym(W.Ended,W.field_ended(Target.code(),locals(xs,a,b,record,data,header,i0,i1,i2,i3),m,235n),ending(Cmp.is_gt(Z.compare(a,b)),a,b,header),
     ran(xs,a,b,record,data,header,i0,i1,i2,i3,m)) : {W.field_result_of(_,xs,m) == P.result(xs,L.restored(User.kept(a,b),a,b)) : S.Value}
  observed(Z.compare(a,b),xs,a,b,header,m,fit)

def Target.execution(xs,live,mark,record,data,header,i0,i1,i2,i3,m):
  +xs = xs
  +live = live
  +mark = mark
  +record = record
  +data = data
  +header = header
  +i0 = i0
  +i1 = i1
  +i2 = i2
  +i3 = i3
  +m = m
  +a = B.low(64n,live)
  +b = B.low(64n,mark)
  +out = P.result(xs,L.restored(User.kept(a,b),a,b))
  +inputs = C.inputs(xs,live,mark)
  +policy : S.Policy = S.Modulo{m}
  +ls = Target.inputs(xs,live,mark,record,data,header,i0,i1,i2,i3)
  Equal.trans(S.Value,W.field_writer(Target.code(),ls,m,235n),out,G.eval(C.tree(),inputs,policy),
    Caller.moved(Target.code(),locals(xs,a,b,record,data,header,i0,i1,i2,i3),ls,m,235n,out,{==},
      emitted(xs,a,b,record,data,header,i0,i1,i2,i3,m,User.masks(live,mark))),
    Equal.sym(S.Value,G.eval(C.tree(),inputs,policy),out,
      Steps.moved(C.tree(),User.env(xs,a,b),inputs,policy,out,{==},source(xs,a,b,m,User.masks(live,mark)))))
