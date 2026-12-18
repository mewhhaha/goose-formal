import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Sequence.bend as Q
import ./RowBound.bend as H
import ./RowBranch.bend as J
import ./SpanInput.bend as F
import ./SpanFlow.bend as Fl
import ./SpanRead.bend as Read
import ./SpanCount.bend as N

def byte(+xs: List<&2,Nat>, +i: Nat) -> {W.byte(xs,i) == S.cell(xs,i) : Nat}:
  match xs i:
    case Nil{} _: {==}
    case h <> t 0n: {==}
    case h <> t 1n+j: byte(t,j)

def value(valid: Bool, +xs: List<&2,Nat>, +i: Nat, inside: {Nat.is_lt(i,S.count(xs)) == valid : Bool}) ->
  {S.within(valid,S.fetch(xs,i)) == S.within(valid,S.word(W.byte(xs,i))) : S.Value}:
  match valid:
    case True{}:
      %Equal.sym(Nat,W.byte(xs,i),S.cell(xs,i),byte(xs,i)) : {S.fetch(xs,i) == S.word(_) : S.Value}
      Read.fetch(xs,i,H.less(i,S.count(xs),inside))
    case False{}: {==}

def mismatch(left: S.Value, right: S.Value, tail: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},left,right),S.bit(False{}),tail)

def same(+l: Bool,+r: Bool,+x: Nat,+y: Nat,+tail: S.Value) ->
  {Fl.loads(l,r,x,y,tail) == mismatch(S.within(l,S.word(x)),S.within(r,S.word(y)),tail) : S.Value}:
  match l r:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      Equal.sym(S.Value,mismatch(S.word(x),S.word(y),tail),Fl.loads(True{},True{},x,y,tail),
        Q.reverse(Nat.is_eq(x,y),tail,S.bit(False{})))

def bound(+c: Cmp,+r: Bool,+x: Nat,+y: Nat,+tail: S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(c)),S.Fault{},Fl.loads(Cmp.is_lt(c),r,x,y,tail)) ==
   Fl.loads(Cmp.is_lt(c),r,x,y,tail) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def bytes(+a: List<&2,Nat>,+b: List<&2,Nat>,+i: Nat,+j: Nat,+tail: S.Value) ->
  {S.choose(S.bit(Nat.is_ge(i,S.count(a))),S.Fault{},
     Fl.loads(Nat.is_lt(i,S.count(a)),Nat.is_lt(j,S.count(b)),W.byte(a,i),W.byte(b,j),tail)) ==
   mismatch(S.apply(~S.index,S.view(a),S.word(i)),S.apply(~S.index,S.view(b),S.word(j)),tail) : S.Value}:
  +l = Nat.is_lt(i,S.count(a))
  +r = Nat.is_lt(j,S.count(b))
  +x = W.byte(a,i)
  +y = W.byte(b,j)
  +test = S.choose(S.bit(Nat.is_ge(i,S.count(a))),S.Fault{},Fl.loads(l,r,x,y,tail))
  %Equal.sym(S.Value,S.within(l,S.fetch(a,i)),S.within(l,S.word(x)),value(l,a,i,{==})) :
    {test == mismatch(_,S.within(r,S.fetch(b,j)),tail) : S.Value}
  %Equal.sym(S.Value,S.within(r,S.fetch(b,j)),S.within(r,S.word(y)),value(r,b,j,{==})) :
    {test == mismatch(S.within(l,S.word(x)),_,tail) : S.Value}
  %same(l,r,x,y,tail) : {test == _ : S.Value}
  bound(Nat.cmp(i,S.count(a)),r,x,y,tail)

def reads(+task: F.Task,+i: Nat,+m: Nat,+tail: S.Value) ->
  {Fl.read(task,i,tail) ==
   S.choose(F.load(F.input(task),S.word(i),S.Modulo{m}),S.bit(False{}),tail) : S.Value}:
  match task:
    case F.Specs{+a,+b}:
      same(Nat.is_lt(i,S.rows(a)),Nat.is_lt(i,S.rows(b)),F.field(a,i),F.field(b,i),tail)
    case F.Pattern{buf,at,pat}: bytes(buf,pat,S.sum(64n,at,i),i,tail)

def agree(+task: F.Task,+i: Nat,+m: Nat,+tail: S.Value) ->
  {Fl.branch(task,i,tail) == F.decide(F.input(task),S.word(i),S.Modulo{m},tail) : S.Value}:
  +c = Z.compare(i,F.size(task))
  +body = S.choose(F.load(F.input(task),S.word(i),S.Modulo{m}),S.bit(False{}),tail)
  %Equal.sym(S.Value,F.length(F.input(task)),S.word(F.size(task)),N.length(task)) :
    {Fl.branch(task,i,tail) ==
     S.choose(S.binary(S.SignedLt{},S.Modulo{m},S.word(i),_),body,S.bit(True{})) : S.Value}
  %reads(task,i,m,tail) :
    {Fl.branch(task,i,tail) == S.choose(S.bit(Cmp.is_lt(c)),_,S.bit(True{})) : S.Value}
  J.sign(c,S.bit(True{}),Fl.read(task,i,tail))
