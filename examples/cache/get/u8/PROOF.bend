import Base
import ./ByteCursor.bend as B
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

def path(+xs: List<&2, Nat>, +v: Nat, +order: Cmp, +read: S.Value, +next: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Good{Laws.result(xs,v,False{})},
    S.bind(read,+x => S.bind(next,+at => S.apply(~S.pair,S.apply(~S.pair,x,S.bit(True{})),at))))

def Reads(+xs: List<&2, Nat>, +v: Nat, order: Cmp) -> Type:
  match order:
    case LT{}:
      {B.loaded(xs,v) == S.word(W.byte(xs,v)) : S.Value} &
        {S.calculate(S.Plus{},False{},S.Exact{},S.word(v),S.word(1n)) == S.word(Nat.add(v,1n)) : S.Value}
    case _:
      Unit

def inside(+xs: List<&2, Nat>, +v: Nat, within: Z.Below(v,S.count(xs)) & Z.Below(v,S.count(xs)),
           fit: Z.Below(S.count(xs),Z.weight(63n))) -> Reads(xs,v,LT{}):
  (a,b) = within
  (B.hit(xs,v,a),B.next(63n,v,S.count(xs),b,fit))

def bounded(+xs: List<&2, Nat>, +v: Nat, +order: Cmp, link: {Nat.cmp(v,S.count(xs)) == order : Cmp},
            fit: Z.Below(S.count(xs),Z.weight(63n))) -> Reads(xs,v,order):
  match order:
    case LT{}:
      inside(xs,v,B.twice(v,S.count(xs),link),fit)
    case EQ{}:
      Unit{}
    case GT{}:
      Unit{}

def reads(+xs: List<&2, Nat>, +v: Nat, positive: {Z.high(63n,v) == False{} : Bool}) ->
  Reads(xs,v,Z.compare(v,S.count(xs))):
  +n = S.count(xs)
  %Equal.sym(Bool,Z.high(63n,v),False{},positive) : Reads(xs,v,Z.order(_,Z.high(63n,n),v,n))
  B.length(order => Reads(xs,v,order),63n,v,n,Unit{},
    fit => bounded(xs,v,Nat.cmp(v,n),{==},fit))

def finish(+xs: List<&2, Nat>, +v: Nat, +order: Cmp, ok: Reads(xs,v,order)) ->
  {path(xs,v,order,B.loaded(xs,v),S.calculate(S.Plus{},False{},S.Exact{},S.word(v),S.word(1n))) ==
    S.Good{Laws.result(xs,v,Cmp.is_lt(order))} : S.Value}:
  match order:
    case LT{}:
      (read,next) = ok
      %Equal.sym(S.Value,B.loaded(xs,v),S.word(W.byte(xs,v)),read) :
        {path(xs,v,LT{},_,S.calculate(S.Plus{},False{},S.Exact{},S.word(v),S.word(1n))) ==
          S.Good{Laws.result(xs,v,True{})} : S.Value}
      %Equal.sym(S.Value,S.calculate(S.Plus{},False{},S.Exact{},S.word(v),S.word(1n)),S.word(Nat.add(v,1n)),next) :
        {path(xs,v,LT{},S.word(W.byte(xs,v)),_) == S.Good{Laws.result(xs,v,True{})} : S.Value}
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def Laws.read_and_advance(xs,pos,allowed):
  +v = S.bits64(pos)
  finish(xs,v,Z.compare(v,S.count(xs)),reads(xs,v,B.sign(Z.high(63n,v),v,allowed)))

def Safety.total(xs,pos,allowed):
  (Laws.expected(xs,pos),Laws.read_and_advance(xs,pos,allowed))

def Safety.satisfiable():
  (Nil{},(0n,{==}))
