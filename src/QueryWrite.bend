import Base
import ./Semantics.bend as S
import ./ListLinks.bend as L
import ./Token.bend as T
import ./QueryEffect.bend as E

def put(+xs: List<&2,List<&2,Nat>>, i: Nat, v: Nat) -> S.Value:
  S.update(S.set_row(xs,i,0n,v),S.Good{E.record(xs)},0n)

def write(+ys: List<&2,List<&2,Nat>>, o: Cmp) -> S.Value:
  S.put(0n,L.guarded(o,S.table(ys)),S.blank())

def finish(value: S.Value, +a: S.Atom) -> S.Value:
  S.chain(value,+p => S.apply(~S.pair,S.Good{a},p))

def run(ys: List<&2,List<&2,Nat>>, o: Cmp, a: S.Atom) -> S.Value:
  L.guarded(o,S.Good{S.Pair{a,E.record(ys)}})

def assign(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +o: Cmp) ->
  {write(ys,o) ==
    S.update(S.within(Cmp.is_lt(o),S.table(ys)),S.Good{E.record(xs)},0n) : S.Value}:
  match o:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def store(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {write(S.replaced(xs,i,0n,v),Nat.cmp(i,S.rows(xs))) == put(xs,i,v) : S.Value}:
  +ys = S.replaced(xs,i,0n,v)
  %Equal.sym(S.Value,S.set_row(xs,i,0n,v),S.within(Nat.is_lt(i,S.rows(xs)),S.table(ys)),L.edit(xs,i,0n,v)) :
    {write(ys,Nat.cmp(i,S.rows(xs))) == S.update(_,S.Good{E.record(xs)},0n) : S.Value}
  assign(xs,ys,Nat.cmp(i,S.rows(xs)))

def return_value(+ys: List<&2,List<&2,Nat>>, +o: Cmp, +a: S.Atom) ->
  {run(ys,o,a) == finish(write(ys,o),a) : S.Value}:
  match o:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def bound(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +a: S.Atom) ->
  {run(S.replaced(xs,i,0n,v),Nat.cmp(i,S.rows(xs)),a) == finish(put(xs,i,v),a) : S.Value}:
  +ys = S.replaced(xs,i,0n,v)
  +o = Nat.cmp(i,S.rows(xs))
  %store(xs,i,v) : {run(ys,o,a) == finish(_,a) : S.Value}
  return_value(ys,o,a)

def within(xs: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  S.bit(Nat.is_lt(i,S.rows(xs)))

def effect(+ys: List<&2,List<&2,Nat>>, +o: Cmp, ok: T.Active(S.bit(Cmp.is_lt(o)))) ->
  {write(ys,o) == S.Good{E.record(ys)} : S.Value}:
  match o:
    case LT{}: {==}
    case EQ{}: match ok:
    case GT{}: match ok:

def total(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
          ok: {within(xs,i) == S.bit(True{}) : S.Value}) ->
  {put(xs,i,v) == S.Good{E.record(S.replaced(xs,i,0n,v))} : S.Value}:
  +ys = S.replaced(xs,i,0n,v)
  %store(xs,i,v) : {_ == S.Good{E.record(ys)} : S.Value}
  effect(ys,Nat.cmp(i,S.rows(xs)),T.yes(within(xs,i),ok))

def live(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +a: S.Atom,
         ok: {within(xs,i) == S.bit(True{}) : S.Value}) ->
  {finish(put(xs,i,v),a) == S.Good{S.Pair{a,E.record(S.replaced(xs,i,0n,v))}} : S.Value}:
  +ys = S.replaced(xs,i,0n,v)
  %Equal.sym(S.Value,put(xs,i,v),S.Good{E.record(ys)},total(xs,i,v,ok)) :
    {finish(_,a) == S.Good{S.Pair{a,E.record(ys)}} : S.Value}
  {==}

def guard(g: S.Value, x: S.Value) -> S.Value:
  S.choose(g,x,S.Fault{})

def calls(+g: S.Value, +x: S.Value, +a: S.Atom, ok: {g == S.bit(True{}) : S.Value}) ->
  {finish(guard(g,x),a) == finish(x,a) : S.Value}:
  %Equal.sym(S.Value,g,S.bit(True{}),ok) : {finish(guard(_,x),a) == finish(x,a) : S.Value}
  {==}
