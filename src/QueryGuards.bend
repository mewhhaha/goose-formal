import Base
import ./Semantics.bend as S
import ./ListLinks.bend as L
import ./QueryEffect.bend as E
import ./QueryWrite.bend as D

# A guard inserted inside either reborrow has the same bounds test
# as the table operation. Prove agreement even when the index traps.
def test(+p: S.Value, key: Nat) -> S.Value:
  S.binary(S.Lt{},S.Exact{},S.word(key),S.length(S.member(p,0n)))

def setter(+p: S.Value, +key: Nat, v: Nat) -> S.Value:
  change = S.apply(~S.pair,S.word(key),S.apply(~S.pair,S.word(0n),S.word(v)))
  S.seq(p,D.guard(test(p,key),S.update(S.apply(~S.revise,S.member(p,0n),change),p,0n)))

def call(+p: S.Value, +key: Nat, v: Nat, a: S.Atom) -> S.Value:
  S.seq(p,D.guard(test(p,key),D.finish(setter(p,key,v),a)))

def keep(+ys: List<&2,List<&2,Nat>>, +o: Cmp) ->
  {D.guard(S.bit(Cmp.is_lt(o)),D.write(ys,o)) == D.write(ys,o) : S.Value}:
  match o:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def store(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {setter(S.Good{E.record(xs)},i,v) == D.write(S.replaced(xs,i,0n,v),Nat.cmp(i,S.rows(xs))) : S.Value}:
  +ys = S.replaced(xs,i,0n,v)
  +o = Nat.cmp(i,S.rows(xs))
  %D.store(xs,i,v) : {D.guard(S.bit(Cmp.is_lt(o)),_) == D.write(ys,o) : S.Value}
  keep(ys,o)

def guarded(+ys: List<&2,List<&2,Nat>>, +o: Cmp, +a: S.Atom) ->
  {D.guard(S.bit(Cmp.is_lt(o)),D.finish(D.write(ys,o),a)) == D.run(ys,o,a) : S.Value}:
  match o:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def checked(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +a: S.Atom) ->
  {call(S.Good{E.record(xs)},i,v,a) == D.run(S.replaced(xs,i,0n,v),Nat.cmp(i,S.rows(xs)),a) : S.Value}:
  +ys = S.replaced(xs,i,0n,v)
  +o = Nat.cmp(i,S.rows(xs))
  %Equal.sym(S.Value,setter(S.Good{E.record(xs)},i,v),D.write(ys,o),store(xs,i,v)) :
    {D.guard(S.bit(Cmp.is_lt(o)),D.finish(_,a)) == D.run(ys,o,a) : S.Value}
  guarded(ys,o,a)

def choose(+u: S.Value, j: Nat) -> S.Value:
  S.chain(u,+v => S.bind(S.second(v),+p => S.choose(S.first(v),
    S.apply(~S.pair,S.bit(True{}),p),call(p,j,2n,S.Bit{False{}}))))

def next(+ys: List<&2,List<&2,Nat>>, +j: Nat, +b: Bool, +o: Cmp) ->
  {choose(E.notify(ys,b,o),j) == E.choose(E.notify(ys,b,o),j) : S.Value}:
  match b o:
    case True{} LT{}: {==}
    case False{} LT{}:
      +a : S.Atom = S.Bit{False{}}
      Equal.trans(S.Value,call(S.Good{E.record(ys)},j,2n,a),D.run(E.last(ys,j),Nat.cmp(j,S.rows(ys)),a),
        D.finish(D.put(ys,j,2n),a),checked(ys,j,2n,a),D.bound(ys,j,2n,a))
    case _ EQ{}: {==}
    case _ GT{}: {==}

def agree(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +b: Bool) ->
  {E.finish(choose(call(S.Good{E.record(xs)},i,1n,S.Bit{b}),j)) == E.source(xs,i,j,b) : S.Value}:
  +ys = E.first(xs,i)
  +o = Nat.cmp(i,S.rows(xs))
  +u = E.notify(ys,b,o)
  +p : S.Value = S.Good{E.record(xs)}
  %Equal.sym(S.Value,call(p,i,1n,S.Bit{b}),u,checked(xs,i,1n,S.Bit{b})) :
    {E.finish(choose(_,j)) == E.source(xs,i,j,b) : S.Value}
  %Equal.sym(S.Value,E.step(p,i,1n,b),u,E.result(xs,i,1n,b)) :
    {E.finish(choose(u,j)) == E.finish(E.choose(_,j)) : S.Value}
  %next(ys,j,b,o) : {E.finish(choose(u,j)) == E.finish(_) : S.Value}
  {==}
