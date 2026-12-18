import Base
import ./Token.bend as T
import ./Semantics.bend as S
import ./ListLinks.bend as L
import ./MemoRows.bend as R

def record(xs: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{0n,S.Table{xs},S.EmptyRecord{}}

def outcome(xs: List<&2,List<&2,Nat>>, b: Bool) -> S.Atom:
  S.Pair{S.Bit{b},record(xs)}

def first(xs: List<&2,List<&2,Nat>>, i: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(xs,i,0n,1n)

def last(ys: List<&2,List<&2,Nat>>, j: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(ys,j,0n,2n)

def machine(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, b: Bool, l: Cmp, r: Cmp) -> S.Value:
  +ys = first(xs,i)
  L.guarded(l,S.choose(S.bit(b),S.Good{outcome(ys,True{})},L.guarded(r,S.Good{outcome(last(ys,j),False{})})))

def step(+p: S.Value, key: Nat, tag: Nat, b: Bool) -> S.Value:
  S.seq(p,S.chain(S.seq(p,S.update(S.apply(~S.revise,S.member(p,0n),S.apply(~S.pair,S.word(key),
    S.apply(~S.pair,S.word(0n),S.word(tag)))),p,0n)),+q => S.apply(~S.pair,S.bit(b),q)))

def choose(+u: S.Value, j: Nat) -> S.Value:
  S.chain(u,+v => S.bind(S.second(v),+p => S.choose(S.first(v),
    S.apply(~S.pair,S.bit(True{}),p),step(p,j,2n,False{}))))

def finish(u: S.Value) -> S.Value:
  S.chain(u,+v => S.bind(S.second(v),+p => S.choose(S.first(v),
    S.apply(~S.pair,S.bit(True{}),p),S.apply(~S.pair,S.bit(False{}),p))))

def source(xs: List<&2,List<&2,Nat>>, i: Nat, j: Nat, b: Bool) -> S.Value:
  finish(choose(step(S.Good{record(xs)},i,1n,b),j))

def deliver(+xs: List<&2,List<&2,Nat>>, row: S.Value, b: Bool) -> S.Value:
  S.chain(S.update(row,S.Good{record(xs)},0n),+q => S.apply(~S.pair,S.bit(b),q))

def notify(+xs: List<&2,List<&2,Nat>>, +b: Bool, +o: Cmp) -> S.Value:
  L.guarded(o,S.Good{outcome(xs,b)})

def total_step(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +b: Bool, +o: Cmp) ->
  {deliver(xs,S.within(Cmp.is_lt(o),S.table(ys)),b) == notify(ys,b,o) : S.Value}:
  match o:
    case LT{}: {==}
    case GT{}: {==}
    case EQ{}: {==}

def result(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +b: Bool) ->
  {step(S.Good{record(xs)},i,v,b) == notify(S.replaced(xs,i,0n,v),b,Nat.cmp(i,S.rows(xs))) : S.Value}:
  +ys = S.replaced(xs,i,0n,v)
  %Equal.sym(S.Value,S.set_row(xs,i,0n,v),S.within(Nat.is_lt(i,S.rows(xs)),S.table(ys)),L.edit(xs,i,0n,v)) :
    {deliver(xs,_,b) == notify(ys,b,Nat.cmp(i,S.rows(xs))) : S.Value}
  total_step(xs,ys,b,Nat.cmp(i,S.rows(xs)))

def final(+ys: List<&2,List<&2,Nat>>, +o: Cmp) ->
  {finish(notify(ys,False{},o)) == notify(ys,False{},o) : S.Value}:
  match o:
    case LT{}: {==}
    case GT{}: {==}
    case EQ{}: {==}

def second(+ys: List<&2,List<&2,Nat>>, +j: Nat) ->
  {finish(step(S.Good{record(ys)},j,2n,False{})) ==
   notify(last(ys,j),False{},Nat.cmp(j,S.rows(ys))) : S.Value}:
  +out = notify(last(ys,j),False{},Nat.cmp(j,S.rows(ys)))
  %Equal.sym(S.Value,step(S.Good{record(ys)},j,2n,False{}),out,result(ys,j,2n,False{})) :
    {finish(_) == out : S.Value}
  final(last(ys,j),Nat.cmp(j,S.rows(ys)))

def decide(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +b: Bool, +o: Cmp) ->
  {finish(choose(notify(first(xs,i),b,o),j)) ==
   machine(xs,i,j,b,o,Nat.cmp(j,S.rows(xs))) : S.Value}:
  match b o:
    case True{} LT{}: {==}
    case False{} LT{}:
      +ys = first(xs,i)
      %R.length(xs,i,0n,1n) :
        {finish(step(S.Good{record(ys)},j,2n,False{})) == notify(last(ys,j),False{},Nat.cmp(j,_)) : S.Value}
      second(ys,j)
    case _ EQ{}: {==}
    case _ GT{}: {==}

def agreement(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +b: Bool) ->
  {source(xs,i,j,b) == machine(xs,i,j,b,Nat.cmp(i,S.rows(xs)),Nat.cmp(j,S.rows(xs))) : S.Value}:
  +l = Nat.cmp(i,S.rows(xs))
  %Equal.sym(S.Value,step(S.Good{record(xs)},i,1n,b),notify(first(xs,i),b,l),result(xs,i,1n,b)) :
    {finish(choose(_,j)) == machine(xs,i,j,b,l,Nat.cmp(j,S.rows(xs))) : S.Value}
  decide(xs,i,j,b,l)

def after(+xs: List<&2,List<&2,Nat>>, +i: Nat, j: Nat, +b: Bool) -> S.Atom:
  +ys = first(xs,i)
  outcome(Bool.pick(List<&2,List<&2,Nat>>,b,ys,last(ys,j)),b)

def entry(b: Bool, l: Cmp, r: Cmp) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(Cmp.is_lt(l)),
    S.binary(S.Or{},S.Exact{},S.bit(b),S.bit(Cmp.is_lt(r))))

def success(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +b: Bool, +l: Cmp, +r: Cmp,
            ok: T.Active(entry(b,l,r))) ->
  {machine(xs,i,j,b,l,r) == S.Good{after(xs,i,j,b)} : S.Value}:
  match b l r:
    case True{} LT{} _: {==}
    case False{} LT{} LT{}: {==}
    case False{} LT{} EQ{}: match ok:
    case False{} LT{} GT{}: match ok:
    case _ EQ{} _: match ok:
    case _ GT{} _: match ok:
