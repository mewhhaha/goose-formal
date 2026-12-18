import Base
import ./Semantics.bend as S
import ./Token.bend as T
import ./ListLinks.bend as L
import ./MemoRows.bend as R
import ./QueryWrite.bend as D
import ./QueryEffect.bend as E
import ./QueryGuards.bend as Q

# After a conditional class query each arm writes a second key.
def write(k: Bool, +p: S.Value, +j: Nat, +t: Nat) -> S.Value:
  change = S.apply(~S.pair,S.word(j),S.apply(~S.pair,S.word(0n),S.word(t)))
  Bool.pick(S.Value,k,Q.setter(p,j,t),S.seq(p,S.update(S.apply(~S.revise,S.member(p,0n),change),p,0n)))

def inspect(k: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) -> S.Value:
  Bool.pick(S.Value,k,Q.call(S.Good{E.record(xs)},i,v,S.Word{v}),D.finish(D.put(xs,i,v),S.Word{v}))

def check(u: S.Value) -> S.Value:
  S.chain(u,+r => S.bind(S.second(r),+p => S.apply(~S.pair,
    S.binary(S.Eq{},S.Exact{},S.first(r),S.word(1n)),p)))

def finish(+k: Bool, u: S.Value, +j: Nat) -> S.Value:
  S.chain(u,+r => S.bind(S.second(r),+p => S.bind(S.first(r),+b =>
    S.chain(S.choose(b,write(k,p,j,2n),write(k,p,j,3n)),+q => S.apply(~S.pair,b,q)))))

def source(+k: Bool, +xs: List<&2,List<&2,Nat>>, i: Nat, j: Nat, v: Nat, b: Bool) -> S.Value:
  finish(k,S.choose(S.bit(b),check(inspect(k,xs,i,v)),S.Good{E.outcome(xs,False{})}),j)

def set(ys: List<&2,List<&2,Nat>>, j: Nat, t: Nat, b: Bool, o: Cmp) -> S.Value:
  D.run(S.replaced(ys,j,0n,t),o,S.Bit{b})

def branch(+ys: List<&2,List<&2,Nat>>, +j: Nat, +hit: Bool, +o: Cmp) -> S.Value:
  S.choose(S.bit(Bool.not(hit)),set(ys,j,3n,hit,o),set(ys,j,2n,hit,o))

def machine(+xs: List<&2,List<&2,Nat>>, i: Nat, +j: Nat, +v: Nat, b: Bool, l: Cmp, +r: Cmp) -> S.Value:
  S.choose(S.bit(b),L.guarded(l,branch(S.replaced(xs,i,0n,v),j,Nat.is_eq(v,1n),r)),
    set(xs,j,3n,False{},r))

def stored(+k: Bool, +xs: List<&2,List<&2,Nat>>, +j: Nat, +t: Nat) ->
  {write(k,S.Good{E.record(xs)},j,t) == D.write(S.replaced(xs,j,0n,t),Nat.cmp(j,S.rows(xs))) : S.Value}:
  match k:
    case True{}: Q.store(xs,j,t)
    case False{}:
      Equal.sym(S.Value,D.write(S.replaced(xs,j,0n,t),Nat.cmp(j,S.rows(xs))),D.put(xs,j,t),D.store(xs,j,t))

def bound(+k: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {inspect(k,xs,i,v) == D.run(S.replaced(xs,i,0n,v),Nat.cmp(i,S.rows(xs)),S.Word{v}) : S.Value}:
  match k:
    case True{}: Q.checked(xs,i,v,S.Word{v})
    case False{}:
      Equal.sym(S.Value,D.run(S.replaced(xs,i,0n,v),Nat.cmp(i,S.rows(xs)),S.Word{v}),
        D.finish(D.put(xs,i,v),S.Word{v}),D.bound(xs,i,v,S.Word{v}))

def emit(+k: Bool, +xs: List<&2,List<&2,Nat>>, +j: Nat, +t: Nat, +b: Bool) ->
  {D.finish(write(k,S.Good{E.record(xs)},j,t),S.Bit{b}) == set(xs,j,t,b,Nat.cmp(j,S.rows(xs))) : S.Value}:
  +ys = S.replaced(xs,j,0n,t)
  +o = Nat.cmp(j,S.rows(xs))
  %Equal.sym(S.Value,write(k,S.Good{E.record(xs)},j,t),D.write(ys,o),stored(k,xs,j,t)) :
    {D.finish(_,S.Bit{b}) == set(xs,j,t,b,o) : S.Value}
  Equal.sym(S.Value,set(xs,j,t,b,o),D.finish(D.write(ys,o),S.Bit{b}),D.return_value(ys,o,S.Bit{b}))

def written(+k: Bool, +xs: List<&2,List<&2,Nat>>, +j: Nat, +b: Bool) ->
  {finish(k,S.Good{E.outcome(xs,b)},j) == branch(xs,j,b,Nat.cmp(j,S.rows(xs))) : S.Value}:
  match b:
    case True{}: emit(k,xs,j,2n,True{})
    case False{}: emit(k,xs,j,3n,False{})

def active(+k: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat, +o: Cmp) ->
  {finish(k,check(D.run(S.replaced(xs,i,0n,v),o,S.Word{v})),j) ==
   machine(xs,i,j,v,True{},o,Nat.cmp(j,S.rows(xs))) : S.Value}:
  match o:
    case LT{}:
      +ys = S.replaced(xs,i,0n,v)
      +b = Nat.is_eq(v,1n)
      %R.length(xs,i,0n,v) :
        {finish(k,S.Good{E.outcome(ys,b)},j) == branch(ys,j,b,Nat.cmp(j,_)) : S.Value}
      written(k,ys,j,b)
    case EQ{}: {==}
    case GT{}: {==}

def agreement(+k: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat, +b: Bool) ->
  {source(k,xs,i,j,v,b) == machine(xs,i,j,v,b,Nat.cmp(i,S.rows(xs)),Nat.cmp(j,S.rows(xs))) : S.Value}:
  match b:
    case False{}: emit(k,xs,j,3n,False{})
    case True{}:
      +ys = S.replaced(xs,i,0n,v)
      +l = Nat.cmp(i,S.rows(xs))
      %Equal.sym(S.Value,inspect(k,xs,i,v),D.run(ys,l,S.Word{v}),bound(k,xs,i,v)) :
        {finish(k,check(_),j) == machine(xs,i,j,v,True{},l,Nat.cmp(j,S.rows(xs))) : S.Value}
      active(k,xs,i,j,v,l)

def final(+ys: List<&2,List<&2,Nat>>, j: Nat, +hit: Bool) -> S.Atom:
  E.outcome(S.replaced(ys,j,0n,Bool.pick(Nat,hit,2n,3n)),hit)

def after(+xs: List<&2,List<&2,Nat>>, i: Nat, j: Nat, +v: Nat, +b: Bool) -> S.Atom:
  final(Bool.pick(List<&2,List<&2,Nat>>,b,S.replaced(xs,i,0n,v),xs),j,Bool.and(b,Nat.is_eq(v,1n)))

def decided(+ys: List<&2,List<&2,Nat>>, +j: Nat, +hit: Bool) ->
  {branch(ys,j,hit,LT{}) == S.Good{final(ys,j,hit)} : S.Value}:
  match hit:
    case True{}: {==}
    case False{}: {==}

def entry(b: Bool, l: Cmp, r: Cmp) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(Bool.not(b)),S.bit(Cmp.is_lt(l))),
    S.bit(Cmp.is_lt(r)))

def success(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat, +b: Bool, +l: Cmp, +r: Cmp,
            ok: T.Active(entry(b,l,r))) ->
  {machine(xs,i,j,v,b,l,r) == S.Good{after(xs,i,j,v,b)} : S.Value}:
  match b l r:
    case True{} LT{} LT{}: decided(S.replaced(xs,i,0n,v),j,Nat.is_eq(v,1n))
    case True{} LT{} EQ{}: match ok:
    case True{} LT{} GT{}: match ok:
    case True{} EQ{} _: match ok:
    case True{} GT{} _: match ok:
    case False{} _ LT{}: {==}
    case False{} _ EQ{}: match ok:
    case False{} _ GT{}: match ok:
