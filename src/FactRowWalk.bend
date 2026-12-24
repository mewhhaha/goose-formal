import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./RowSlot.bend as R
import ./ListLinks.bend as L
import ./FactRow.bend as Q
import ./FactRowSource.bend as V

# One visit of the source loop at the slot value s.
def look(+r: S.Value, +s: S.Value, +a: S.Value, +f: S.Value, +d: S.Value, +p: S.Policy, more: S.Value, finish: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe32{},S.Exact{},s,S.word(0n)),
    S.choose(S.bind(s,+w => S.binary(S.Eq{},S.Exact{},V.cell(r,5n,S.widen32(w),0n),a)),
      S.bind(s,+w => V.two(r,5n,S.widen32(w),1n,f,d,p)),more),finish)

def advance(+s: S.Value, +v: S.Value, +m: S.Value, +p: S.Policy) -> S.Value:
  S.bind(s,+w => S.binary(S.BitAnd{64n},S.Exact{},S.calculate(S.Plus{},False{},p,v,S.word(1n)),m))

def matched(inside: Bool, +eq: Bool, -hit: S.Value, -more: S.Value, +a: Nat, +x: Nat, same: {S.bit(Nat.is_eq(x,a)) == S.bit(eq) : S.Value}) ->
  {S.choose(S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(x)),S.word(a)),hit,more) == S.within(inside,S.choose(S.bit(eq),hit,more)) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      %same : {S.choose(S.binary(S.Eq{},S.Exact{},S.word(x),S.word(a)),hit,more) == S.choose(_,hit,more) : S.Value}
      {==}

def live(+t: Q.Facts, +k: Q.Sought, +i: Nat, +p: S.Policy, -more: S.Value, +finish: S.Value) ->
  {look(Q.record(t),S.word(Q.entry(Q.table(t),i)),S.word(Q.key(k)),S.word(Q.flags(k)),S.word(Q.calls(k)),p,more,finish) ==
   S.choose(S.bit(Q.used(Q.entry(Q.table(t),i))),Q.checked(t,k,i,p,more),finish) : S.Value}:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      +tt : Q.Facts = Q.Facts{xs,ys,zs,n,o}
      +j = Q.link(zs,i)
      +x = S.cell(S.row_at(ys,j),0n)
      +u = S.bit(Q.used(Q.entry(zs,i)))
      +hit = Q.hit(tt,Q.Sought{a,f,d},i,p)
      %matched(Nat.is_lt(j,S.rows(ys)),Nat.is_eq(x,a),hit,more,a,x,{==}) : {look(Q.record(tt),S.word(Q.entry(zs,i)),S.word(a),S.word(f),S.word(d),p,more,finish) == S.choose(u,_,finish) : S.Value}
      %V.merged(tt,V.Entries{},j,1n,f,d,p) : {look(Q.record(tt),S.word(Q.entry(zs,i)),S.word(a),S.word(f),S.word(d),p,more,finish) == S.choose(u,S.choose(S.binary(S.Eq{},S.Exact{},S.within(Nat.is_lt(j,S.rows(ys)),S.word(x)),S.word(a)),_,more),finish) : S.Value}
      {==}

def put(t: S.Value, +n: S.Value, +c: Nat, +x: S.Value) -> S.Value:
  S.apply(~S.revise,t,S.apply(~S.pair,n,S.apply(~S.pair,S.word(c),x)))

def row(+r: S.Value, +a: S.Value, +f: S.Value, +d: S.Value, +p: S.Policy) -> S.Value:
  +n = S.member(r,15n)
  S.chain(S.update(put(put(put(S.member(r,5n),n,0n,a),n,1n,f),n,2n,d),r,5n),
    +r => S.bind(S.update(S.calculate(S.Plus{},False{},p,S.member(r,15n),S.word(1n)),r,15n),+w => w))

# Storing the new entry.
def insertion(+r: S.Value, +v: S.Value, +a: S.Value, +f: S.Value, +d: S.Value, +p: S.Policy) -> S.Value:
  S.choose(S.binary(S.Eq{},S.Exact{},S.member(r,15n),S.length(S.member(r,5n))),S.bind(S.update(S.bit(True{}),r,17n),+w => w),
    S.chain(V.change(r,6n,v,0n,S.cast32(p,S.member(r,15n))),+r => row(r,a,f,d,p)))

def twice(x: S.Value) -> {S.bind(x,+w => w) == x : S.Value}:
  match x:
    case S.Fault{}: {==}
    case S.Good{v}: {==}

def after(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +us: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool, +p: S.Policy, v: S.Value) -> S.Value:
  S.chain(S.update(v,Q.record(Q.Facts{xs,ys,us,n,o}),5n),+r => S.bind(S.update(S.calculate(S.Plus{},False{},p,S.member(r,15n),S.word(1n)),r,15n),+w => w))

def entered(b: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +us: List<&2,List<&2,Nat>>, +n: Nat, +o: Bool, +a: Nat, +f: Nat, +d: Nat, +p: S.Policy,
            +here: {Nat.is_lt(n,S.rows(ys)) == b : Bool}) ->
  {after(xs,ys,us,n,o,p,R.revised([a,f,d],S.table(ys),n,0n)) == S.within(b,Q.grown(n,Q.record(Q.Facts{xs,R.put([a,f,d],ys,n,0n),us,n,o}),p)) : S.Value}:
  match b:
    case False{}:
      +old = R.revised([a,f,d],S.table(ys),n,0n)
      %Equal.sym(S.Value,old,S.within(Nat.is_lt(n,S.rows(ys)),old),R.checked(a,[f,d],ys,n,0n)) : {after(xs,ys,us,n,o,p,_) == S.Fault{} : S.Value}
      %Equal.sym(Bool,Nat.is_lt(n,S.rows(ys)),False{},here) : {after(xs,ys,us,n,o,p,S.within(_,old)) == S.Fault{} : S.Value}
      {==}
    case True{}:
      +new = Q.grown(n,Q.record(Q.Facts{xs,R.put([a,f,d],ys,n,0n),us,n,o}),p)
      %Equal.sym(S.Value,R.revised([a,f,d],S.table(ys),n,0n),S.table(R.put([a,f,d],ys,n,0n)),R.written([a,f,d],ys,n,0n,here)) :
        {after(xs,ys,us,n,o,p,_) == new : S.Value}
      twice(new)
