import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./RowSlot.bend as R

# The fact collector adds flags and calls for one symbol. Without slots it
# writes the row of the symbol. With slots it probes a hash table of entry
# numbers, where a negative number marks a free slot, and adds an entry for
# a symbol that has none.
type Facts is Data:
  Facts{xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>, n: Nat, over: Bool}

type Sought is Data:
  Sought{a: Nat, f: Nat, d: Nat}

def record(t: Facts) -> S.Value:
  match t:
    case Facts{xs,ys,zs,n,o}:
      S.put(3n,S.table(xs),S.put(5n,S.table(ys),S.put(6n,S.table(zs),S.put(15n,S.word(n),S.put(17n,S.bit(o),S.blank())))))

def table(+t: Facts) -> List<&2,List<&2,Nat>>:
  match t:
    case Facts{xs,ys,zs,n,o}: zs

def slots(+t: Facts) -> Nat:
  S.rows(table(t))

def key(+k: Sought) -> Nat:
  match k:
    case Sought{a,f,d}: a

def flags(+k: Sought) -> Nat:
  match k:
    case Sought{a,f,d}: f

def calls(+k: Sought) -> Nat:
  match k:
    case Sought{a,f,d}: d

def entry(+zs: List<&2,List<&2,Nat>>, +i: Nat) -> Nat:
  S.cell(S.row_at(zs,i),0n)

# A slot holds an i32. The entry number is its sign extension.
def link(+zs: List<&2,List<&2,Nat>>, +i: Nat) -> Nat:
  B.extend(31n,32n,entry(zs,i))

def used(+e: Nat) -> Bool:
  Cmp.is_ge(Z.order(Z.high(31n,e),False{},e,0n))

def either(+x: Nat, +f: Nat) -> Nat:
  B.value(B.union(B.digits(32n,x),B.digits(32n,f)))

def flagged(+ys: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +f: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(ys,i,c,either(S.cell(S.row_at(ys,i),c),f))

# The second sum reads the row again after the flags are stored.
def added(+ys: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +d: Nat, +p: S.Policy) -> S.Value:
  S.calculate_at(31n,S.Plus{},False{},p,S.word(S.cell(S.row_at(ys,i),c)),S.word(d))

def stored(+ys: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +v: S.Value) -> S.Value:
  S.apply(~S.revise,S.table(ys),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(c),v)))

def merged(+ys: List<&2,List<&2,Nat>>, +i: Nat, +c: Nat, +f: Nat, +d: Nat, +p: S.Policy) -> S.Value:
  +ts = flagged(ys,i,c,f)
  S.within(Nat.is_lt(i,S.rows(ys)),stored(ts,i,1n+c,added(ts,i,1n+c,d,p)))

def direct(+t: Facts, +k: Sought, +p: S.Policy) -> S.Value:
  match t k:
    case Facts{+xs,+ys,+zs,+n,+o} Sought{+a,+f,+d}: S.update(merged(xs,a,0n,f,d,p),record(Facts{xs,ys,zs,n,o}),3n)

def hit(+t: Facts, +k: Sought, +i: Nat, +p: S.Policy) -> S.Value:
  match t k:
    case Facts{+xs,+ys,+zs,+n,+o} Sought{+a,+f,+d}: S.update(merged(ys,link(zs,i),1n,f,d,p),record(Facts{xs,ys,zs,n,o}),5n)

def number(+n: Nat, +p: S.Policy) -> S.Value:
  S.cast32(p,S.word(n))

def grown(+n: Nat, +r: S.Value, +p: S.Policy) -> S.Value:
  S.update(S.calculate(S.Plus{},False{},p,S.word(n),S.word(1n)),r,15n)

def placed(+t: Facts, +k: Sought, +i: Nat, +p: S.Policy) -> S.Value:
  match t k:
    case Facts{+xs,+ys,+zs,+n,+o} Sought{+a,+f,+d}:
      S.seq(number(n,p),S.within(Nat.is_lt(i,S.rows(zs)),S.within(Nat.is_lt(n,S.rows(ys)),
        grown(n,record(Facts{xs,R.put([a,f,d],ys,n,0n),S.replaced(zs,i,0n,B.low(32n,n)),n,o}),p))))

def insert(+t: Facts, +k: Sought, +i: Nat, +p: S.Policy) -> S.Value:
  match t:
    case Facts{+xs,+ys,+zs,+n,+o}:
      S.choose(S.bit(Nat.is_eq(n,S.rows(ys))),record(Facts{xs,ys,zs,n,True{}}),placed(Facts{xs,ys,zs,n,o},k,i,p))

# The entry of a used slot decides between a match and the next slot.
def checked(+t: Facts, +k: Sought, +i: Nat, +p: S.Policy, more: S.Value) -> S.Value:
  match t k:
    case Facts{+xs,+ys,+zs,+n,+o} Sought{+a,+f,+d}:
      S.within(Nat.is_lt(link(zs,i),S.rows(ys)),
        S.choose(S.bit(Nat.is_eq(S.cell(S.row_at(ys,link(zs,i)),0n),a)),hit(Facts{xs,ys,zs,n,o},Sought{a,f,d},i,p),more))

# One visit of the probe. The row of a new entry is q.
def visit(+t: Facts, +k: Sought, +q: Sought, +i: Nat, +p: S.Policy, more: S.Value) -> S.Value:
  +zs = table(t)
  S.within(Nat.is_lt(i,S.rows(zs)),S.choose(S.bit(used(entry(zs,i))),checked(t,k,i,p,more),insert(t,q,i,p)))

def step(+i: Nat, +mask: Nat, +p: S.Policy) -> S.Value:
  S.binary(S.BitAnd{64n},S.Exact{},S.calculate(S.Plus{},False{},p,S.word(i),S.word(1n)),S.word(mask))

def next(+i: Nat, +mask: Nat) -> Nat:
  B.masked(64n,S.sum(64n,i,1n),mask)

def find(n: Nat, +t: Facts, +k: Sought, +q: Sought, +mask: Nat, +i: Nat, +p: S.Policy) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+j: visit(t,k,q,i,p,S.seq(step(i,mask,p),find(j,t,k,q,mask,next(i,mask),p)))

def home(+a: Nat, +mask: Nat) -> Nat:
  B.masked(64n,B.exclusive(64n,a,S.signed_shift(a,11n)),mask)

def last(+n: Nat) -> Nat:
  S.difference(64n,n,1n)

def probed(+t: Facts, +k: Sought, +q: Sought, +p: S.Policy) -> S.Value:
  +m = last(slots(t))
  S.seq(S.calculate(S.Minus{},False{},p,S.word(slots(t)),S.word(1n)),find(1n+slots(t),t,k,q,m,home(key(k),m),p))

def result(+t: Facts, +k: Sought, +p: S.Policy) -> S.Value:
  S.choose(S.bit(Nat.is_eq(slots(t),0n)),direct(t,k,p),probed(t,k,k,p))
