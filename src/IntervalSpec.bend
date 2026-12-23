import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D

# A search of the rows first, first+1, ... for a key in their first cell.
# Broken is a failed step: a row outside the table, a sum that does not
# fit in a debug build, or more rounds than the source allows.
type Reply is Data:
  Broken{}
  Missing{}
  At{row: Nat}

def need(ok: Bool, r: Reply) -> Reply:
  Bool.pick(Reply,ok,r,Broken{})

def fits(p: S.Policy, op: S.Math, x: Nat, y: Nat) -> Bool:
  match p:
    case S.Exact{}: S.safe(op,63n,x,y)
    case S.Modulo{m}: True{}

def less(x: Nat, y: Nat) -> Bool:
  Cmp.is_lt(Z.compare(x,y))

def plus(x: Nat, y: Nat) -> Nat:
  S.sum(64n,x,y)

def minus(x: Nat, y: Nat) -> Nat:
  S.difference(64n,x,y)

def key(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  D.wide(S.cell(S.row_at(xs,i),0n))

# One round of the short search, at row j.
def looked(more: Bool, sum: Bool, inside: Bool, hit: Bool, step: Bool, +j: Nat, next: Reply) -> Reply:
  Bool.pick(Reply,more,need(sum,need(inside,Bool.pick(Reply,hit,At{j},need(step,next)))),Missing{})

def scan(n: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +first: Nat, +count: Nat, +i: Nat) -> Reply:
  match n:
    case 0n: Broken{}
    case 1n+k:
      +j = plus(first,i)
      looked(less(i,count),fits(p,S.Plus{},first,i),Nat.is_lt(j,S.rows(xs)),Nat.is_eq(key(xs,j),x),
        fits(p,S.Plus{},i,1n),j,scan(k,p,xs,x,first,count,plus(i,1n)))

def middle(+low: Nat, high: Nat) -> Nat:
  plus(low,S.signed_shift(minus(high,low),1n))

# One round of the halving search, at row j.
def halved(more: Bool, width: Bool, sum: Bool, inside: Bool, hit: Bool, below: Bool, step: Bool, j: Nat, upper: Reply, lower: Reply) -> Reply:
  Bool.pick(Reply,more,need(width,need(sum,need(inside,Bool.pick(Reply,hit,At{j},Bool.pick(Reply,below,need(step,upper),lower))))),Missing{})

def halve(n: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +low: Nat, +high: Nat) -> Reply:
  match n:
    case 0n: Broken{}
    case 1n+ +k:
      +j = middle(low,high)
      halved(less(low,high),fits(p,S.Minus{},high,low),fits(p,S.Plus{},low,S.signed_shift(minus(high,low),1n)),
        Nat.is_lt(j,S.rows(xs)),Nat.is_eq(key(xs,j),x),less(key(xs,j),x),fits(p,S.Plus{},j,1n),j,
        halve(k,p,xs,x,plus(j,1n),high),halve(k,p,xs,x,low,j))

# Fewer than eight rows are read in order.
def chosen(+n: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +first: Nat, +count: Nat) -> Reply:
  Bool.pick(Reply,Nat.is_eq(count,0n),Missing{},Bool.pick(Reply,less(count,8n),scan(n,p,xs,x,first,count,0n),
    need(fits(p,S.Plus{},first,count),halve(n,p,xs,x,first,plus(first,count)))))

def find(+n: Nat, +p: S.Policy, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +set: Nat, +x: Nat) -> Reply:
  need(Nat.is_lt(set,S.rows(sets)),chosen(n,p,xs,x,D.wide(S.cell(S.row_at(sets,set),0n)),D.wide(S.cell(S.row_at(sets,set),1n))))

# S.paced returns its limit, so there are always 65 rounds.
def result(p: S.Policy, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, set: Nat, x: Nat) -> Reply:
  find(S.paced(S.rows(xs),65n),p,sets,xs,S.bits64(set),S.bits64(x))

def value(r: Reply) -> S.Value:
  match r:
    case Broken{}: S.Fault{}
    case Missing{}: S.boundary(True{},0n)
    case At{i}: S.word(i)
