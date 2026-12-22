import Base
import ./Bits.bend as B
import ./BitmapMath.bend as N
import ./BitmapSummary.bend as D
import ./Semantics.bend as S
import ./Trailing.bend as T

# Search in index order in the data array. No summary word is consulted.
# One unit of fuel per group suffices. The proof rules out fuel exhaustion
# while a group remains in bounds.
def missing() -> S.Atom:
  S.Limit{True{},0n}

def in_table(i: Nat,limit: Nat,result: S.Atom) -> S.Atom:
  Bool.pick(S.Atom,Nat.is_lt(i,limit),result,missing())

def at(i: Nat,bit: Nat) -> S.Atom:
  S.Word{Nat.add(D.base(i),bit)}

def leaf(+xs: List<&2,List<&2,Nat>>,+i: Nat) -> S.Atom:
  at(i,T.first(B.digits(64n,D.word(xs,i))))

def choose(+bits: List<&2,Bool>,k: Nat,hit: @i:Nat -> S.Atom,miss: S.Atom) -> S.Atom:
  Bool.pick(S.Atom,B.uniform(False{},bits),miss,hit(Nat.add(k,T.first(bits))))

def group(+xs: List<&2,List<&2,Nat>>,+g: Nat,+k: Nat,more: S.Atom) -> S.Atom:
  choose(B.skip(k,D.flags(xs,g)),k,i => leaf(xs,Nat.add(D.base(g),i)),more)

# Bounds are determined from the data array, even for a partial final
# group. The length of the directory supplies only a recursion budget.
def available(+xs: List<&2,List<&2,Nat>>,g: Nat,result: S.Atom) -> S.Atom:
  in_table(D.base(g),S.rows(xs),result)

def scan(n: Nat,+xs: List<&2,List<&2,Nat>>,+g: Nat,k: Nat) -> S.Atom:
  match n:
    case 0n: missing()
    case 1n+t:
      group(xs,g,k,available(xs,1n+g,scan(t,xs,1n+g,0n)))

def rest(+xs: List<&2,List<&2,Nat>>,+limit: Nat,+next: Nat) -> S.Atom:
  +g = B.high(6n,next)
  available(xs,g,scan(1n+limit,xs,g,B.low(6n,next)))

# The first eligible bit can be inside this word. Start at its bit offset.
def initial(+xs: List<&2,List<&2,Nat>>,limit: Nat,+i: Nat,+k: Nat) -> S.Atom:
  choose(B.skip(k,B.digits(64n,D.word(xs,i))),k,b => at(i,b),rest(xs,limit,1n+i))

def from_cell(+xs: List<&2,List<&2,Nat>>,limit: Nat,+cell: Nat) -> S.Atom:
  +i = B.high(6n,cell)
  in_table(i,S.rows(xs),initial(xs,limit,i,B.low(6n,cell)))

def next(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,after: Nat) -> S.Atom:
  from_cell(xs,S.rows(ys),N.cell(after))
