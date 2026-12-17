import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z

# Follow only N_UNARY nodes marked synthetic, widening the signed left link.
def test() -> S.Gate:
  S.BitSet{1n,34n}

def gate() -> S.Gate:
  S.Both{S.TagIs{2n,True{},18n},test()}

def follow(n: Nat, xs: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  S.follow(n,xs,7n,True{},gate(),i)

def endpoint(+xs: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  follow(1n+S.rows(xs),xs,i)

def other(storage: Bool, place: Bool) -> S.Value:
  Bool.pick(S.Value,storage,S.bit(place),S.boundary(True{},0n))

# The same resolved symbol drives two decisions. A missing variable
# counts as a storage place. Only a linear variable yields its index.
def variable(storage: Bool,+i: Nat,linear: Bool) -> S.Value:
  match storage:
    case True{}: S.bit(Bool.not(linear))
    case False{}: Bool.pick(S.Value,linear,S.word(i),S.boundary(True{},0n))

def check(+storage: Bool, negative: Bool, inside: Bool, i: Nat, linear: Bool) -> S.Value:
  Bool.pick(S.Value,negative,other(storage,True{}),S.within(inside,variable(storage,i,linear)))

def entry(+storage: Bool, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  check(storage,Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys)),i,
        Bool.not(Nat.is_eq(S.cell(S.row_at(ys,i),14n),0n)))

def lookup(+storage: Bool, negative: Bool, past: Bool, inside: Bool, v: S.Value) -> S.Value:
  Bool.pick(S.Value,Bool.or(negative,past),other(storage,True{}),S.within(inside,v))

def name(+storage: Bool,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+symbol: Nat) -> S.Value:
  lookup(storage,Cmp.is_lt(Z.compare(symbol,0n)),Cmp.is_ge(Z.compare(symbol,S.rows(zs))),
         Nat.is_lt(symbol,S.rows(zs)),entry(storage,ys,S.cell(S.row_at(zs,symbol),0n)))

def classify(+storage: Bool, negative: Bool, inside: Bool,+kind: Nat, found: S.Value) -> S.Value:
  +place = Bool.or(Nat.is_eq(kind,21n),Nat.is_eq(kind,22n))
  Bool.pick(S.Value,negative,other(storage,False{}),S.within(inside,
    Bool.pick(S.Value,Nat.is_eq(kind,17n),found,other(storage,place))))

def terminal(+storage: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  +node = S.row_at(xs,i)
  classify(storage,Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),B.extend(31n,32n,S.cell(node,2n)),
    name(storage,ys,zs,B.extend(31n,32n,S.cell(node,11n))))

def finish(storage: Bool,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,zs: List<&2,List<&2,Nat>>,v: S.Value) -> S.Value:
  match v:
    case S.Good{S.Word{i}}: terminal(storage,xs,ys,zs,i)
    case _: S.Fault{}

def result(+storage: Bool,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  finish(storage,xs,ys,zs,endpoint(xs,i))
