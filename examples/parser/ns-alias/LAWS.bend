import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Model.bend as M
import ./Safety.bend as Safety
import ./Bits.bend as Bit
import ./Names.bend as N

def absent() -> S.Value:
  S.boundary(True{},0n)

def kind(r: List<&2,Nat>) -> Bool:
  Nat.is_eq(D.wide(S.cell(r,2n)),2n)

def flag(r: List<&2,Nat>) -> Bool:
  Nat.is_ne(Bit.masked(64n,S.cell(r,1n),32n),0n)

def scope(r: List<&2,Nat>) -> Nat:
  D.wide(S.cell(r,12n))

def spelling(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +id: Nat, +token: Nat) -> S.Value:
  N.result(Nat.is_eq(id,token),data,N.load(xs,id),N.load(xs,token))

# Only a namespace declaration marked as an alias compares its
# spelling. Return its scope immediately on the first match.
def select(tag: Bool, alias: Bool, test: S.Value, scope: Nat, +more: S.Value) -> S.Value:
  Bool.pick(S.Value,Bool.and(tag,alias),S.choose(test,S.word(scope),more),more)

def visit(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, token: Nat, +r: List<&2,Nat>, more: S.Value) -> S.Value:
  select(kind(r),flag(r),spelling(data,xs,D.wide(S.cell(r,3n)),token),scope(r),more)

def step(active: Bool, inside: Bool, v: S.Value) -> S.Value:
  Bool.pick(S.Value,active,S.within(inside,v),absent())

def scan(n: Nat, +data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +token: Nat, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      +row = S.row_at(ys,D.wide(i))
      step(Cmp.is_ge(Z.compare32(i,0n)),Nat.is_lt(D.wide(i),S.rows(ys)),
        visit(data,xs,token,row,scan(k,data,xs,ys,token,S.cell(row,6n))))

def start(enabled: Bool, negative: Bool, inside: Bool, v: S.Value) -> S.Value:
  Bool.pick(S.Value,Bool.or(Bool.not(enabled),negative),absent(),S.within(inside,v))

def result(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +root: Nat, +aliases: Bool, +token: Nat) -> S.Value:
  start(aliases,Cmp.is_lt(Z.compare(root,0n)),Nat.is_lt(root,S.rows(ys)),
    scan(1n+S.rows(ys),data,xs,ys,token,D.value(ys,root,4n)))

# This agreement includes faults. Safety.total separately requires
# ordered ranges within p.text for every token on an enabled search
# with nonnegative root, even if a particular match skips the bytes.
law lookup:
  for +data: List<&2,Nat>
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +root: Nat
  for +aliases: Bool
  for +token: Nat
  {M.run(data,xs,ys,root,aliases,token) == result(data,xs,ys,root,aliases,token) : S.Value}
