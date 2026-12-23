import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D

# Follow the links of one table until a row has another kind. The
# number of visits comes from this table and from no other table.
def link(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  D.wide(D.value(xs,i,2n))

def walk(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      Bool.pick(S.Value,Cmp.is_lt(Z.compare(i,0n)),S.word(i),S.within(Nat.is_lt(i,S.rows(xs)),
        Bool.pick(S.Value,Nat.is_eq(D.value(xs,i,1n),18n),walk(k,xs,link(xs,i)),S.word(i))))

def then(v: S.Value, f: @+i:Nat -> S.Value) -> S.Value:
  match v:
    case S.Good{S.Word{i}}: f(i)
    case _: S.Fault{}

def endpoint(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  walk(1n+S.rows(xs),xs,i)

def next(+ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  Bool.pick(S.Value,Cmp.is_lt(Z.compare(i,0n)),S.boundary(True{},0n),endpoint(ys,i))

# The endpoint in the first table is the start in the second.
def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  then(endpoint(xs,i),+u => next(ys,u))
