import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Entry
import ./Semantics.bend as S
import ./Signed.bend as Z

def mark_key() -> Nat:
  255n

def record(xs: List<&2,List<&2,Nat>>, island: Nat, marks: List<&2,List<&2,Nat>>, act: Nat, dirty: Bool) -> S.Atom:
  S.Field{1n,S.Table{xs},S.Field{155n,S.Word{island},S.Field{mark_key(),S.Table{marks},
    S.Field{257n,S.Word{act},S.Field{258n,S.Bit{dirty},S.EmptyRecord{}}}}}}

def current(+xs: List<&2,List<&2,Nat>>, +island: Nat, +i: Nat) -> Bool:
  +row = S.row_at(xs,i)
  Bool.or(Nat.is_eq(B.extend(31n,32n,S.cell(row,1n)),island),Nat.is_eq(B.extend(31n,32n,S.cell(row,13n)),island))

def active(act: Nat, dirty: Bool, i: Nat) -> Bool:
  Bool.and(Bool.and(Cmp.is_gt(Z.compare32(act,0n)),Bool.not(dirty)),Cmp.is_gt(Z.compare(i,0n)))

# Preserve the old row count whenever the selected row exists.
# Otherwise fill the gap up to the number of roots with zeroes.
def ready(+marks: List<&2,List<&2,Nat>>, n: Nat, i: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,Nat.is_lt(i,S.rows(marks)),marks,
    S.join_rows(marks,S.repeated_cells(S.shortfall(S.rows(marks),n),[S.Scalar{0n}])))

def final(+xs: List<&2,List<&2,Nat>>, +island: Nat, +marks: List<&2,List<&2,Nat>>, +act: Nat, +dirty: Bool, +i: Nat) -> S.Atom:
  Bool.pick(S.Atom,Bool.and(active(act,dirty,i),current(xs,island,i)),
    record(xs,island,S.replaced(ready(marks,S.rows(xs),i),i,0n,act),act,dirty),
    record(xs,island,marks,act,dirty))

law marked:
  for +xs: List<&2,List<&2,Nat>>
  for +island: Nat
  for +marks: List<&2,List<&2,Nat>>
  for +act: Nat
  for +dirty: Bool
  for +i: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,island,marks,act,dirty,i),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,island,marks,act,dirty,i) == S.Good{final(xs,island,marks,act,dirty,i)} : S.Value}
