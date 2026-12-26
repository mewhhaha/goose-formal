import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./NodeLinks.bend as J
import ./ConstantWrap.bend as X

# The compiled code compares its cursor with the end of the byte that it
# has just appended. Both are the old length and one more.
def end(+xs: List<&2,Nat>, +w: Nat) -> {Nat.cmp(Nat.add(S.count(xs),1n),S.count(S.append(xs,w))) == EQ{} : Cmp}:
  match xs:
    case Nil{}: {==}
    case x <> rest: end(rest,w)

# Subtracting one from the new length is safe when that length fits
# in a nonnegative i64. No assumption on the row's contents is needed.
def last(+xs: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>,
         fits: {False{} == Z.high(63n,1n+S.rows(xs)) : Bool}) ->
  {True{} == S.safe(S.Minus{},63n,S.rows(S.extend_cells(xs,cells)),1n) : Bool}:
  %Equal.sym(Nat,S.rows(S.extend_cells(xs,cells)),1n+S.rows(xs),J.length(xs,cells)) :
    {True{} == S.safe(S.Minus{},63n,_,1n) : Bool}
  Equal.sym(Bool,S.safe(S.Minus{},63n,1n+S.rows(xs),1n),True{},
    X.positive(63n,S.rows(xs),Equal.sym(Bool,False{},Z.high(63n,1n+S.rows(xs)),fits),{==}))
