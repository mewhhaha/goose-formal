import Base
import ./LAWS.bend as L
import ./Model.bend as M
import ./Capture.bend as C
import ./Goose.bend as G
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Append.bend as A

def differs(+v: S.Value, +kind: Nat) -> S.Value:
  S.binary(S.Ne{},S.Exact{},S.widen32(v),S.word(kind))

def both(+a: S.Value, +b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

# The source with the kind of the node as an argument.
def decided(+v: S.Value, +yes: S.Value, +no: S.Value) -> S.Value:
  outside = S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},S.widen32(v),S.word(12n)),
    S.binary(S.SignedGt{},S.Exact{},S.widen32(v),S.word(17n)))
  S.seq(v,S.choose(both(both(both(both(both(both(both(both(outside,differs(v,47n)),differs(v,35n)),differs(v,52n)),
    differs(v,3n)),differs(v,5n)),differs(v,7n)),differs(v,9n)),differs(v,1n)),yes,no))

def wanted(+out: Bool, +e1: Bool, +e2: Bool, +e3: Bool, +e4: Bool, +e5: Bool, +e6: Bool, +e7: Bool, +e8: Bool) -> Bool:
  Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(out,Bool.not(e1)),Bool.not(e2)),Bool.not(e3)),Bool.not(e4)),Bool.not(e5)),Bool.not(e6)),Bool.not(e7)),Bool.not(e8))

# The source evaluates `&&` and `||` only as far as needed.
def joined(+low: Bool, +high: Bool, +e1: Bool, +e2: Bool, +e3: Bool, +e4: Bool, +e5: Bool, +e6: Bool, +e7: Bool, +e8: Bool, +yes: S.Value, +no: S.Value) ->
  {S.choose(both(both(both(both(both(both(both(both(S.binary(S.Or{},S.Exact{},S.bit(low),S.bit(high)),S.bit(Bool.not(e1))),S.bit(Bool.not(e2))),S.bit(Bool.not(e3))),S.bit(Bool.not(e4))),S.bit(Bool.not(e5))),S.bit(Bool.not(e6))),S.bit(Bool.not(e7))),S.bit(Bool.not(e8))),yes,no) ==
   S.choose(S.bit(wanted(Bool.or(low,high),e1,e2,e3,e4,e5,e6,e7,e8)),yes,no) : S.Value}:
  match low high e1 e2 e3 e4 e5 e6 e7 e8:
    case True{} _ True{} _ _ _ _ _ _ _: {==}
    case True{} _ False{} True{} _ _ _ _ _ _: {==}
    case True{} _ False{} False{} True{} _ _ _ _ _: {==}
    case True{} _ False{} False{} False{} True{} _ _ _ _: {==}
    case True{} _ False{} False{} False{} False{} True{} _ _ _: {==}
    case True{} _ False{} False{} False{} False{} False{} True{} _ _: {==}
    case True{} _ False{} False{} False{} False{} False{} False{} True{} _: {==}
    case True{} _ False{} False{} False{} False{} False{} False{} False{} True{}: {==}
    case True{} _ False{} False{} False{} False{} False{} False{} False{} False{}: {==}
    case False{} True{} True{} _ _ _ _ _ _ _: {==}
    case False{} True{} False{} True{} _ _ _ _ _ _: {==}
    case False{} True{} False{} False{} True{} _ _ _ _ _: {==}
    case False{} True{} False{} False{} False{} True{} _ _ _ _: {==}
    case False{} True{} False{} False{} False{} False{} True{} _ _ _: {==}
    case False{} True{} False{} False{} False{} False{} False{} True{} _ _: {==}
    case False{} True{} False{} False{} False{} False{} False{} False{} True{} _: {==}
    case False{} True{} False{} False{} False{} False{} False{} False{} False{} True{}: {==}
    case False{} True{} False{} False{} False{} False{} False{} False{} False{} False{}: {==}
    case False{} False{} _ _ _ _ _ _ _ _: {==}

def selected(+raw: Nat, +yes: S.Value, +no: S.Value) ->
  {decided(S.word(raw),yes,no) == S.choose(S.bit(L.followed(L.extended(raw))),yes,no) : S.Value}:
  +k = L.extended(raw)
  joined(Cmp.is_lt(Z.compare(k,12n)),Cmp.is_gt(Z.compare(k,17n)),Nat.is_eq(k,47n),Nat.is_eq(k,35n),Nat.is_eq(k,52n),Nat.is_eq(k,3n),Nat.is_eq(k,5n),Nat.is_eq(k,7n),Nat.is_eq(k,9n),Nat.is_eq(k,1n),yes,no)

def either(+b: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) ->
  {S.choose(S.bit(b),S.put(0n,S.table(xs),S.blank()),S.put(0n,S.table(ys),S.blank())) ==
   S.put(0n,S.table(Bool.pick(List<&2,List<&2,Nat>>,b,xs,ys)),S.blank()) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def L.push(nodes,work,id,allowed):
  +nodes = nodes
  +work = work
  +id = id
  +inside = Nat.is_lt(id,S.rows(nodes))
  +raw = S.cell(S.row_at(nodes,id),2n)
  +follow = L.followed(L.kind(nodes,id))
  +more = S.extend_cells(work,[S.Scalar{id}])
  +yes = S.put(0n,S.table(more),S.blank())
  +no = S.put(0n,S.table(work),S.blank())
  +goal = S.put(0n,S.table(Bool.pick(List<&2,List<&2,Nat>>,follow,more,work)),S.blank())
  %Equal.sym(Bool,inside,True{},A.truth(inside,allowed)) : {decided(S.within(_,S.word(raw)),yes,no) == goal : S.Value}
  Equal.trans(S.Value,decided(S.word(raw),yes,no),S.choose(S.bit(follow),yes,no),goal,
    selected(raw,yes,no),either(follow,more,work))

def Safety.total(nodes,work,id,allowed):
  +nodes = nodes
  +work = work
  +id = id
  +rows = Bool.pick(List<&2,List<&2,Nat>>,L.followed(L.kind(nodes,id)),S.extend_cells(work,[S.Scalar{id}]),work)
  (S.Field{0n,S.Table{rows},S.EmptyRecord{}},L.push(nodes,work,id,allowed))

def Safety.satisfiable():
  ([[]],(Nil{},(0n,{==})))
