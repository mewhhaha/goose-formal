import Base
import ./Semantics.bend as S
import ./TypeSize.bend as Y
import ./UnsignedQuery.bend as U
import ./ArrayDecision.bend as D
import ./ArrayGuard.bend as G

# Integer counts retain both an explicit bounds check and the check
# on the address used for each load.
def count(order: Cmp, next: S.Value) -> S.Value:
  +c = order
  G.branch(Cmp.is_ge(c),S.Fault{},G.branch(Cmp.is_lt(c),next,S.Fault{}))

def tail(record: Bool, tag: Bool, +distinct: Bool, integer: Bool,
         x: Cmp, y: Cmp, counts: Bool, signs: S.Value) -> S.Value:
  loaded = count(x,count(y,G.branch(counts,G.yes(),signs)))
  G.branch(record,S.bit(distinct),G.branch(Bool.not(tag),
    G.branch(Bool.not(integer),G.no(),loaded),S.bit(distinct)))

def test(+a: Nat, distinct: Bool, x: Cmp, y: Cmp, counts: Bool, signs: S.Value) -> S.Value:
  tail(Nat.is_eq(a,8n),Nat.is_eq(a,9n),distinct,Nat.is_eq(a,3n),x,y,counts,signs)

def final(+a: Bool, +b: Bool, +record: Bool, +tag: Bool, +distinct: Bool,
          +integer: Bool, +counts: Bool, +signs: S.Value, +out: Bool,
          ok: {signs == S.bit(out) : S.Value}) ->
  {G.branch(a,G.branch(b,tail(record,tag,distinct,integer,LT{},LT{},counts,signs),G.yes()),G.yes()) ==
   S.bit(Bool.or(Bool.not(a),Bool.or(Bool.not(b),Bool.pick(Bool,Bool.or(record,tag),distinct,
      Bool.and(integer,Bool.or(counts,out)))))) : S.Value}:
  match a b record tag integer counts:
    case False{} _ _ _ _ _: {==}
    case True{} False{} _ _ _ _: {==}
    case True{} True{} True{} _ _ _: {==}
    case True{} True{} False{} True{} _ _: {==}
    case True{} True{} False{} False{} False{} _: {==}
    case True{} True{} False{} False{} True{} True{}: {==}
    case True{} True{} False{} False{} True{} False{}: ok

def classify(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, signs: S.Value) -> S.Value:
  +x = S.row_at(xs,i)
  +n = S.rows(xs)
  counts = Nat.is_ne(S.cell(x,2n),S.cell(S.row_at(xs,j),2n))
  test(S.cell(x,0n),Nat.is_ne(i,j),Nat.cmp(i,n),Nat.cmp(j,n),counts,signs)

def prove(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool, +signs: S.Value,
          ok: {signs == S.bit(D.different(U.answer(xs,i),U.answer(xs,j))) : S.Value}) ->
  {G.kinds(xs,i,j,G.branch(Nat.is_eq(Y.answer(xs,i,w),Y.answer(xs,j,w)),
     classify(xs,i,j,signs),G.yes())) == S.bit(D.elements(xs,i,j,w)) : S.Value}:
  +x = S.row_at(xs,i)
  +y = S.row_at(xs,j)
  +a = S.cell(x,0n)
  +b = S.cell(y,0n)
  +c = Nat.is_eq(a,b)
  +d = Nat.is_eq(Y.answer(xs,i,w),Y.answer(xs,j,w))
  +ids = Nat.is_ne(i,j)
  +counts = Nat.is_ne(S.cell(x,2n),S.cell(y,2n))
  +out = D.different(U.answer(xs,i),U.answer(xs,j))
  G.safe(True{},S.rows(xs),i,j,D.compare(a,b,Bool.not(d),ids,counts,out),
    +u => +v => G.branch(c,G.branch(d,test(a,ids,u,v,counts,signs),G.yes()),G.yes()),
    final(c,d,Nat.is_eq(a,8n),Nat.is_eq(a,9n),ids,Nat.is_eq(a,3n),counts,signs,out,ok))
