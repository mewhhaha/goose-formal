import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Tables.bend as T
import ./LAWS.bend as Laws
import ./PROOF.bend as P
import ./Target.bend as Target

# The second comparison only runs when both header loads succeed
# and agree. Its two explicit bounds checks can then be removed.
def reads(+x: Cmp, +y: Cmp, +extra: Nat, +a: List<&2,Nat>, +b: List<&2,Nat>) -> S.Value:
  +headers = Nat.is_eq(S.cell(a,1n),S.cell(b,1n))
  +types = Nat.is_eq(S.cell(a,0n),S.cell(b,0n))
  Q.load(1n,x,Q.load(1n,y,S.choose(S.bit(headers),
    Q.load(extra,x,Q.load(extra,y,S.bit(types))),S.bit(False{}))))

def agree(+x: Cmp, +y: Cmp, +extra: Nat, +a: List<&2,Nat>, +b: List<&2,Nat>, +p: S.Policy) ->
  {reads(x,y,extra,a,b) == P.compare(Cmp.is_lt(x),Cmp.is_lt(y),a,b,p) : S.Value}:
  match x y extra:
    case EQ{} _ _:
      {==}
    case GT{} _ _:
      {==}
    case LT{} EQ{} _:
      {==}
    case LT{} GT{} _:
      {==}
    case LT{} LT{} 0n:
      {==}
    case LT{} LT{} 1n+n:
      {==}

def guard(+left: Bool, +right: Cmp, actual: S.Value, source: S.Value, ok: {actual == source : S.Value}) ->
  {S.choose(S.bit(left),S.bit(False{}),S.choose(S.bit(Cmp.is_ge(right)),actual,S.bit(False{}))) ==
   S.choose(Laws.missing(left,Cmp.is_lt(right)),S.bit(False{}),source) : S.Value}:
  match left right:
    case True{} _:
      {==}
    case False{} LT{}:
      {==}
    case False{} EQ{}:
      ok
    case False{} GT{}:
      ok

def Target.execution(xs,a,b,record,data,header,m):
  +xs = xs
  +a = a
  +b = b
  +size = S.rows(xs)
  +x = Nat.cmp(a,size)
  +y = Nat.cmp(b,size)
  +l = S.row_at(xs,a)
  +r = S.row_at(xs,b)
  +p : S.Policy = S.Modulo{m}
  +extra = Nat.sub(T.checks(Target.code()),2n)
  guard(Laws.absent(a),Z.compare(b,0n),reads(x,y,extra,l,r),
    P.compare(Cmp.is_lt(x),Cmp.is_lt(y),l,r,p),agree(x,y,extra,l,r,p))
