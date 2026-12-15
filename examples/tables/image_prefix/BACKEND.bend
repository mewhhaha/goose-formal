import Base
import ./Target.bend as Target
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./PROOF.bend as P
import ./Query.bend as Q

def path(s: Bool, g: Bool, h: Bool, v: Bool, l: Bool, c: Cmp, w: Cmp, +n: Nat) -> S.Value:
  S.choose(S.bit(s),S.word(8n),S.choose(S.bit(g),S.word(8n),
    S.choose(S.bit(Bool.not(h)),S.choose(S.bit(Bool.not(v)),
      S.choose(S.bit(Bool.not(l)),S.word(0n),S.choose(S.bit(Cmp.is_lt(c)),S.word(0n),
        S.choose(S.bit(Cmp.is_le(w)),S.word(1n),S.word(n)))),S.word(n)),S.word(8n))))

def branches(+s: Bool, +g: Bool, +h: Bool, +v: Bool, +l: Bool, +c: Cmp, +w: Cmp, +n: Nat) ->
  {path(s,g,h,v,l,c,w,n) == S.word(L.width(s,g,h,v,l,c,w,n)) : S.Value}:
  match s g h v l c w:
    case True{} _ _ _ _ _ _:
      {==}
    case False{} True{} _ _ _ _ _:
      {==}
    case False{} False{} True{} _ _ _ _:
      {==}
    case False{} False{} False{} True{} _ _ _:
      {==}
    case False{} False{} False{} False{} False{} _ _:
      {==}
    case False{} False{} False{} False{} True{} LT{} _:
      {==}
    case _ _ _ _ _ EQ{} LT{}:
      {==}
    case _ _ _ _ _ EQ{} EQ{}:
      {==}
    case _ _ _ _ _ EQ{} GT{}:
      {==}
    case _ _ _ _ _ GT{} LT{}:
      {==}
    case _ _ _ _ _ GT{} EQ{}:
      {==}
    case _ _ _ _ _ GT{} GT{}:
      {==}

def machine(+row: List<&2,Nat>) -> S.Value:
  +a = S.cell(row,9n)
  +n = S.cell(row,11n)
  path(Nat.is_eq(S.cell(row,0n),6n),Nat.is_eq(a,3n),Nat.is_eq(a,4n),Nat.is_eq(a,1n),
    Nat.is_eq(a,2n),Z.compare(S.cell(row,2n),0n),Z.compare(n,0n),n)

def checked(+order: Cmp, +row: List<&2,Nat>) ->
  {Q.load(1n,order,machine(row)) == P.projected(S.within(Cmp.is_lt(order),S.Good{S.Row{row}})) : S.Value}:
  match order:
    case LT{}:
      +a = S.cell(row,9n)
      +n = S.cell(row,11n)
      Equal.trans(S.Value,machine(row),S.word(L.prefix(row)),P.projected(S.Good{S.Row{row}}),
        branches(Nat.is_eq(S.cell(row,0n),6n),Nat.is_eq(a,3n),Nat.is_eq(a,4n),Nat.is_eq(a,1n),
          Nat.is_eq(a,2n),Z.compare(S.cell(row,2n),0n),Z.compare(n,0n),n),
        Equal.sym(S.Value,P.projected(S.Good{S.Row{row}}),S.word(L.prefix(row)),P.row_ok(True{},row,Unit{})))
    case EQ{}:
      {==}
    case GT{}:
      {==}

def Target.execution(xs,id,record,data,header,m):
  +xs = xs
  +id = id
  checked(Nat.cmp(id,S.rows(xs)),S.row_at(xs,id))
