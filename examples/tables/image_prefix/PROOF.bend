import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def choice(+s: Bool, +g: Bool, +h: Bool, +v: Bool, +l: Bool, +c: Cmp, +w: Cmp, +n: Nat) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.choose(S.bit(s),S.bit(True{}),S.bit(g)),S.bit(h)),S.word(8n),
    S.choose(S.bit(v),S.word(n),S.choose(S.choose(S.bit(l),S.bit(Cmp.is_ge(c)),S.bit(False{})),
      S.choose(S.bit(Cmp.is_gt(w)),S.word(n),S.word(1n)),S.word(0n)))) ==
   S.word(L.width(s,g,h,v,l,c,w,n)) : S.Value}:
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

def projected(+r: S.Value) -> S.Value:
  +a = S.member(r,9n)
  +n = S.member(r,11n)
  S.seq(r,S.choose(S.binary(S.Or{},S.Exact{},
    S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.member(r,0n),S.word(6n)),
      S.binary(S.Eq{},S.Exact{},a,S.word(3n))),S.binary(S.Eq{},S.Exact{},a,S.word(4n))),S.word(8n),
    S.choose(S.binary(S.Eq{},S.Exact{},a,S.word(1n)),n,
      S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},a,S.word(2n)),
          S.binary(S.SignedGe{},S.Exact{},S.member(r,2n),S.word(0n))),
        S.choose(S.binary(S.SignedGt{},S.Exact{},n,S.word(0n)),n,S.word(1n)),S.word(0n)))))

def row_ok(+inside: Bool, +row: List<&2,Nat>, ok: T.Active(S.bit(inside))) ->
  {projected(S.within(inside,S.Good{S.Row{row}})) == S.word(L.prefix(row)) : S.Value}:
  match inside:
    case True{}:
      +array = S.cell(row,9n)
      +bytes = S.cell(row,11n)
      choice(Nat.is_eq(S.cell(row,0n),6n),Nat.is_eq(array,3n),Nat.is_eq(array,4n),
        Nat.is_eq(array,1n),Nat.is_eq(array,2n),Z.compare(S.cell(row,2n),0n),Z.compare(bytes,0n),bytes)
    case False{}:
      match ok:

def L.layout(xs,id,ok):
  +xs = xs
  +id = id
  row_ok(Nat.is_lt(id,S.rows(xs)),S.row_at(xs,id),T.yes(G.eval(Requires.entry(),C.inputs(xs,id),S.Exact{}),ok))

def Safety.total(xs,id,ok):
  +xs = xs
  +id = id
  (S.Word{L.prefix(S.row_at(xs,id))},L.layout(xs,id,ok))

def Safety.satisfiable():
  ([[]],(0n,{==}))
