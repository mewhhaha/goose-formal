import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Target.bend as Target
import ./TypeHash.bend as T

# Each of the five argument expressions must succeed before the call.
def invoke(+k: S.Value, +e: S.Value, +c: S.Value, +f: S.Value, +d: S.Value, p: S.Policy) -> S.Value:
  env : G.Env = G.Bind{7n,d,G.Bind{6n,f,G.Bind{5n,c,G.Bind{4n,e,G.Bind{3n,k,G.EmptyEnv{}}}}}}
  S.seq(k,S.seq(e,S.seq(c,S.seq(f,S.seq(d,G.eval(C.body1(),env,p))))))

def source(+r: S.Value, p: S.Policy) -> S.Value:
  S.seq(r,invoke(S.member(r,0n),S.member(r,1n),S.member(r,2n),S.member(r,5n),S.member(r,3n),p))

def machine(+row: List<&2,Nat>, +p: S.Policy) -> S.Value:
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +h = T.prefix(k,S.cell(row,1n),S.cell(row,2n),S.cell(row,5n))
  S.choose(S.bit(Nat.is_ne(k,5n)),T.final(p,h,d),T.finish(p,h,S.boundary(True{},0n)))

def call(+order: Cmp, +row: List<&2,Nat>, +m: Nat) ->
  {Q.load(1n,order,machine(row,S.Modulo{m})) ==
   source(S.within(Cmp.is_lt(order),S.Good{S.Row{row}}),S.Modulo{m}) : S.Value}:
  match order:
    case LT{}:
      +k = S.cell(row,0n)
      T.select(S.Modulo{m},T.prefix(k,S.cell(row,1n),S.cell(row,2n),S.cell(row,5n)),
        Nat.is_eq(k,5n),S.cell(row,3n),0n)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def Target.execution(xs,id,record,data,header,m):
  +xs = xs
  +id = id
  call(Nat.cmp(id,S.rows(xs)),S.row_at(xs,id),m)
