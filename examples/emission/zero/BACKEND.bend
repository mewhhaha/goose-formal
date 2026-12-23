import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./TypeQuery.bend as K
import ./LAWS.bend as L
import ./PROOF.bend as P
import ./Target.bend as Target

# The optimizer jumps over the first append, so the last test is inverted.
def inverted(+last: Bool, +yes: S.Value, +no: S.Value) ->
  {S.choose(S.bit(last),yes,no) == S.choose(S.bit(Bool.not(last)),no,yes) : S.Value}:
  match last:
    case True{}: {==}
    case False{}: {==}

def path(negative: Bool, past: Bool, order: Cmp, +kind: Nat, last: S.Value, +yes: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(negative),no,S.choose(S.bit(Bool.not(past)),S.choose(S.bit(Cmp.is_lt(order)),
    S.choose(S.bit(Nat.is_eq(kind,5n)),yes,S.choose(S.bit(Nat.is_eq(kind,8n)),yes,
      S.choose(S.bit(Nat.is_eq(kind,9n)),yes,last))),S.Fault{}),no))

def Target.execution(types,out,id,ptr,record,data,header,empty,zero,m):
  +types = types
  +out = out
  +id = id
  +m = m
  +n = S.rows(types)
  +kind = S.cell(S.row_at(types,id),0n)
  +negative = Cmp.is_lt(Z.compare(id,0n))
  +past = Cmp.is_ge(Z.compare(id,n))
  +order = Nat.cmp(id,n)
  +yes = P.written(out,[123n,125n])
  +no = P.written(out,[123n,48n,125n])
  %inverted(Nat.is_eq(kind,13n),yes,no) :
    {path(negative,past,order,kind,_,yes,no) ==
     S.choose(K.eval(L.rule(),K.lookup(negative,past,Cmp.is_lt(order),kind),Cmp.is_lt(order),S.Modulo{m}),yes,no) : S.Value}
  K.followed(negative,past,0n,order,0n,kind,L.rule(),Q.ContinueWith{yes,no},S.Modulo{m},{==})
