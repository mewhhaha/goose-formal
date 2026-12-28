import Base
import ./LoanEvent.bend as E
import ./Capture.bend as C
import ./Goose.bend as G
import ./ListLinks.bend as L
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

def posted(rec: S.Atom,+change: S.Value) -> S.Value:
  S.seq(change,S.apply(~S.pair,S.Good{rec},change))

def compiled(+sign: Cmp,+bound: Cmp,+full: S.Value,r: S.Atom,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),full,S.choose(S.bit(Cmp.is_ge(bound)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(bound)),S.Good{S.Pair{r,S.Table{ys}}},S.Fault{})))

def quoted(sign: Cmp,full: S.Value,r: S.Atom,change: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),posted(r,change),full)

# The first comparison is signed. A negative cursor that passes the
# source test can still fail the unsigned bounds check on the store.
def agree(+sign: Cmp,+bound: Cmp,+full: S.Value,+r: S.Atom,+ys: List<&2,List<&2,Nat>>) ->
  {compiled(sign,bound,full,r,ys) ==
    quoted(sign,full,r,S.within(Cmp.is_lt(bound),S.table(ys))) : S.Value}:
  match sign bound:
    case LT{} LT{}: {==}
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

def run(+i: Nat,+b: Bool,+xs: List<&2,List<&2,Nat>>,+v: Nat) ->
  {compiled(Z.compare(i,S.rows(xs)),Nat.cmp(i,S.rows(xs)),S.Good{S.Pair{E.owner(i,True{}),S.Table{xs}}},
    E.owner(S.sum(64n,i,1n),b),S.replaced(xs,i,0n,v)) ==
    quoted(Z.compare(i,S.rows(xs)),S.Good{S.Pair{E.owner(i,True{}),S.Table{xs}}},
      E.owner(S.sum(64n,i,1n),b),S.set_row(xs,i,0n,v)) : S.Value}:
  +full : S.Value = S.Good{S.Pair{E.owner(i,True{}),S.Table{xs}}}
  +r = E.owner(S.sum(64n,i,1n),b)
  +ys = S.replaced(xs,i,0n,v)
  +sign = Z.compare(i,S.rows(xs))
  +bound = Nat.cmp(i,S.rows(xs))
  %Equal.sym(S.Value,S.set_row(xs,i,0n,v),S.within(Cmp.is_lt(bound),S.table(ys)),L.edit(xs,i,0n,v)) :
    {compiled(sign,bound,full,r,ys) == quoted(sign,full,r,_) : S.Value}
  agree(sign,bound,full,r,ys)

def Target.execution(i,b,xs,tag,id,ptr,record,m):
  run(i,b,xs,E.event(tag,id))
