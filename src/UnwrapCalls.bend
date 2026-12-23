import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Chains.bend as Ch
import ./PathComplete.bend as P
import ./Refine.bend as R
import ./Token.bend as T
import ./WideCast.bend as L
import ./IndexKey.bend as K
import ./Unwrap.bend as U

# The unwrapping query requires a finite path. A caller never has to
# add that condition, because the walk itself fails on any other path.
def gate() -> S.Gate:
  S.Both{S.TagIs{2n,True{},18n},S.TagIs{0n,False{},23n}}

def follow(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> {S.follow(n,xs,7n,True{},gate(),i) == K.unwrap(n,xs,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +j = L.link(xs,i)
      %follow(k,xs,j) :
        {S.follow(1n+k,xs,7n,True{},gate(),i) == Bool.pick(S.Value,Cmp.is_lt(Z.compare(i,0n)),S.word(i),S.within(Nat.is_lt(i,S.rows(xs)),
          Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Nat.is_eq(D.value(xs,i,0n),23n)),_,S.word(i)))) : S.Value}
      {==}

def pick(b: Bool, v: S.Value, ok: R.Defined(v) -> {S.bit(b) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(b),v,S.Fault{}) == v : S.Value}:
  match b v:
    case True{} _: {==}
    case False{} S.Fault{}: {==}
    case False{} S.Good{+a}: Empty.absurd({S.Fault{} == S.Good{a} : S.Value},T.yes(S.bit(False{}),ok(Unit{})))

def kept(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {S.choose(Ch.condition(xs,7n,True{},gate(),i),K.unwrap(1n+S.rows(xs),xs,i),S.Fault{}) == K.unwrap(1n+S.rows(xs),xs,i) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  pick(S.acyclic(n,xs,7n,True{},gate(),Nil{},i),K.unwrap(n,xs,i),
    done => P.necessary(xs,7n,True{},gate(),i,
      (%Equal.sym(S.Value,S.follow(n,xs,7n,True{},gate(),i),K.unwrap(n,xs,i),follow(n,xs,i)) : R.Defined(_) done)))

# The second walk starts at a link that was read from a row.
def linked(inside: Bool, +x: Nat) -> U.Shape(S.widen32(S.within(inside,S.word(x)))):
  match inside:
    case True{}: Unit{}
    case False{}: Unit{}
