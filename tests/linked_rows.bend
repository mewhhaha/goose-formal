import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Cursor32.bend as D
import ./Requires.bend as R

# Evaluate the actual condition. In the first case the accessed
# alternative has no root, in the second the link is a self-cycle.
def accepted(roots: List<&2,List<&2,Nat>>, alts: List<&2,List<&2,Nat>>) -> S.Value:
  G.eval(R.entry(),C.inputs(roots,[[0n]],alts,0n),S.Exact{})

def missing(+j: Nat) -> {accepted([[0n]],[[1n,0n,0n,0n,j]]) == S.bit(False{}) : S.Value}:
  {==}

def cycle() -> {accepted([[0n]],[[0n,0n,0n,0n,0n]]) == S.bit(False{}) : S.Value}:
  {==}

def dangling() -> {accepted([[0n]],[[0n,0n,0n,0n,1n]]) == S.bit(False{}) : S.Value}:
  {==}

# The unreachable alternative has an invalid root and a self-link.
def valid(+j: Nat, sign: {Z.compare(D.wide(j),0n) == LT{} : Cmp}) ->
  {accepted([[0n]],[[0n,0n,0n,0n,j],[1n,0n,0n,0n,1n]]) == S.bit(True{}) : S.Value}:
  +xs : List<&2,List<&2,Nat>> = [[0n,0n,0n,0n,j],[1n,0n,0n,0n,1n]]
  +i = D.wide(j)
  %Equal.sym(Cmp,Z.compare(i,0n),LT{},sign) :
    {S.bit(Bool.or(Cmp.is_lt(_),Bool.and(Nat.is_lt(i,2n),
      Bool.and(Nat.is_lt(D.wide(D.value(xs,i,0n)),1n),
        S.linked(1n,xs,4n,True{},0n,True{},1n,D.wide(D.value(xs,i,4n))))))) == S.bit(True{}) : S.Value}
  {==}
