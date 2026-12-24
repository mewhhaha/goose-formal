import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Target.bend as Target

# The compiled test asks whether the function is negative, so its arms
# are in the other order.
def swapped(+sign: Bool, live: Nat, owner: Nat, +calls: List<&2,List<&2,Nat>>, function: Nat, node: Nat) ->
  {S.choose(S.bit(Cmp.is_lt(Z.order(sign,False{},function,0n))),S.table(calls),S.table(S.extend_cells(calls,L.site(owner,function,live,node)))) ==
   S.choose(S.bit(Cmp.is_ge(Z.order(sign,False{},function,0n))),S.table(S.extend_cells(calls,L.site(owner,function,live,node))),S.table(calls)) : S.Value}:
  match sign function:
    case True{} _: {==}
    case False{} 0n: {==}
    case False{} 1n+x: {==}

def Target.execution(live,owner,calls,function,node,record,data2,header2,m):
  +function = function
  swapped(Z.high(63n,function),live,owner,calls,function,node)
