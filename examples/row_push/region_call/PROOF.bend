import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Safety.bend as Safety

# Compare the function with zero as a signed word, then pick the table.
def chosen(+sign: Bool, live: Nat, owner: Nat, +calls: List<&2,List<&2,Nat>>, +function: Nat, node: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(Z.order(sign,False{},function,0n))),S.table(S.extend_cells(calls,L.site(owner,function,live,node))),S.table(calls)) ==
   S.table(L.recorded(Bool.not(sign),calls,owner,function,live,node)) : S.Value}:
  match sign function:
    case True{} _: {==}
    case False{} 0n: {==}
    case False{} 1n+x: {==}

def L.record_call(live,owner,calls,function,node):
  chosen(Z.high(63n,function),live,owner,calls,function,node)

def Safety.total(live,owner,calls,function,node):
  +live = live
  +owner = owner
  +calls = calls
  +function = function
  +node = node
  (S.Table{L.recorded(Bool.not(Z.high(63n,function)),calls,owner,function,live,node)},L.record_call(live,owner,calls,function,node))
