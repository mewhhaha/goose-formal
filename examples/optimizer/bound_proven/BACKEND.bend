import Base
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./ScanFlags.bend as F
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# Optimized code tests for a free slot, then compares the packed length
# without a sign before it forms the address.
def push(order: Cmp,+slot: Cmp,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+used: Nat,+need: Bool,+node: Nat) ->
  S.Value:
  S.choose(S.bit(Cmp.is_lt(order)),
    S.choose(S.bit(Cmp.is_ge(slot)),S.Fault{},S.choose(S.bit(Cmp.is_lt(slot)),
      S.Good{L.outcome(False{},False{},xs,ys,used,need,node)},S.Fault{})),
    S.Good{L.outcome(False{},True{},xs,ys,used,need,node)})

def pushes(+order: Cmp,+slot: Cmp,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+used: Nat,+need: Bool,+node: Nat) ->
  {push(order,slot,xs,ys,used,need,node) ==
    User.save(Cmp.is_ge(order),S.within(Cmp.is_lt(slot),S.table(S.replaced(ys,used,0n,node))),S.word(S.sum(64n,used,1n)),
      xs,ys,used,need) : S.Value}:
  match order slot:
    case GT{} _: {==}
    case EQ{} _: {==}
    case LT{} LT{}: {==}
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}

def machine(serial: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+used: Nat,+need: Bool,+node: Nat) -> S.Value:
  match serial:
    case True{}: F.marked(Nat.cmp(node,S.rows(xs)),S.Pair{L.program(L.marked(xs,node)),L.sink(ys,used,True{},need)})
    case False{}: push(L.order(used,ys),Nat.cmp(used,S.rows(ys)),xs,ys,used,need,node)

def same(+serial: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+used: Nat,+need: Bool,+node: Nat,+m: Nat) ->
  {machine(serial,xs,ys,used,need,node) == User.source(serial,xs,ys,used,need,node,S.Modulo{m}) : S.Value}:
  match serial:
    case True{}:
      +ps = L.sink(ys,used,True{},need)
      %Equal.sym(S.Value,User.mark(xs,node,ps,S.Modulo{m}),F.edited(Nat.is_lt(node,S.rows(xs)),4n,L.marked(xs,node),ps),
         User.marks(xs,node,ps,S.Modulo{m})) :
        {F.marked(Nat.cmp(node,S.rows(xs)),S.Pair{L.program(L.marked(xs,node)),ps}) == _ : S.Value}
      F.guarded(Nat.cmp(node,S.rows(xs)),S.Pair{L.program(L.marked(xs,node)),ps})
    case False{}:
      +rows = S.within(Nat.is_lt(used,S.rows(ys)),S.table(S.replaced(ys,used,0n,node)))
      %Equal.sym(S.Value,User.source(False{},xs,ys,used,need,node,S.Modulo{m}),
         User.save(L.full(used,ys),rows,User.next(used,S.Modulo{m}),xs,ys,used,need),
         User.stores(xs,ys,used,need,node,S.Modulo{m})) :
        {push(L.order(used,ys),Nat.cmp(used,S.rows(ys)),xs,ys,used,need,node) == _ : S.Value}
      pushes(L.order(used,ys),Nat.cmp(used,S.rows(ys)),xs,ys,used,need,node)

def words(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+used: Nat,+serial: Bool,+need: Bool,+node: Nat,
          r0: Nat,r1: Nat,d0: Nat,h0: Nat,d1: Nat,+m: Nat) ->
  {W.run_stores(Target.code(),Target.word_inputs(xs,ys,used,serial,need,node,r0,r1,d0,h0,d1),m) ==
   User.source(serial,xs,ys,used,need,node,S.Modulo{m}) : S.Value}:
  match serial:
    case True{}: same(True{},xs,ys,used,need,node,m)
    case False{}: same(False{},xs,ys,used,need,node,m)

def Target.execution(xs,ys,used,serial,need,node,r0,r1,d0,h0,d1,m):
  match serial:
    case True{}: words(xs,ys,used,True{},need,S.bits64(node),r0,r1,d0,h0,d1,m)
    case False{}: words(xs,ys,used,False{},need,S.bits64(node),r0,r1,d0,h0,d1,m)
