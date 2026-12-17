import Base
import ./ListLinks.bend as L
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./Semantics.bend as S

# Wasm checks the index explicitly again after the inlined preparation.
# Both the read and write resolve against the latest table, at the same
# address in the original allocation.
def assign(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat, v: Nat, +order: Cmp) -> S.Value:
  L.guarded(order,S.choose(S.bit(Cmp.is_lt(order)),S.table(I.packed(xs,i,k,v)),S.Fault{}))

def machine(+xs: List<&2,List<&2,Nat>>, +i: Nat, +tag: Nat, +k: Nat, +v: Nat, +order: Cmp) -> S.Value:
  +inside = Cmp.is_lt(order)
  miss = Nat.is_ne(M.tag(xs,i),tag)
  reset = assign(M.reset(xs,i,tag),i,k,v,order)
  S.put(5n,L.guarded(order,
    S.choose(S.bit(Bool.not(miss)),assign(xs,i,k,v,order),
      S.choose(S.bit(inside),S.choose(S.bit(inside),reset,S.Fault{}),S.Fault{}))),S.blank())

def select(+miss: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat) ->
  {S.put(5n,S.choose(S.bit(Bool.not(miss)),assign(xs,i,k,v,LT{}),assign(ys,i,k,v,LT{})),S.blank()) ==
   S.Good{M.owner(I.packed(Bool.pick(List<&2,List<&2,Nat>>,miss,ys,xs),i,k,v))} : S.Value}:
  match miss:
    case True{}: {==}
    case False{}: {==}

def compute(+xs: List<&2,List<&2,Nat>>, +i: Nat, +tag: Nat, +k: Nat, +v: Nat, +order: Cmp,
            key: {Nat.cmp(i,S.rows(xs)) == order : Cmp}) ->
  {machine(xs,i,tag,k,v,order) ==
   I.after(M.run(xs,i,Cmp.is_lt(order),S.word(tag)),i,k,v) : S.Value}:
  match order:
    case LT{}:
      +ok : {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} =
        (%Equal.sym(Cmp,Nat.cmp(i,S.rows(xs)),LT{},key) : {Cmp.is_lt(_) == True{} : Bool} {==})
      +out : S.Value = S.Good{M.owner(I.packed(M.clean(xs,i,tag),i,k,v))}
      +p = M.run(xs,i,True{},S.word(tag))
      Equal.trans(S.Value,machine(xs,i,tag,k,v,LT{}),out,I.after(p,i,k,v),
        select(Nat.is_ne(M.tag(xs,i),tag),xs,M.reset(xs,i,tag),i,k,v),
        Equal.sym(S.Value,I.after(p,i,k,v),out,
          I.finish(xs,i,tag,k,v,p,M.ready(xs,i,tag,ok),ok)))
    case EQ{}: {==}
    case GT{}: {==}
