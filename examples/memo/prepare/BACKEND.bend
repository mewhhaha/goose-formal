import Base
import ./Bits.bend as B
import ./ListLinks.bend as L
import ./MemoRows.bend as M
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def machine(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +order: Cmp) -> S.Value:
  +inside = Cmp.is_lt(order)
  S.put(5n,L.guarded(order,
    S.choose(S.bit(Bool.not(Nat.is_ne(M.tag(xs,i),v))),S.table(xs),
      S.choose(S.bit(inside),S.choose(S.bit(inside),S.table(M.reset(xs,i,v)),S.Fault{}),S.Fault{}))),S.blank())

def select(+miss: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) ->
  {S.put(5n,S.choose(S.bit(Bool.not(miss)),S.table(xs),S.table(ys)),S.blank()) ==
   S.Good{M.owner(Bool.pick(List<&2,List<&2,Nat>>,miss,ys,xs))} : S.Value}:
  match miss:
    case True{}: {==}
    case False{}: {==}

def compute(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +order: Cmp,
            key: {Nat.cmp(i,S.rows(xs)) == order : Cmp}) ->
  {machine(xs,i,v,order) == M.run(xs,i,Cmp.is_lt(order),S.word(v)) : S.Value}:
  match order:
    case LT{}:
      +out : S.Value = S.Good{M.owner(M.clean(xs,i,v))}
      Equal.trans(S.Value,machine(xs,i,v,LT{}),out,M.run(xs,i,True{},S.word(v)),
        select(Nat.is_ne(M.tag(xs,i),v),xs,M.reset(xs,i,v)),
        Equal.sym(S.Value,M.run(xs,i,True{},S.word(v)),out,
          M.ready(xs,i,v,(%Equal.sym(Cmp,Nat.cmp(i,S.rows(xs)),LT{},key) : {Cmp.is_lt(_) == True{} : Bool} {==}))))
    case EQ{}: {==}
    case GT{}: {==}

def Target.execution(xs,id,record,data,header,m):
  +xs = xs
  +id = id
  compute(xs,id,B.low(32n,id),Nat.cmp(id,S.rows(xs)),{==})
