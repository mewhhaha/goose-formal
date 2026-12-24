import Base
import ./Semantics.bend as S
import ./PROOF.bend as User
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./RowPlace.bend as P
import ./RowSlot.bend as Slot

def record(t: S.Value, n: S.Value) -> S.Value:
  S.put(49n,t,S.put(50n,n,S.blank()))

def agree(+reuse: Bool, +order: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +p1: Nat, +m: Nat) ->
  {P.branches(49n,S.put(50n,S.word(S.sum(64n,p1,1n)),S.blank()),reuse,order,ys,zs) ==
   P.raised(S.update(P.store(reuse,order,ys,zs),record(S.table(xs),S.word(p1)),49n),50n,S.Modulo{m}) : S.Value}:
  match reuse order:
    case False{} _: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

def T.execution(p0, p1, p2, p3, record0, data0, header0, m):
  +xs = p0
  +n = p1
  +p2 = p2
  +p3 = p3
  +record0 = record0
  +data0 = data0
  +header0 = header0
  +m = m
  +row : List<&2,Nat> = [S.bits64(p2),S.bits64(p3)]
  +cells : List<&2,S.Cell> = [S.Scalar{S.bits64(p2)},S.Scalar{S.bits64(p3)}]
  +reuse = P.spare(n,S.rows(xs))
  +order = Nat.cmp(n,S.rows(xs))
  +next = S.put(50n,S.word(S.sum(64n,n,1n)),S.blank())
  +zs = S.extend_cells(xs,cells)
  +ys = P.over(xs,n,row)
  +old = S.put_row(xs,n,row)
  +written = Slot.revised(row,S.table(xs),n,0n)
  +new = S.within(Cmp.is_lt(order),S.table(ys))
  %Equal.sym(S.Value,old,new,P.put(xs,n,S.bits64(p2),[S.bits64(p3)])) :
    {S.choose(S.bit(Bool.not(reuse)),S.put(49n,S.table(zs),next),
       S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
         S.choose(S.bit(Cmp.is_lt(order)),S.put(49n,written,next),S.Fault{}))) ==
     P.raised(S.update(S.choose(S.bit(reuse),_,S.table(zs)),record(S.table(xs),S.word(n)),49n),50n,S.Modulo{m}) : S.Value}
  %Equal.sym(S.Value,written,new,P.copied(xs,n,S.bits64(p2),[S.bits64(p3)])) :
    {S.choose(S.bit(Bool.not(reuse)),S.put(49n,S.table(zs),next),
       S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
         S.choose(S.bit(Cmp.is_lt(order)),S.put(49n,_,next),S.Fault{}))) ==
     P.raised(S.update(S.choose(S.bit(reuse),new,S.table(zs)),record(S.table(xs),S.word(n)),49n),50n,S.Modulo{m}) : S.Value}
  agree(reuse,order,xs,ys,zs,n,m)
