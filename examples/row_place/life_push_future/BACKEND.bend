import Base
import ./Semantics.bend as S
import ./PROOF.bend as User
import ./LAWS.bend as L
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./RowPlace.bend as P
import ./RowSlot.bend as Slot

# Both sides after the comparison, for every outcome of the two tests.
def agree(+off: Bool, +neg: Bool, +order: Cmp, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +frame: Nat, +scope: Nat, +n: Nat, +m: Nat) ->
  {S.choose(S.bit(off),L.record(S.table(xs),frame,scope,off,S.word(n)),
     S.choose(S.bit(Bool.not(neg)),
       P.unequal(14n,S.put(140n,S.word(frame),S.put(141n,S.word(scope),S.put(143n,S.bit(off),S.put(144n,S.word(S.sum(64n,n,1n)),S.blank())))),
         order,S.within(Cmp.is_lt(order),S.table(ys)),zs),
       L.record(S.table(xs),frame,scope,off,S.word(n)))) ==
   User.body(off,neg,order,L.record(S.table(xs),frame,scope,off,S.word(n)),S.within(Cmp.is_lt(order),S.table(ys)),S.table(zs),S.Modulo{m}) : S.Value}:
  match off neg order:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}

def T.execution(xs,frame,scope,off,n,node,loop,last,seq,step,record0,data0,m):
  +xs = xs
  +frame = frame
  +scope = scope
  +off = off
  +n = n
  +node = node
  +loop = loop
  +last = last
  +seq = seq
  +step = step
  +record0 = record0
  +data0 = data0
  +m = m
  +cells = L.cells(frame,scope,node,loop,last,seq,step)
  +row = S.materialize(cells)
  +order = Nat.cmp(n,S.rows(xs))
  +neg = L.negative(S.bits64(node))
  +zs = S.extend_cells(xs,cells)
  +ys = P.over(xs,n,row)
  +old = L.record(S.table(xs),frame,scope,off,S.word(n))
  +next = S.put(140n,S.word(frame),S.put(141n,S.word(scope),S.put(143n,S.bit(off),S.put(144n,S.word(S.sum(64n,n,1n)),S.blank()))))
  +rest : List<&2,Nat> = [frame,scope,S.bits64(loop),S.bits64(last),S.bits64(seq),step]
  +written = Slot.revised(row,S.table(xs),n,0n)
  +new = S.within(Cmp.is_lt(order),S.table(ys))
  %Equal.sym(S.Value,S.put_row(xs,n,row),new,P.put(xs,n,S.bits64(node),rest)) :
    {S.choose(S.bit(off),old,S.choose(S.bit(Bool.not(neg)),P.unequal(14n,next,order,written,zs),old)) ==
     User.body(off,neg,order,old,_,S.table(zs),S.Modulo{m}) : S.Value}
  %Equal.sym(S.Value,written,new,P.copied(xs,n,S.bits64(node),rest)) :
    {S.choose(S.bit(off),old,S.choose(S.bit(Bool.not(neg)),P.unequal(14n,next,order,_,zs),old)) ==
     User.body(off,neg,order,old,new,S.table(zs),S.Modulo{m}) : S.Value}
  agree(off,neg,order,xs,ys,zs,frame,scope,n,m)
