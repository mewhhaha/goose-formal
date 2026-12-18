import Base
import ./LAWS.bend as Laws
import ./LeafStamp.bend as L
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Target.bend as Target

def source(+v: S.Value,inside: Bool,cell: Nat,e: Nat,+m: Nat) -> S.Value:
  x = S.binary(S.SignedMul{False{}},S.Modulo{m},v,S.power(32n))
  S.seq(v,L.compare(inside,cell,S.calculate(S.Plus{},False{},S.Modulo{m},x,S.word(e))))

def load(+f: Cmp,+i: Cmp,+cell: Nat,+a: Nat,+e: Nat,+m: Nat) ->
  {Q.load(1n,f,Q.load(1n,i,S.bit(Nat.is_eq(cell,L.stamp(a,e))))) ==
   source(S.within(Cmp.is_lt(f),S.word(a)),Cmp.is_lt(i),cell,e,m) : S.Value}:
  match f:
    case LT{}: L.loaded(i,cell,L.stamp(a,e))
    case EQ{}: {==}
    case GT{}: {==}

def Target.execution(fs,epoch,xs,frame,leaf,record,data0,data2,m):
  +fs = fs
  +frame = frame
  +xs = xs
  +i = S.bits64(leaf)
  load(Nat.cmp(frame,S.rows(fs)),Nat.cmp(i,S.rows(xs)),S.cell(S.row_at(xs,i),0n),Laws.activation(fs,frame),epoch,m)
