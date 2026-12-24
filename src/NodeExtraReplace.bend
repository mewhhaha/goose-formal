import Base
import ./Buffer.bend as U
import ./Enlarge.bend as E
import ./NodeExtraCapacity.bend as C
import ./NodeExtraChunk.bend as H
import ./NodeExtraClear.bend as A
import ./NodeExtraDirect.bend as I
import ./NodeExtraEnter.bend as D
import ./NodeExtraFresh.bend as V
import ./NodeExtraMachine.bend as N
import ./NodeExtraRebuild.bend as Y
import ./NodeExtraRefill.bend as F
import ./NodeExtras.bend as X
import ./NodeExtraSearch.bend as Q
import ./NodeExtraSteps.bend as P
import ./NodeExtraWiden.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# A rebuild takes the size that the source takes, and the loops of the
# compiled function have enough rounds for it.


def raised(x: Nat, +a: Nat, +b: Nat, le: {Nat.is_le(a,b) == True{} : Bool}) -> {Nat.is_le(a,Nat.add(x,b)) == True{} : Bool}:
  match x:
    case 0n: le
    case 1n+ +k: H.loose(a,Nat.add(k,b),raised(k,a,b,le))

def clears(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +z: Nat, +m: Nat,
           +small: P.Few(S.rows(slots)), +cells: {S.single_rows(slots) == True{} : Bool}) -> V.Clears(slots,A.Site{nodes,slots,direct,extras,count,id,p},z,m):
  +h = S.rows(slots)
  +rest = Nat.add(S.rows(direct),Nat.add(S.rows(extras),0n))
  A.clears(D.left(A.Site{nodes,slots,direct,extras,count,id,p},slots),z,h,A.Site{nodes,slots,direct,extras,count,id,p},m,0n,slots,P.low(h,small),{==},cells,
    H.loose(h,Nat.add(S.rows(nodes),Nat.add(h,rest)),raised(S.rows(nodes),h,Nat.add(h,rest),U.fits(h,rest))))

# Fill the table of zeros up to z slots.
def filled(+h: Nat, +z: Nat, +more: {Nat.is_lt(h,z) == True{} : Bool}) -> {S.join_rows(X.zeros(h),X.zeros(S.shortfall(h,z))) == X.zeros(z) : List<&2,List<&2,Nat>>}:
  %Equal.sym(List<&2,List<&2,Nat>>,S.join_rows(X.zeros(h),X.zeros(S.shortfall(h,z))),X.zeros(Nat.add(h,S.shortfall(h,z))),P.zeros_join(h,S.shortfall(h,z))) : {_ == X.zeros(z) : List<&2,List<&2,Nat>>}
  %Equal.sym(Nat,Nat.add(h,S.shortfall(h,z)),z,E.filled(h,z,more)) : {X.zeros(_) == X.zeros(z) : List<&2,List<&2,Nat>>}
  {==}

def widens(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +z: Nat, +m: Nat,
           +low: P.Low(z), +more: {Nat.is_lt(S.rows(slots),z) == True{} : Bool}) -> V.Widens(slots,A.Site{nodes,slots,direct,extras,count,id,p},z,m,X.zeros(z)):
  +h = S.rows(slots)
  +x = S.shortfall(h,z)
  +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
  +k = V.more(o,z,X.zeros(h))
  +rest = Nat.add(S.rows(nodes),Nat.add(S.rows(X.zeros(h)),Nat.add(S.rows(direct),Nat.add(S.rows(extras),0n))))
  +le : {Nat.is_le(x,z) == True{} : Bool} = %E.filled(h,z,more) : {Nat.is_le(x,_) == True{} : Bool} raised(h,x,x,I.self(x))
  %filled(h,z,more) : {G.laps(k,G.visit(z,h,o,X.zeros(h),m),z,h,o,m) == G.behind(z,h,o,_) : W.Flow}
  G.widens(k,z,h,o,m,X.zeros(h),x,low,
    %Equal.sym(Nat,S.rows(X.zeros(h)),h,E.repeated(h,[S.Scalar{0n}])) : {Nat.add(_,x) == z : Nat} E.filled(h,z,more),
    H.loose(x,Nat.add(z,rest),H.wide(x,z,rest,le)))

def refills(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +new: List<&2,List<&2,Nat>>, +m: Nat, +w: Nat, +depth: Y.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +few: P.Few(S.rows(extras)),
            +kept: Y.Kept(w,new,S.rows(extras),P.ahead(S.rows(extras),extras,0n))) ->
  V.Refills(A.Site{nodes,slots,direct,extras,count,id,p},m,new,X.rehash(S.rows(extras),h,new,extras,0n),F.framed(S.rows(extras),A.Site{nodes,slots,direct,extras,count,id,p},0n,W.Unknown{})):
  +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
  +e = S.rows(extras)
  +rest = Nat.add(S.rows(new),Nat.add(S.rows(direct),Nat.add(e,0n)))
  F.refills(D.left(o,new),e,w,depth,h,hash,o,new,0n,W.Unknown{},m,few,H.right_zero(e),kept,
    H.loose(e,Nat.add(S.rows(nodes),rest),raised(S.rows(nodes),e,rest,
      raised(S.rows(new),e,Nat.add(S.rows(direct),Nat.add(e,0n)),raised(S.rows(direct),e,Nat.add(e,0n),U.fits(e,0n))))))

# The frame holds the last row that was copied, or nothing.
type Frame is Data:
  Bare{}
  Row{row: W.Slot, columns: W.Slot}

def held(f: Frame) -> W.Slot:
  match f:
    case Bare{}: W.Unknown{}
    case Row{row,columns}: W.Cell{4096n,row,columns}

def frame(n: Nat, +o: A.Site, +i: Nat, +f: Frame) -> Frame:
  match n:
    case 0n: f
    case 1n+k: frame(k,o,1n+i,Row{W.RowArgument{32n,S.row_at(D.rows(o),i)},N.row_columns()})

def framed(n: Nat, +o: A.Site, +i: Nat, +f: Frame) -> {F.framed(n,o,i,held(f)) == held(frame(n,o,i,f)) : W.Slot}:
  match n:
    case 0n: {==}
    case 1n+k: framed(k,o,1n+i,Row{W.RowArgument{32n,S.row_at(D.rows(o),i)},N.row_columns()})
