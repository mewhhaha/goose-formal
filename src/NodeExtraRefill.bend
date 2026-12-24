import Base
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./IntervalTotal.bend as I
import ./Laps.bend as Laps
import ./NodeExtraChunk.bend as C
import ./NodeExtraClear.bend as A
import ./NodeExtraEnter.bend as D
import ./NodeExtraFind.bend as F
import ./NodeExtraLoops.bend as L
import ./NodeExtraMachine.bend as N
import ./NodeExtraPath.bend as R
import ./NodeExtraRebuild.bend as Y
import ./NodeExtras.bend as X
import ./NodeExtraSearch.bend as Q
import ./NodeExtraSeek.bend as U
import ./NodeExtraSteps.bend as P
import ./ProbeTable.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Trek.bend as K
import ./TypeSyncLoops.bend as H
import ./TypeSyncResult.bend as V
import ./Wasm.bend as W

# All rounds of the third loop. They give the table that the source builds.
def place(o: A.Site) -> N.Place:
  match o:
    case A.Site{nodes,slots,direct,extras,count,id,p}: p

def behind(+o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot) -> W.Flow:
  W.Jump{0n,W.SetAt{7n,W.Long{S.rows(D.rows(o))},W.SetAt{3n,L.extra_rows(place(o),D.rows(o)),W.SetAt{18n,W.Header{N.head(place(o),3n),L.extra_rows(place(o),D.rows(o))},W.SetAt{6n,W.Long{i},D.scope(o)}}}},
    W.Linking{W.Copying{W.Saved{},8288n,W.Unknown{}},A.fields(o,g),Nil{},edit}}

def leaves(o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot, +m: Nat, +none: {Nat.is_ge(i,S.rows(D.rows(o))) == True{} : Bool}) -> {D.visit(o,g,i,edit,m) == W.Off{behind(o,g,i,edit)} : W.Lap}:
  match o:
    case A.Site{+nodes,+slots,+direct,+extras,+count,+id,+p}:
      +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
      Laps.out(~W.note_inner,L.enter(),K.Turn{3n,True{},K.Ahead{}},D.before(o,g,i,edit),m,8288n,behind(o,g,i,edit),(none,{==}))

def signs(b: Bool, x: Nat) -> {Cmp.is_ge(Z.order(b,False{},x,0n)) == Bool.not(b) : Bool}:
  match b x:
    case True{} _: {==}
    case False{} 0n: {==}
    case False{} 1n+n: {==}

def row(+o: A.Site, +i: Nat, +neg: Bool, +less: {Nat.is_lt(i,S.rows(D.rows(o))) == True{} : Bool}, +sign: {Z.high(31n,T.get(D.rows(o),i)) == neg : Bool}) -> D.Row(o,i,neg):
  (R.reversed(Nat.cmp(i,S.rows(D.rows(o))),less),(less,(%Equal.sym(Bool,Nat.is_lt(i,S.rows(D.rows(o))),True{},less) : {Bool.and(_,True{}) == True{} : Bool} {==},
    %sign : {Cmp.is_ge(Z.order(Z.high(31n,T.get(D.rows(o),i)),False{},T.get(D.rows(o),i),0n)) == Bool.not(_) : Bool} signs(Z.high(31n,T.get(D.rows(o),i)),T.get(D.rows(o),i)))))

# The search for the slot of a row.
def named(o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat) -> {U.rows(D.hunt(o,g,i)) == D.rows(o) : List<&2,List<&2,Nat>>}:
  match o:
    case A.Site{nodes,slots,direct,extras,count,id,p}: {==}

def own(b: Nat) -> {Nat.is_le(b,b) == True{} : Bool}:
  match b:
    case 0n: {==}
    case 1n+k: own(k)

def first_add(a: Nat, +b: Nat, +c: Nat) -> {Nat.is_le(b,1n+Nat.add(a,Nat.add(b,c))) == True{} : Bool}:
  match a:
    case 0n: C.wide(b,1n+b,c,C.loose(b,b,own(b)))
    case 1n+ +a: C.loose(b,1n+Nat.add(a,Nat.add(b,c)),first_add(a,b,c))

def enough(o: A.Site, +g: List<&2,List<&2,Nat>>) -> {Nat.is_le(S.rows(g),D.left(o,g)) == True{} : Bool}:
  match o:
    case A.Site{+nodes,slots,+direct,+extras,count,id,p}: first_add(S.rows(nodes),S.rows(g),Nat.add(S.rows(direct),Nat.add(S.rows(extras),0n)))

def position(+h: X.Hash, +o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat) -> Nat:
  X.position(h,g,D.rows(o),D.key(o,i))

def sought(+h: X.Hash, +hash: Q.Hashed(h), +o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +m: Nat, +few: P.Few(S.rows(D.rows(o))), +ready: Q.Ready(g,S.rows(D.rows(o)))) ->
  D.Sought(o,g,i,m,position(h,o,g,i),T.get(g,position(h,o,g,i))):
  +u = D.hunt(o,g,i)
  +same = named(o,g,i)
  %same : D.Sought(o,g,i,m,X.position(h,g,_,D.key(o,i)),T.get(g,X.position(h,g,_,D.key(o,i))))
  F.finds(h,hash,D.left(o,g),u,m,{==},
    %Equal.sym(List<&2,List<&2,Nat>>,U.rows(u),D.rows(o),same) : P.Few(S.rows(_)) few,
    %Equal.sym(List<&2,List<&2,Nat>>,U.rows(u),D.rows(o),same) : Q.Ready(g,S.rows(_)) ready,enough(o,g))
