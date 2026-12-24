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

# The table after a visit is the one that the source gets for this row.
def stored(+g: List<&2,List<&2,Nat>>, +j: Nat, +i: Nat, +few: P.Few(i)) -> {D.after(g,j,i) == X.put(g,j,1n+i) : List<&2,List<&2,Nat>>}:
  %R.entry(i,few) : {D.after(g,j,i) == X.put(g,j,_) : List<&2,List<&2,Nat>>}
  R.put(g,j,B.low(32n,S.sum(64n,i,1n)))

def Next(+o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot, +m: Nat, +new: List<&2,List<&2,Nat>>) -> Type:
  Laps.Goes(D.visit(o,g,i,edit,m),[6n],D.scope(o),D.before(o,new,1n+i,D.copied(o,i)))

def filled(entry: Nat, +o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot, +m: Nat, +j: Nat, row: D.Row(o,i,True{}), +sought: D.Sought(o,g,i,m,j,entry),
           +below: {Nat.is_lt(j,S.rows(g)) == True{} : Bool}) -> D.Goes(o,g,i,edit,m,j):
  match entry:
    case 0n: D.fills(o,g,i,edit,m,j,row,sought,R.reversed(Nat.cmp(j,S.rows(g)),below),below)
    case 1n+r: D.repeats(o,g,i,edit,m,j,row,sought,R.reversed(Nat.cmp(j,S.rows(g)),below),below)

def counted(+i: Nat, +few: P.Few(i)) -> {S.sum(64n,i,1n) == 1n+i : Nat}:
  E.successor(63n,i,P.low(i,few))

def inside(+h: X.Hash, +g: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +key: Nat, slot: Q.Slot(h,g,ys,key)) -> {Nat.is_lt(X.position(h,g,ys,key),S.rows(g)) == True{} : Bool}:
  (exact,less) = slot
  less

def within(+h: X.Hash, +hash: Q.Hashed(h), +g: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +key: Nat, +ready: Q.Ready(g,S.rows(ys))) -> {Nat.is_lt(X.position(h,g,ys,key),S.rows(g)) == True{} : Bool}:
  inside(h,g,ys,key,Q.answered(h,hash,g,ys,key,ready))

# What a visit does, for either sign of the row's node.
def turned(b: Bool, +h: X.Hash, +hash: Q.Hashed(h), +o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot, +m: Nat, +few: P.Few(S.rows(D.rows(o))), +small: P.Few(i),
           +less: {Nat.is_lt(i,S.rows(D.rows(o))) == True{} : Bool}, +sign: {Z.high(31n,T.get(D.rows(o),i)) == b : Bool}, +ready: Q.Ready(g,S.rows(D.rows(o)))) ->
  Next(o,g,i,edit,m,Bool.pick(List<&2,List<&2,Nat>>,b,X.put(g,position(h,o,g,i),1n+i),g)):
  match b:
    case False{}:
      %counted(i,small) : Laps.Goes(D.visit(o,g,i,edit,m),[6n],D.scope(o),D.before(o,g,_,D.copied(o,i)))
      D.skips(o,g,i,edit,m,row(o,i,False{},less,sign))
    case True{}:
      +j = position(h,o,g,i)
      %counted(i,small) : Laps.Goes(D.visit(o,g,i,edit,m),[6n],D.scope(o),D.before(o,X.put(g,j,1n+i),_,D.copied(o,i)))
      %stored(g,j,i,small) : Laps.Goes(D.visit(o,g,i,edit,m),[6n],D.scope(o),D.before(o,_,S.sum(64n,i,1n),D.copied(o,i)))
      filled(T.get(g,j),o,g,i,edit,m,j,row(o,i,True{},less,sign),sought(h,hash,o,g,i,m,few,ready),within(h,hash,g,D.rows(o),D.key(o,i),ready))

# What the frame holds at the end.
def framed(n: Nat, +o: A.Site, +i: Nat, +edit: W.Slot) -> W.Slot:
  match n:
    case 0n: edit
    case 1n+k: framed(k,o,1n+i,D.copied(o,i))

def Refilled(+k: Nat, +n: Nat, +h: X.Hash, +o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot, +m: Nat) -> Type:
  {D.laps(k,D.visit(o,g,i,edit,m),o,m) == behind(o,X.rehash(n,h,g,D.rows(o),i),S.rows(D.rows(o)),framed(n,o,i,edit)) : W.Flow}

def ended(+k: Nat, +h: X.Hash, +o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot, +m: Nat, +sum: {i == S.rows(D.rows(o)) : Nat}) -> Refilled(k,0n,h,o,g,i,edit,m):
  %sum : {D.laps(k,D.visit(o,g,i,edit,m),o,m) == behind(o,g,_,edit) : W.Flow}
  Laps.off(~W.note_inner,D.visit(o,g,i,edit,m),k,L.enter(),[6n],D.scope(o),m,8288n,behind(o,g,i,edit),
    leaves(o,g,i,edit,m,%sum : {Nat.is_ge(i,_) == True{} : Bool} A.least(i)))

def again(+k: Nat, +n: Nat, +h: X.Hash, +o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot, +m: Nat, ok: Next(o,g,i,edit,m,X.enter(h,g,D.rows(o),i)),
          ih: Refilled(k,n,h,o,X.enter(h,g,D.rows(o),i),1n+i,D.copied(o,i),m)) -> Refilled(1n+k,1n+n,h,o,g,i,edit,m):
  +new = X.enter(h,g,D.rows(o),i)
  Equal.trans(W.Flow,D.laps(1n+k,D.visit(o,g,i,edit,m),o,m),D.laps(k,D.visit(o,new,1n+i,D.copied(o,i),m),o,m),behind(o,X.rehash(n,h,new,D.rows(o),1n+i),S.rows(D.rows(o)),framed(n,o,1n+i,D.copied(o,i))),
    Laps.again(~W.note_inner,D.visit(o,g,i,edit,m),k,L.enter(),[6n],D.scope(o),m,8288n,D.before(o,new,1n+i,D.copied(o,i)),ok),ih)

def refills(k: Nat, n: Nat, +w: Nat, +depth: Y.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot, +m: Nat, +few: P.Few(S.rows(D.rows(o))),
            +sum: {Nat.add(n,i) == S.rows(D.rows(o)) : Nat}, +kept: Y.Kept(w,g,S.rows(D.rows(o)),P.ahead(n,D.rows(o),i)), +room: {Nat.is_le(n,k) == True{} : Bool}) -> Refilled(k,n,h,o,g,i,edit,m):
  match k n:
    case +k 0n: ended(k,h,o,g,i,edit,m,sum)
    case 0n 1n+ +n: Empty.absurd(Refilled(0n,1n+n,h,o,g,i,edit,m),E.conflict(room))
    case 1n+ +k 1n+ +n:
      +less = H.before(n,i,S.rows(D.rows(o)),sum)
      +small = V.shrunk(30n,i,S.rows(D.rows(o)),less,few)
      again(k,n,h,o,g,i,edit,m,
        turned(Z.high(31n,T.get(D.rows(o),i)),h,hash,o,g,i,edit,m,few,small,less,{==},Y.ready(w,depth,g,S.rows(D.rows(o)),P.ahead(1n+n,D.rows(o),i),kept)),
        refills(k,n,w,depth,h,hash,o,X.enter(h,g,D.rows(o),i),1n+i,D.copied(o,i),m,few,H.next(n,i,S.rows(D.rows(o)),sum),
          Y.kept(Z.high(31n,T.get(D.rows(o),i)),w,h,g,D.rows(o),i,P.ahead(n,D.rows(o),1n+i),small,less,{==},kept),room))
