import Base
import ./Bits.bend as B
import ./Bounds.bend as V
import ./Bucket.bend as H
import ./Enlarge.bend as E
import ./Laps.bend as Laps
import ./NodeExtraClear.bend as A
import ./NodeExtraLoops.bend as L
import ./NodeExtraMachine.bend as N
import ./NodeExtraPath.bend as R
import ./NodeExtraProbe.bend as Q
import ./NodeExtraReads.bend as Y
import ./NodeExtraSteps.bend as P
import ./IntervalTotal.bend as F
import ./Links.bend as I
import ./Precedence.bend as G
import ./ProbeResult.bend as D
import ./ProbeTable.bend as T
import ./Probing.bend as J
import ./Residue.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Trek.bend as K
import ./TypeSyncResult.bend as X
import ./Wasm.bend as W

# The search inside the third loop of a rebuild. It walks over the slots
# until one is free or names a row with the same key.

# The table that is searched, the row that wants a slot and its key. The
# frame holds a copy of that row.
type Hunt is Data:
  Hunt{site: A.Site, table: List<&2,List<&2,Nat>>, row: Nat, key: Nat, mask: Nat, home: Nat, frame: W.Slot}

def locals(+rec: W.Slot, +p: N.Place, +g: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat, +i: Nat, +key: Nat, +mask: Nat, +home: Nat) -> W.Locals:
  W.SetAt{31n,W.Unknown{},W.SetAt{30n,W.Unknown{},W.SetAt{29n,W.Unknown{},W.SetAt{28n,W.Unknown{},W.SetAt{27n,W.Unknown{},W.SetAt{26n,W.Unknown{},W.SetAt{25n,W.Unknown{},W.SetAt{24n,W.Unknown{},W.SetAt{23n,W.Unknown{},W.SetAt{22n,W.Unknown{},W.SetAt{21n,W.Unknown{},W.SetAt{20n,W.Unknown{},W.SetAt{19n,W.Flag{False{}},W.SetAt{18n,rec,W.SetAt{17n,W.Frame{4096n},W.SetAt{16n,rec,W.SetAt{15n,W.Frame{0n},W.SetAt{14n,W.Unknown{},W.SetAt{13n,W.Unknown{},W.SetAt{12n,W.Unknown{},W.SetAt{11n,W.Long{mask},W.SetAt{10n,W.Long{key},W.SetAt{9n,L.slot_rows(p,g),W.SetAt{8n,W.Long{i},W.SetAt{7n,W.Long{S.rows(extras)},W.SetAt{6n,W.Long{i},W.SetAt{5n,W.Long{home},W.SetAt{4n,W.Unknown{},W.SetAt{3n,L.extra_rows(p,extras),W.SetAt{2n,W.Unknown{},W.SetAt{1n,W.Long{id},W.SetAt{0n,rec,W.BaseLocals{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def scope(o: Hunt) -> W.Locals:
  match o:
    case Hunt{A.Site{+nodes,+slots,+direct,+extras,+count,+id,+p},+g,+i,+key,+mask,+home,+edit}:
      locals(W.Mutable{N.record(p),0n,N.fields(nodes,slots,direct,extras,count,p)},p,g,extras,id,i,key,mask,home)

def state(o: Hunt) -> W.State:
  match o:
    case Hunt{A.Site{+nodes,+slots,+direct,+extras,+count,+id,+p},+g,+i,+key,+mask,+home,+edit}:
      W.Linking{W.Copying{W.Saved{},8288n,W.Unknown{}},N.fields(nodes,g,direct,extras,count,p),Nil{},edit}

def slots(o: Hunt) -> List<&2,List<&2,Nat>>:
  match o:
    case Hunt{site,g,i,key,mask,home,edit}: g

def key_of(o: Hunt) -> Nat:
  match o:
    case Hunt{site,g,i,key,mask,home,edit}: key

def mask_of(o: Hunt) -> Nat:
  match o:
    case Hunt{site,g,i,key,mask,home,edit}: mask

def rows(o: Hunt) -> List<&2,List<&2,Nat>>:
  match o:
    case Hunt{A.Site{nodes,slots,direct,extras,count,id,p},g,i,key,mask,home,edit}: extras

def place(o: Hunt) -> N.Place:
  match o:
    case Hunt{A.Site{nodes,slots,direct,extras,count,id,p},g,i,key,mask,home,edit}: p

def before(+o: Hunt, +j: Nat) -> W.Flow:
  W.Run{W.SetAt{12n,W.Long{j},scope(o)},W.EmptyStack{},state(o)}

# What a visit leaves behind after it read the slot.
def looked(+o: Hunt, +j: Nat) -> W.Locals:
  W.SetAt{20n,W.Full32{T.get(slots(o),j)},W.SetAt{13n,L.slot_rows(place(o),slots(o)),W.SetAt{20n,W.Header{N.head(place(o),1n),L.slot_rows(place(o),slots(o))},W.SetAt{12n,W.Long{j},scope(o)}}}}

# And after it read the row that the slot names.
def tested(+o: Hunt, +j: Nat) -> W.Locals:
  W.SetAt{14n,W.Long{R.row_of(slots(o),j)},W.SetAt{13n,L.extra_rows(place(o),rows(o)),W.SetAt{21n,W.Header{N.head(place(o),3n),L.extra_rows(place(o),rows(o))},looked(o,j)}}}

def found(+o: Hunt, +j: Nat, entry: Nat) -> W.Flow:
  match entry:
    case 0n: W.Jump{1n,W.SetAt{4n,W.Long{j},looked(o,j)},state(o)}
    case 1n+k: W.Jump{1n,W.SetAt{4n,W.Long{j},tested(o,j)},state(o)}

def visit(+o: Hunt, +j: Nat, +m: Nat) -> W.Lap:
  W.note_lap(Laps.visit(~W.nested,L.seek(),before(o,j),m,8288n))

def laps(+n: Nat, +l: W.Lap, +o: Hunt, +m: Nat) -> W.Flow:
  W.note_laps(~W.nested,n,l,L.seek(),[12n],scope(o),m,8288n)

# The checks of a visit, one equation for each branch.
def Inside(+o: Hunt, +j: Nat) -> Data:
  +Sigma<{Nat.is_ge(j,S.rows(slots(o))) == False{} : Bool}, _ => {Nat.is_lt(j,S.rows(slots(o))) == True{} : Bool}>

def Names(+o: Hunt, +j: Nat) -> Data:
  +Sigma<{Nat.is_eq(T.get(slots(o),j),0n) == False{} : Bool}, _ => +Sigma<{Nat.is_ge(R.row_of(slots(o),j),S.rows(rows(o))) == False{} : Bool}, _ =>
    {Nat.is_lt(R.row_of(slots(o),j),S.rows(rows(o))) == True{} : Bool}>>

def Same(+o: Hunt, +j: Nat, +b: Bool) -> Data:
  {Bool.not(Nat.is_eq(B.extend(31n,32n,T.get(rows(o),R.row_of(slots(o),j))),key_of(o))) == Bool.not(b) : Bool}

def free(o: Hunt, +j: Nat, +m: Nat, inside: Inside(o,j), +none: {Nat.is_eq(T.get(slots(o),j),0n) == True{} : Bool}) -> {visit(o,j,m) == W.Off{found(o,j,0n)} : W.Lap}:
  match o:
    case Hunt{A.Site{+nodes,+first,+direct,+extras,+count,+id,+p},+g,+i,+key,+mask,+home,+edit}:
      (+one,+two) = inside
      +o : Hunt = Hunt{A.Site{nodes,first,direct,extras,count,id,p},g,i,key,mask,home,edit}
      Laps.out(~W.nested,L.seek(),K.Turn{5n,False{},K.Turn{1n,True{},K.Turn{1n,True{},K.Turn{0n,True{},K.Ahead{}}}}},before(o,j),m,8288n,found(o,j,0n),(one,(two,(two,(none,{==})))))

def hit(o: Hunt, +j: Nat, +m: Nat, inside: Inside(o,j), names: Names(o,j), +same: Same(o,j,True{})) -> {visit(o,j,m) == W.Off{found(o,j,1n)} : W.Lap}:
  match o:
    case Hunt{A.Site{+nodes,+first,+direct,+extras,+count,+id,+p},+g,+i,+key,+mask,+home,+edit}:
      (+one,+two) = inside
      (+some,(+three,+four)) = names
      +o : Hunt = Hunt{A.Site{nodes,first,direct,extras,count,id,p},g,i,key,mask,home,edit}
      Laps.out(~W.nested,L.seek(),K.Turn{5n,False{},K.Turn{1n,True{},K.Turn{1n,True{},K.Turn{0n,False{},K.Turn{5n,False{},K.Turn{1n,True{},K.Turn{3n,True{},K.Turn{0n,False{},K.Ahead{}}}}}}}}},before(o,j),m,8288n,found(o,j,1n),
        (one,(two,(two,(some,(three,(four,(four,(same,{==})))))))))

def miss(o: Hunt, +j: Nat, +m: Nat, inside: Inside(o,j), names: Names(o,j), +same: Same(o,j,False{})) -> Laps.Goes(visit(o,j,m),[12n],scope(o),before(o,Q.advance(mask_of(o),j))):
  match o:
    case Hunt{A.Site{+nodes,+first,+direct,+extras,+count,+id,+p},+g,+i,+key,+mask,+home,+edit}:
      (+one,+two) = inside
      (+some,(+three,+four)) = names
      +o : Hunt = Hunt{A.Site{nodes,first,direct,extras,count,id,p},g,i,key,mask,home,edit}
      Laps.onto(~W.nested,L.seek(),K.Turn{5n,False{},K.Turn{1n,True{},K.Turn{1n,True{},K.Turn{0n,False{},K.Turn{5n,False{},K.Turn{1n,True{},K.Turn{3n,True{},K.Turn{0n,True{},K.Ahead{}}}}}}}}},before(o,j),m,8288n,[12n],scope(o),before(o,Q.advance(mask,j)),
        (one,(two,(two,(some,(three,(four,(four,(same,{==})))))))))

def table(+o: Hunt) -> J.Table:
  J.Index{slots(o),rows(o),key_of(o)}

# What the search needs to know about the table.
def Fine(+o: Hunt, +k: Nat) -> Data:
  +Sigma<{mask_of(o) == Z.mask(k) : Nat}, _ => +Sigma<{S.rows(slots(o)) == 1n+Z.mask(k) : Nat}, _ => +Sigma<{Nat.is_lt(k,63n) == True{} : Bool}, _ =>
    +Sigma<P.Few(S.rows(rows(o))), _ => {S.references(slots(o),S.rows(rows(o))) == True{} : Bool}>>>>

def number(v: S.Value) -> Nat:
  match v:
    case S.Good{S.Word{x}}: x
    case _: 0n

def ticked(+k: Nat, +i: Nat, cap: Z.Below(k,63n), inside: Z.Below(i,Z.weight(k))) -> {Q.advance(Z.mask(k),i) == M.tick(Z.mask(k),i) : Nat}:
  %D.advance(k,i,S.Modulo{0n},cap,inside) : {Q.advance(Z.mask(k),i) == number(_) : Nat}
  {==}

def rowed(+o: Hunt, +i: Nat, less: {Nat.is_lt(i,S.rows(slots(o))) == True{} : Bool}) -> Inside(o,i):
  +less = less
  (R.reversed(Nat.cmp(i,S.rows(slots(o))),less),less)

def indexed(+o: Hunt, +i: Nat, +r: Nat, +less: {Nat.is_lt(r,S.rows(rows(o))) == True{} : Bool}, +few: P.Few(S.rows(rows(o))), +entry: {T.get(slots(o),i) == 1n+r : Nat}) -> {R.row_of(slots(o),i) == r : Nat}:
  %Equal.sym(Nat,T.get(slots(o),i),1n+r,entry) : {B.extend(31n,32n,S.difference(32n,_,1n)) == r : Nat}
  R.named(r,X.shrunk(31n,r,S.rows(rows(o)),less,E.next(30n,S.rows(rows(o)),few)))

def names(+o: Hunt, +i: Nat, +r: Nat, +less: {Nat.is_lt(r,S.rows(rows(o))) == True{} : Bool}, +few: P.Few(S.rows(rows(o))), +entry: {T.get(slots(o),i) == 1n+r : Nat}) -> Names(o,i):
  +at : {R.row_of(slots(o),i) == r : Nat} = indexed(o,i,r,less,few,entry)
  (%Equal.sym(Nat,T.get(slots(o),i),1n+r,entry) : {Nat.is_eq(_,0n) == False{} : Bool} {==},
   (%Equal.sym(Nat,R.row_of(slots(o),i),r,at) : {Nat.is_ge(_,S.rows(rows(o))) == False{} : Bool} R.reversed(Nat.cmp(r,S.rows(rows(o))),less),
    %Equal.sym(Nat,R.row_of(slots(o),i),r,at) : {Nat.is_lt(_,S.rows(rows(o))) == True{} : Bool} less))

# The row that an entry names holds the key or does not.
def same(+o: Hunt, +i: Nat, +r: Nat, +b: Bool, +at: {R.row_of(slots(o),i) == r : Nat}, +entry: {T.get(slots(o),i) == 1n+r : Nat}, +stop: {J.stop(table(o),i) == b : Bool}) -> Same(o,i,b):
  %Equal.sym(Nat,R.row_of(slots(o),i),r,at) : {Bool.not(Nat.is_eq(B.extend(31n,32n,T.get(rows(o),_)),key_of(o))) == Bool.not(b) : Bool}
  R.flipped(Nat.is_eq(B.extend(31n,32n,T.get(rows(o),r)),key_of(o)),b,%entry : {J.accepts(_,rows(o),key_of(o)) == b : Bool} stop)

def lower(+o: Hunt, +i: Nat, +r: Nat, +less: {Nat.is_lt(i,S.rows(slots(o))) == True{} : Bool}, +links: {S.references(slots(o),S.rows(rows(o))) == True{} : Bool}, +entry: {T.get(slots(o),i) == 1n+r : Nat}) -> {Nat.is_lt(r,S.rows(rows(o))) == True{} : Bool}:
  %G.strict(r,S.rows(rows(o))) : {_ == True{} : Bool}
  %entry : {Nat.is_le(_,S.rows(rows(o))) == True{} : Bool}
  Y.bound(True{},slots(o),S.rows(rows(o)),i,links,less)

# The visit that finds the slot.
def stopped(entry: Nat, +o: Hunt, +i: Nat, +m: Nat, +less: {Nat.is_lt(i,S.rows(slots(o))) == True{} : Bool}, +few: P.Few(S.rows(rows(o))), +links: {S.references(slots(o),S.rows(rows(o))) == True{} : Bool},
            +stop: {J.stop(table(o),i) == True{} : Bool}, +same_entry: {T.get(slots(o),i) == entry : Nat}) -> {visit(o,i,m) == W.Off{found(o,i,entry)} : W.Lap}:
  match entry:
    case 0n: free(o,i,m,rowed(o,i,less),%Equal.sym(Nat,T.get(slots(o),i),0n,same_entry) : {Nat.is_eq(_,0n) == True{} : Bool} {==})
    case 1n+ +r:
      +low = lower(o,i,r,less,links,same_entry)
      hit(o,i,m,rowed(o,i,less),names(o,i,r,low,few,same_entry),same(o,i,r,True{},indexed(o,i,r,low,few,same_entry),same_entry,stop))

# A visit that goes on to the next slot.
def passed(entry: Nat, +o: Hunt, +i: Nat, +m: Nat, +less: {Nat.is_lt(i,S.rows(slots(o))) == True{} : Bool}, +few: P.Few(S.rows(rows(o))), +links: {S.references(slots(o),S.rows(rows(o))) == True{} : Bool},
           +stop: {J.stop(table(o),i) == False{} : Bool}, +same_entry: {T.get(slots(o),i) == entry : Nat}) -> Laps.Goes(visit(o,i,m),[12n],scope(o),before(o,Q.advance(mask_of(o),i))):
  match entry:
    case 0n: Empty.absurd(Laps.Goes(visit(o,i,m),[12n],scope(o),before(o,Q.advance(mask_of(o),i))),E.conflict(Equal.sym(Bool,True{},False{},%same_entry : {J.accepts(_,rows(o),key_of(o)) == False{} : Bool} stop)))
    case 1n+ +r:
      +low = lower(o,i,r,less,links,same_entry)
      miss(o,i,m,rowed(o,i,less),names(o,i,r,low,few,same_entry),same(o,i,r,False{},indexed(o,i,r,low,few,same_entry),same_entry,stop))

def onward(+o: Hunt, +k: Nat, +i: Nat, +m: Nat, +mask: {mask_of(o) == Z.mask(k) : Nat}, +cap: {Nat.is_lt(k,63n) == True{} : Bool}, inside: Z.Below(i,Z.weight(k)),
           ok: Laps.Goes(visit(o,i,m),[12n],scope(o),before(o,Q.advance(mask_of(o),i)))) -> Laps.Goes(visit(o,i,m),[12n],scope(o),before(o,M.tick(Z.mask(k),i))):
  %ticked(k,i,F.strict(k,63n,cap),inside) : Laps.Goes(visit(o,i,m),[12n],scope(o),before(o,_))
  %mask : Laps.Goes(visit(o,i,m),[12n],scope(o),before(o,Q.advance(_,i)))
  ok

def Hunted(+n: Nat, +o: Hunt, +i: Nat, +m: Nat, +j: Nat) -> Type:
  {laps(n,visit(o,i,m),o,m) == found(o,j,T.get(slots(o),j)) : W.Flow}

def first(+n: Nat, +o: Hunt, +i: Nat, +m: Nat, +less: {Nat.is_lt(i,S.rows(slots(o))) == True{} : Bool}, +few: P.Few(S.rows(rows(o))), +links: {S.references(slots(o),S.rows(rows(o))) == True{} : Bool},
          +stop: {J.stop(table(o),i) == True{} : Bool}) -> Hunted(n,o,i,m,i):
  Laps.off(~W.nested,visit(o,i,m),n,L.seek(),[12n],scope(o),m,8288n,found(o,i,T.get(slots(o),i)),stopped(T.get(slots(o),i),o,i,m,less,few,links,stop,{==}))

def inner(+o: Hunt, +k: Nat, +i: Nat, +size: {S.rows(slots(o)) == 1n+Z.mask(k) : Nat}, inside: Z.Below(i,1n+Z.mask(k))) -> {Nat.is_lt(i,S.rows(slots(o))) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(slots(o)),1n+Z.mask(k),size) : {Nat.is_lt(i,_) == True{} : Bool}
  I.smaller(i,1n+Z.mask(k),inside)

def step(+n: Nat, +o: Hunt, +k: Nat, +i: Nat, +m: Nat, +j: Nat, fine: Fine(o,k), +less: {Nat.is_lt(i,S.rows(slots(o))) == True{} : Bool}, +stop: {J.stop(table(o),i) == False{} : Bool},
         ih: Hunted(n,o,M.tick(Z.mask(k),i),m,j)) -> Hunted(1n+n,o,i,m,j):
  (+mask,(+size,(+cap,(+few,+links)))) = fine
  +next = before(o,M.tick(Z.mask(k),i))
  ok : Laps.Goes(visit(o,i,m),[12n],scope(o),next) =
    onward(o,k,i,m,mask,cap,%size : Z.Below(i,_) F.strict(i,S.rows(slots(o)),less),passed(T.get(slots(o),i),o,i,m,less,few,links,stop,{==}))
  Equal.trans(W.Flow,laps(1n+n,visit(o,i,m),o,m),laps(n,visit(o,M.tick(Z.mask(k),i),m),o,m),found(o,j,T.get(slots(o),j)),
    Laps.again(~W.nested,visit(o,i,m),n,L.seek(),[12n],scope(o),m,8288n,next,ok),ih)

def size_of(+o: Hunt, +k: Nat, fine: Fine(o,k)) -> {S.rows(slots(o)) == 1n+Z.mask(k) : Nat}:
  (mask,(size,rest)) = fine
  size

def ends(+n: Nat, +o: Hunt, +k: Nat, +i: Nat, +m: Nat, +j: Nat, fine: Fine(o,k), inside: Z.Below(i,1n+Z.mask(k)), stop: {J.stop(table(o),i) == True{} : Bool}, eq: {i == j : Nat}) -> Hunted(n,o,i,m,j):
  (mask,(+size,(cap,(+few,+links)))) = fine
  %eq : Hunted(n,o,i,m,_)
  first(n,o,i,m,inner(o,k,i,size,inside),few,links,stop)

# All visits. The search ends at the slot that the relation describes.
def hunts(n: Nat, d: Nat, +o: Hunt, +k: Nat, +i: Nat, +m: Nat, +j: Nat, +fine: Fine(o,k), room: Z.Below(d,n), path: J.First(d,table(o),Z.mask(k),i,j)) -> Hunted(n,o,i,m,j):
  match n d:
    case 0n +e: Empty.absurd(Hunted(0n,o,i,m,j),B.impossible(e,room))
    case 1n+ +t 0n:
      (inside,stop,eq) = path
      ends(1n+t,o,k,i,m,j,fine,inside,stop,eq)
    case 1n+ +t 1n+ +e:
      (inside,stop,rest) = path
      step(t,o,k,i,m,j,fine,inner(o,k,i,size_of(o,k,fine),inside),stop,hunts(t,e,o,k,M.tick(Z.mask(k),i),m,j,fine,room,rest))
