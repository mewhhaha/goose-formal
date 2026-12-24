import Base
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./Laps.bend as Laps
import ./NodeExtraChunk.bend as C
import ./NodeExtraClear.bend as A
import ./NodeExtraFind.bend as F
import ./NodeExtraLoops.bend as L
import ./NodeExtraMachine.bend as N
import ./NodeExtraPath.bend as R
import ./NodeExtraProbe.bend as O
import ./NodeExtraProbe.bend as O
import ./NodeExtraRebuild.bend as Y
import ./NodeExtras.bend as X
import ./NodeExtraSearch.bend as Q
import ./NodeExtraSeek.bend as U
import ./NodeExtraSteps.bend as P
import ./ProbeTable.bend as T
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Trek.bend as K
import ./TypeSyncLoops.bend as H
import ./TypeSyncResult.bend as V
import ./Wasm.bend as W

# The third loop of a rebuild. It enters every row with a negative node into
# the new table, in the order of the rows.
def scope(o: A.Site) -> W.Locals:
  match o:
    case A.Site{+nodes,+slots,+direct,+extras,+count,+id,+p}:
      W.SetAt{16n,W.Mutable{N.record(p),0n,N.fields(nodes,slots,direct,extras,count,p)},L.fixed(W.Unknown{},W.Unknown{},id,p,N.fields(nodes,slots,direct,extras,count,p))}

def before(+o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot) -> W.Flow:
  W.Run{W.SetAt{6n,W.Long{i},scope(o)},W.EmptyStack{},W.Linking{W.Copying{W.Saved{},8288n,W.Unknown{}},A.fields(o,g),Nil{},edit}}

def visit(+o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot, +m: Nat) -> W.Lap:
  W.note_lap(Laps.visit(~W.note_inner,L.enter(),before(o,g,i,edit),m,8288n))

def laps(+k: Nat, +l: W.Lap, +o: A.Site, +m: Nat) -> W.Flow:
  W.note_laps(~W.note_inner,k,l,L.enter(),[6n],scope(o),m,8288n)

def rows(o: A.Site) -> List<&2,List<&2,Nat>>:
  match o:
    case A.Site{nodes,slots,direct,extras,count,id,p}: extras

# The row of the visit is copied to the frame.
def copied(+o: A.Site, +i: Nat) -> W.Slot:
  W.Cell{4096n,W.RowArgument{32n,S.row_at(rows(o),i)},N.row_columns()}

def Row(+o: A.Site, +i: Nat, +neg: Bool) -> Data:
  +Sigma<{Nat.is_ge(i,S.rows(rows(o))) == False{} : Bool}, _ => +Sigma<{Nat.is_lt(i,S.rows(rows(o))) == True{} : Bool}, _ => +Sigma<{Bool.and(Nat.is_lt(i,S.rows(rows(o))),True{}) == True{} : Bool}, _ =>
    {Cmp.is_ge(Z.order(Z.high(31n,T.get(rows(o),i)),False{},T.get(rows(o),i),0n)) == Bool.not(neg) : Bool}>>>

# The node of the row is not negative, so the row has no slot.
def skips(o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot, +m: Nat, row: Row(o,i,False{})) ->
  Laps.Goes(visit(o,g,i,edit,m),[6n],scope(o),before(o,g,S.sum(64n,i,1n),copied(o,i))):
  match o:
    case A.Site{+nodes,+slots,+direct,+extras,+count,+id,+p}:
      (+one,(+two,(+three,+four))) = row
      +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
      Laps.onto(~W.note_inner,L.enter(),K.Turn{3n,False{},K.Turn{1n,True{},K.Turn{3n,True{},K.Turn{3n,True{},K.Ahead{}}}}},before(o,g,i,edit),m,8288n,[6n],scope(o),
        before(o,g,S.sum(64n,i,1n),copied(o,i)),(one,(two,(three,(four,{==})))))

# The key of a row and the search for it.
def key(+o: A.Site, +i: Nat) -> Nat:
  B.extend(31n,32n,T.get(rows(o),i))

def hunt(+o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat) -> U.Hunt:
  F.hunt(o,g,i,key(o,i),copied(o,i))

def left(o: A.Site, +g: List<&2,List<&2,Nat>>) -> Nat:
  match o:
    case A.Site{nodes,slots,direct,extras,count,id,p}: 1n+Nat.add(S.rows(nodes),Nat.add(S.rows(g),Nat.add(S.rows(direct),Nat.add(S.rows(extras),0n))))

def Sought(+o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +m: Nat, +j: Nat, +entry: Nat) -> Data:
  {U.laps(left(o,g),U.visit(hunt(o,g,i),O.first(U.key_of(hunt(o,g,i)),F.masked(U.slots(hunt(o,g,i)))),m),hunt(o,g,i),m) == U.found(hunt(o,g,i),j,entry) : W.Flow}

def settled(+f: W.Flow, +u: U.Hunt, +j: Nat, +entry: Nat, same: {f == U.found(u,j,entry) : W.Flow}, one: {G.path(U.found(u,j,entry)) == U.found(u,j,entry) : W.Flow}) -> {G.path(f) == U.found(u,j,entry) : W.Flow}:
  %Equal.sym(W.Flow,f,U.found(u,j,entry),same) : {G.path(_) == U.found(u,j,entry) : W.Flow}
  one

def after(+g: List<&2,List<&2,Nat>>, +j: Nat, +i: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(g,j,0n,B.low(32n,S.sum(64n,i,1n)))

def Goes(+o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot, +m: Nat, +j: Nat) -> Type:
  Laps.Goes(visit(o,g,i,edit,m),[6n],scope(o),before(o,after(g,j,i),S.sum(64n,i,1n),copied(o,i)))

def route(+reply: W.Flow) -> K.Route:
  K.Turn{3n,False{},K.Turn{1n,True{},K.Turn{3n,True{},K.Turn{3n,False{},K.Cut{36n,reply,K.Turn{0n,False{},K.Turn{1n,True{},K.Turn{1n,True{},K.Ahead{}}}}}}}}}

# The search ends at a free slot.
def fills(o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot, +m: Nat, +j: Nat, row: Row(o,i,True{}), +sought: Sought(o,g,i,m,j,0n),
          +bound: {Nat.is_ge(j,S.rows(g)) == False{} : Bool}, +below: {Nat.is_lt(j,S.rows(g)) == True{} : Bool}) -> Goes(o,g,i,edit,m,j):
  match o:
    case A.Site{+nodes,+slots,+direct,+extras,+count,+id,+p}:
      (+one,(+two,(+three,+four))) = row
      +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
      +reply = U.found(hunt(o,g,i),j,0n)
      Laps.onto(~W.note_inner,L.enter(),route(reply),before(o,g,i,edit),m,8288n,[6n],scope(o),
        before(o,after(g,j,i),S.sum(64n,i,1n),copied(o,i)),
        (one,(two,(three,(four,(settled(U.laps(left(o,g),U.visit(hunt(o,g,i),O.first(U.key_of(hunt(o,g,i)),F.masked(U.slots(hunt(o,g,i)))),m),hunt(o,g,i),m),hunt(o,g,i),j,0n,sought,{==}),(bound,(below,(below,{==})))))))))

# It ends at a slot that names an earlier row with the same node.
def repeats(o: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +edit: W.Slot, +m: Nat, +j: Nat, row: Row(o,i,True{}), +sought: Sought(o,g,i,m,j,1n),
          +bound: {Nat.is_ge(j,S.rows(g)) == False{} : Bool}, +below: {Nat.is_lt(j,S.rows(g)) == True{} : Bool}) -> Goes(o,g,i,edit,m,j):
  match o:
    case A.Site{+nodes,+slots,+direct,+extras,+count,+id,+p}:
      (+one,(+two,(+three,+four))) = row
      +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
      +reply = U.found(hunt(o,g,i),j,1n)
      Laps.onto(~W.note_inner,L.enter(),route(reply),before(o,g,i,edit),m,8288n,[6n],scope(o),
        before(o,after(g,j,i),S.sum(64n,i,1n),copied(o,i)),
        (one,(two,(three,(four,(settled(U.laps(left(o,g),U.visit(hunt(o,g,i),O.first(U.key_of(hunt(o,g,i)),F.masked(U.slots(hunt(o,g,i)))),m),hunt(o,g,i),m),hunt(o,g,i),j,1n,sought,{==}),(bound,(below,(below,{==})))))))))
