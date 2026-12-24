import Base
import ./NodeExtraClear.bend as A
import ./NodeExtraEnter.bend as D
import ./NodeExtraLoops.bend as L
import ./NodeExtraMachine.bend as N
import ./NodeExtraPath.bend as R
import ./NodeExtraProbe.bend as O
import ./NodeExtraQuery.bend as Q
import ./NodeExtraRefill.bend as F
import ./NodeExtras.bend as X
import ./NodeExtraWiden.bend as G
import ./SelectedFlow.bend as J
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Trek.bend as K
import ./Wasm.bend as W

# The compiled function gives a negative id that has no row a new one. The
# paths here run from the start of the body to its end. Each loop and each
# search on them is replaced by its result, which is a premise.

# The locals after the first search found a free slot.
def missed(o: A.Site, +j: Nat) -> W.Locals:
  match o:
    case A.Site{+nodes,+slots,+direct,+extras,+count,+id,+p}:
      +table : W.Slot = W.Header{N.head(p,1n),L.slot_rows(p,slots)}
      W.SetAt{16n,table,W.SetAt{16n,W.Full32{S.cell(S.row_at(slots,j),0n)},W.SetAt{7n,W.Long{j},W.SetAt{6n,L.slot_rows(p,slots),W.SetAt{16n,table,W.SetAt{16n,table,L.ready(id,p,N.fields(nodes,slots,direct,extras,count,p))}}}}}}

# The locals after a rebuild.
def locals(f: W.Flow) -> W.Locals:
  match f:
    case W.Jump{d,ls,st}: ls
    case _: W.BaseLocals{}

# The locals at the last search. The table may be new by then.
def sought(o: A.Site, +t: List<&2,List<&2,Nat>>, +ls: W.Locals) -> W.Locals:
  match o:
    case A.Site{+nodes,+slots,+direct,+extras,+count,+id,+p}:
      W.SetAt{4n,L.slot_rows(p,t),W.SetAt{16n,W.Header{N.head(p,1n),L.slot_rows(p,t)},W.SetAt{3n,W.Long{S.rows(extras)},W.SetAt{16n,W.Header{N.head(p,3n),L.extra_rows(p,extras)},ls}}}}

def linking(+o: A.Site, +t: List<&2,List<&2,Nat>>, +edit: W.Slot) -> W.State:
  W.Linking{W.Copying{W.Saved{},8288n,W.Unknown{}},A.fields(o,t),Nil{},edit}

def last(+o: A.Site, +t: List<&2,List<&2,Nat>>, +edit: W.Slot, +j: Nat, +ls: W.Locals) -> W.Flow:
  W.Run{sought(o,t,ls),W.Push{W.Long{j},W.EmptyStack{}},linking(o,t,edit)}

# What the path does once the table has a free slot. It stores the number of
# the new row plus one there, and appends the row.
def ending(+k: Nat, +reply: W.Flow) -> K.Route:
  K.Cut{k,reply,K.Turn{0n,False{},K.Turn{1n,True{},K.Turn{1n,True{},K.Turn{35n,True{},K.Turn{0n,True{},K.Ahead{}}}}}}}

# The place of the new entry, and the checks of the append.
def Slot(+t: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +j: Nat) -> Data:
  +Sigma<{Nat.is_ge(j,S.rows(t)) == False{} : Bool}, _ => +Sigma<{Nat.is_lt(j,S.rows(t)) == True{} : Bool}, _ =>
    +Sigma<R.Current(S.rows(extras)), _ => {Nat.is_eq(S.rows(extras),S.rows(extras)) == True{} : Bool}>>>

# The record with the new entry at a slot of the table t.
def stored(+nodes: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +j: Nat) -> S.Value:
  R.answer(S.rows(extras),N.fields(nodes,R.entered(t,j,S.rows(extras)),direct,X.added(extras,id),S.sum(64n,count,1n),p))

def kept_route(+first: W.Flow, +second: W.Flow) -> K.Route:
  K.Turn{5n,True{},K.Turn{5n,False{},K.Cut{12n,first,K.Turn{0n,False{},K.Turn{1n,True{},K.Turn{1n,True{},K.Turn{0n,True{},K.Turn{8n,True{},ending(24n,second)}}}}}}}}

# The first search ends at a free slot, and the table stays at most half
# full. The second search is the same, but this path does not use that.
def keeps(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +j: Nat, +y: Nat,
         +sign: {Cmp.is_lt(Z.order(Z.high(63n,id),False{},id,0n)) == True{} : Bool},
         +some: {Bool.not(Cmp.is_gt(Z.order(Z.high(63n,S.rows(slots)),False{},S.rows(slots),0n))) == False{} : Bool},
         reply: Q.Reply(query,nodes,slots,direct,extras,count,id,p,m,j),
         +bound: {Nat.is_ge(j,S.rows(slots)) == False{} : Bool}, +below: {Nat.is_lt(j,S.rows(slots)) == True{} : Bool},
         +free: {Nat.is_eq(S.cell(S.row_at(slots,j),0n),0n) == True{} : Bool},
         +light: {Bool.not(Cmp.is_ge(Z.order(Z.high(63n,S.multiply(64n,count,2n)),Z.high(63n,S.rows(slots)),S.multiply(64n,count,2n),S.rows(slots)))) == True{} : Bool},
         again: Q.Reply(query,nodes,slots,direct,extras,count,id,p,m,y), slot: Slot(slots,extras,y)) ->
  K.Reaches(L.ask(N.code(),query),kept_route(L.replied(id,p,N.fields(nodes,slots,direct,extras,count,p),slots,j),
      last(A.Site{nodes,slots,direct,extras,count,id,p},slots,W.Unknown{},y,missed(A.Site{nodes,slots,direct,extras,count,id,p},j))),
    N.start(nodes,slots,direct,extras,count,id,p),m,8288n,stored(nodes,slots,direct,extras,count,id,p,y)):
  (+over,(+under,(+now,+same))) = slot
  +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
  +fs = N.fields(nodes,slots,direct,extras,count,p)
  +rec = O.record(slots,extras,Q.rest(nodes,direct,count,p))
  +found = W.run_with(query,O.layout(rec,id),m,W.record_visits(rec,W.queried_field(query)))
  +table : W.Slot = W.Header{N.head(p,1n),L.slot_rows(p,slots)}
  (sign,(some,(Q.pushed(found,j,W.SetAt{6n,L.slot_rows(p,slots),W.SetAt{16n,table,W.SetAt{16n,table,L.ready(id,p,fs)}}},W.EmptyStack{},linking(o,slots,W.Unknown{}),reply),
    (bound,(below,(below,(free,(light,
      (Q.pushed(found,y,sought(o,slots,missed(o,j)),W.EmptyStack{},linking(o,slots,W.Unknown{}),again),
        (over,(under,(under,(now,(same,{==}))))))))))))))

# The rounds that the three loops of a rebuild may take, and how each ends.
# The table has h slots before it and z behind it.
def Clears(+slots: List<&2,List<&2,Nat>>, +o: A.Site, +z: Nat, +m: Nat) -> Type:
  +h = S.rows(slots)
  {A.laps(D.left(o,slots),A.visit(z,h,o,slots,0n,m),z,h,o,m) == A.behind(z,h,o,X.zeros(h),h) : W.Flow}

def more(o: A.Site, +z: Nat, +g: List<&2,List<&2,Nat>>) -> Nat:
  match o:
    case A.Site{nodes,slots,direct,extras,count,id,p}: 1n+Nat.add(z,Nat.add(S.rows(nodes),Nat.add(S.rows(g),Nat.add(S.rows(direct),Nat.add(S.rows(extras),0n)))))

def Widens(+slots: List<&2,List<&2,Nat>>, +o: A.Site, +z: Nat, +m: Nat, +new: List<&2,List<&2,Nat>>) -> Type:
  +h = S.rows(slots)
  {G.laps(more(o,z,X.zeros(h)),G.visit(z,h,o,X.zeros(h),m),z,h,o,m) == G.behind(z,h,o,new) : W.Flow}

def Refills(+o: A.Site, +m: Nat, +new: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, +edit: W.Slot) -> Type:
  {D.laps(D.left(o,new),D.visit(o,new,0n,W.Unknown{},m),o,m) == F.behind(o,t,S.rows(D.rows(o)),edit) : W.Flow}

# The frame after the last loop holds the last row, if there is one.
def Rebuilt(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +z: Nat,
            +new: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, +edit: W.Slot, +y: Nat) -> Type:
  +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
  Clears(slots,o,z,m) & Widens(slots,o,z,m,new) & Refills(o,m,new,t,edit) & Q.Reply(query,nodes,t,direct,extras,count,id,p,m,y)

def rebuild(+n: Nat, +o: A.Site, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +z: Nat, +new: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, +edit: W.Slot, +y: Nat) -> K.Route:
  +h = S.rows(slots)
  +end = F.behind(o,t,S.rows(extras),edit)
  K.Cut{n,A.behind(z,h,o,X.zeros(h),h),K.Cut{1n,G.behind(z,h,o,new),K.Cut{10n,end,ending(24n,last(o,t,edit,y,locals(end)))}}}

def full_route(+first: W.Flow, +rest: K.Route) -> K.Route:
  K.Turn{5n,True{},K.Turn{5n,False{},K.Cut{12n,first,K.Turn{0n,False{},K.Turn{1n,True{},K.Turn{1n,True{},K.Turn{0n,True{},K.Turn{8n,False{},K.Turn{5n,True{},rest}}}}}}}}}

def empty_route(+rest: K.Route) -> K.Route:
  K.Turn{5n,True{},K.Turn{5n,True{},K.Turn{8n,False{},K.Turn{5n,False{},rest}}}}

def jumped(+f: W.Flow, +g: W.Flow, same: {f == g : W.Flow}, one: {J.path(g) == g : W.Flow}) -> {J.path(f) == g : W.Flow}:
  %Equal.sym(W.Flow,f,g,same) : {J.path(_) == g : W.Flow}
  one

# A table that is more than half full gets twice the slots.
def doubles(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +j: Nat, +y: Nat, +new: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, +row: W.Slot, +columns: W.Slot,
         +sign: {Cmp.is_lt(Z.order(Z.high(63n,id),False{},id,0n)) == True{} : Bool},
         +some: {Bool.not(Cmp.is_gt(Z.order(Z.high(63n,S.rows(slots)),False{},S.rows(slots),0n))) == False{} : Bool},
         reply: Q.Reply(query,nodes,slots,direct,extras,count,id,p,m,j),
         +bound: {Nat.is_ge(j,S.rows(slots)) == False{} : Bool}, +below: {Nat.is_lt(j,S.rows(slots)) == True{} : Bool},
         +free: {Nat.is_eq(S.cell(S.row_at(slots,j),0n),0n) == True{} : Bool},
         +heavy: {Bool.not(Cmp.is_ge(Z.order(Z.high(63n,S.multiply(64n,count,2n)),Z.high(63n,S.rows(slots)),S.multiply(64n,count,2n),S.rows(slots)))) == False{} : Bool},
         +size: {Bool.not(Nat.is_eq(S.rows(slots),0n)) == True{} : Bool},
         parts: Rebuilt(query,nodes,slots,direct,extras,count,id,p,m,S.multiply(64n,S.rows(slots),2n),new,t,W.Cell{4096n,row,columns},y), slot: Slot(t,extras,y)) ->
  K.Reaches(L.ask(N.code(),query),full_route(L.replied(id,p,N.fields(nodes,slots,direct,extras,count,p),slots,j),rebuild(25n,A.Site{nodes,slots,direct,extras,count,id,p},slots,extras,S.multiply(64n,S.rows(slots),2n),new,t,W.Cell{4096n,row,columns},y)),
    N.start(nodes,slots,direct,extras,count,id,p),m,8288n,stored(nodes,t,direct,extras,count,id,p,y)):
  (clear,(widen,(refill,again))) = parts
  (+over,(+under,(+now,+same))) = slot
  +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
  +rec = O.record(t,extras,Q.rest(nodes,direct,count,p))
  +found = W.run_with(query,O.layout(rec,id),m,W.record_visits(rec,W.queried_field(query)))
  +h = S.rows(slots)
  +end = F.behind(o,t,S.rows(extras),W.Cell{4096n,row,columns})
  +fs = N.fields(nodes,slots,direct,extras,count,p)
  +old = O.record(slots,extras,Q.rest(nodes,direct,count,p))
  +table : W.Slot = W.Header{N.head(p,1n),L.slot_rows(p,slots)}
  (sign,(some,(Q.pushed(W.run_with(query,O.layout(old,id),m,W.record_visits(old,W.queried_field(query))),j,W.SetAt{6n,L.slot_rows(p,slots),W.SetAt{16n,table,W.SetAt{16n,table,L.ready(id,p,fs)}}},W.EmptyStack{},linking(o,slots,W.Unknown{}),reply),
    (bound,(below,(below,(free,(heavy,(size,
      (jumped(A.laps(D.left(o,slots),A.visit(S.multiply(64n,S.rows(slots),2n),h,o,slots,0n,m),S.multiply(64n,S.rows(slots),2n),h,o,m),A.behind(S.multiply(64n,S.rows(slots),2n),h,o,X.zeros(h),h),clear,{==}),
      (jumped(G.laps(more(o,S.multiply(64n,S.rows(slots),2n),X.zeros(h)),G.visit(S.multiply(64n,S.rows(slots),2n),h,o,X.zeros(h),m),S.multiply(64n,S.rows(slots),2n),h,o,m),G.behind(S.multiply(64n,S.rows(slots),2n),h,o,new),widen,{==}),
      (jumped(D.laps(D.left(o,new),D.visit(o,new,0n,W.Unknown{},m),o,m),end,refill,{==}),
      (Q.pushed(found,y,sought(o,t,locals(end)),W.EmptyStack{},linking(o,t,W.Cell{4096n,row,columns}),again),
        (over,(under,(under,(now,(same,{==}))))))))))))))))))

# The first table has 32 slots.
def starts(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +y: Nat, +new: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, +row: W.Slot, +columns: W.Slot,
         +sign: {Cmp.is_lt(Z.order(Z.high(63n,id),False{},id,0n)) == True{} : Bool},
         +some: {Bool.not(Cmp.is_gt(Z.order(Z.high(63n,S.rows(slots)),False{},S.rows(slots),0n))) == True{} : Bool},
         +heavy: {Bool.not(Cmp.is_ge(Z.order(Z.high(63n,S.multiply(64n,count,2n)),Z.high(63n,S.rows(slots)),S.multiply(64n,count,2n),S.rows(slots)))) == False{} : Bool},
         +size: {Bool.not(Nat.is_eq(S.rows(slots),0n)) == False{} : Bool},
         parts: Rebuilt(query,nodes,slots,direct,extras,count,id,p,m,32n,new,t,W.Cell{4096n,row,columns},y), slot: Slot(t,extras,y)) ->
  K.Reaches(L.ask(N.code(),query),empty_route(rebuild(13n,A.Site{nodes,slots,direct,extras,count,id,p},slots,extras,32n,new,t,W.Cell{4096n,row,columns},y)),
    N.start(nodes,slots,direct,extras,count,id,p),m,8288n,stored(nodes,t,direct,extras,count,id,p,y)):
  (clear,(widen,(refill,again))) = parts
  (+over,(+under,(+now,+same))) = slot
  +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
  +rec = O.record(t,extras,Q.rest(nodes,direct,count,p))
  +found = W.run_with(query,O.layout(rec,id),m,W.record_visits(rec,W.queried_field(query)))
  +h = S.rows(slots)
  +end = F.behind(o,t,S.rows(extras),W.Cell{4096n,row,columns})
  (sign,(some,(heavy,(size,
      (jumped(A.laps(D.left(o,slots),A.visit(32n,h,o,slots,0n,m),32n,h,o,m),A.behind(32n,h,o,X.zeros(h),h),clear,{==}),
      (jumped(G.laps(more(o,32n,X.zeros(h)),G.visit(32n,h,o,X.zeros(h),m),32n,h,o,m),G.behind(32n,h,o,new),widen,{==}),
      (jumped(D.laps(D.left(o,new),D.visit(o,new,0n,W.Unknown{},m),o,m),end,refill,{==}),
      (Q.pushed(found,y,sought(o,t,locals(end)),W.EmptyStack{},linking(o,t,W.Cell{4096n,row,columns}),again),
        (over,(under,(under,(now,(same,{==})))))))))))))

# The same two paths when no row had to be entered again.
def bare_doubles(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +j: Nat, +y: Nat, +new: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>,
         +sign: {Cmp.is_lt(Z.order(Z.high(63n,id),False{},id,0n)) == True{} : Bool},
         +some: {Bool.not(Cmp.is_gt(Z.order(Z.high(63n,S.rows(slots)),False{},S.rows(slots),0n))) == False{} : Bool},
         reply: Q.Reply(query,nodes,slots,direct,extras,count,id,p,m,j),
         +bound: {Nat.is_ge(j,S.rows(slots)) == False{} : Bool}, +below: {Nat.is_lt(j,S.rows(slots)) == True{} : Bool},
         +free: {Nat.is_eq(S.cell(S.row_at(slots,j),0n),0n) == True{} : Bool},
         +heavy: {Bool.not(Cmp.is_ge(Z.order(Z.high(63n,S.multiply(64n,count,2n)),Z.high(63n,S.rows(slots)),S.multiply(64n,count,2n),S.rows(slots)))) == False{} : Bool},
         +size: {Bool.not(Nat.is_eq(S.rows(slots),0n)) == True{} : Bool},
         parts: Rebuilt(query,nodes,slots,direct,extras,count,id,p,m,S.multiply(64n,S.rows(slots),2n),new,t,W.Unknown{},y), slot: Slot(t,extras,y)) ->
  K.Reaches(L.ask(N.code(),query),full_route(L.replied(id,p,N.fields(nodes,slots,direct,extras,count,p),slots,j),rebuild(25n,A.Site{nodes,slots,direct,extras,count,id,p},slots,extras,S.multiply(64n,S.rows(slots),2n),new,t,W.Unknown{},y)),
    N.start(nodes,slots,direct,extras,count,id,p),m,8288n,stored(nodes,t,direct,extras,count,id,p,y)):
  (clear,(widen,(refill,again))) = parts
  (+over,(+under,(+now,+same))) = slot
  +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
  +rec = O.record(t,extras,Q.rest(nodes,direct,count,p))
  +found = W.run_with(query,O.layout(rec,id),m,W.record_visits(rec,W.queried_field(query)))
  +h = S.rows(slots)
  +end = F.behind(o,t,S.rows(extras),W.Unknown{})
  +fs = N.fields(nodes,slots,direct,extras,count,p)
  +old = O.record(slots,extras,Q.rest(nodes,direct,count,p))
  +table : W.Slot = W.Header{N.head(p,1n),L.slot_rows(p,slots)}
  (sign,(some,(Q.pushed(W.run_with(query,O.layout(old,id),m,W.record_visits(old,W.queried_field(query))),j,W.SetAt{6n,L.slot_rows(p,slots),W.SetAt{16n,table,W.SetAt{16n,table,L.ready(id,p,fs)}}},W.EmptyStack{},linking(o,slots,W.Unknown{}),reply),
    (bound,(below,(below,(free,(heavy,(size,
      (jumped(A.laps(D.left(o,slots),A.visit(S.multiply(64n,S.rows(slots),2n),h,o,slots,0n,m),S.multiply(64n,S.rows(slots),2n),h,o,m),A.behind(S.multiply(64n,S.rows(slots),2n),h,o,X.zeros(h),h),clear,{==}),
      (jumped(G.laps(more(o,S.multiply(64n,S.rows(slots),2n),X.zeros(h)),G.visit(S.multiply(64n,S.rows(slots),2n),h,o,X.zeros(h),m),S.multiply(64n,S.rows(slots),2n),h,o,m),G.behind(S.multiply(64n,S.rows(slots),2n),h,o,new),widen,{==}),
      (jumped(D.laps(D.left(o,new),D.visit(o,new,0n,W.Unknown{},m),o,m),end,refill,{==}),
      (Q.pushed(found,y,sought(o,t,locals(end)),W.EmptyStack{},linking(o,t,W.Unknown{}),again),
        (over,(under,(under,(now,(same,{==}))))))))))))))))))

# The first table of a record without extra rows.
def bare_starts(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +y: Nat, +new: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>,
         +sign: {Cmp.is_lt(Z.order(Z.high(63n,id),False{},id,0n)) == True{} : Bool},
         +some: {Bool.not(Cmp.is_gt(Z.order(Z.high(63n,S.rows(slots)),False{},S.rows(slots),0n))) == True{} : Bool},
         +heavy: {Bool.not(Cmp.is_ge(Z.order(Z.high(63n,S.multiply(64n,count,2n)),Z.high(63n,S.rows(slots)),S.multiply(64n,count,2n),S.rows(slots)))) == False{} : Bool},
         +size: {Bool.not(Nat.is_eq(S.rows(slots),0n)) == False{} : Bool},
         parts: Rebuilt(query,nodes,slots,direct,extras,count,id,p,m,32n,new,t,W.Unknown{},y), slot: Slot(t,extras,y)) ->
  K.Reaches(L.ask(N.code(),query),empty_route(rebuild(13n,A.Site{nodes,slots,direct,extras,count,id,p},slots,extras,32n,new,t,W.Unknown{},y)),
    N.start(nodes,slots,direct,extras,count,id,p),m,8288n,stored(nodes,t,direct,extras,count,id,p,y)):
  (clear,(widen,(refill,again))) = parts
  (+over,(+under,(+now,+same))) = slot
  +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
  +rec = O.record(t,extras,Q.rest(nodes,direct,count,p))
  +found = W.run_with(query,O.layout(rec,id),m,W.record_visits(rec,W.queried_field(query)))
  +h = S.rows(slots)
  +end = F.behind(o,t,S.rows(extras),W.Unknown{})
  (sign,(some,(heavy,(size,
      (jumped(A.laps(D.left(o,slots),A.visit(32n,h,o,slots,0n,m),32n,h,o,m),A.behind(32n,h,o,X.zeros(h),h),clear,{==}),
      (jumped(G.laps(more(o,32n,X.zeros(h)),G.visit(32n,h,o,X.zeros(h),m),32n,h,o,m),G.behind(32n,h,o,new),widen,{==}),
      (jumped(D.laps(D.left(o,new),D.visit(o,new,0n,W.Unknown{},m),o,m),end,refill,{==}),
      (Q.pushed(found,y,sought(o,t,locals(end)),W.EmptyStack{},linking(o,t,W.Unknown{}),again),
        (over,(under,(under,(now,(same,{==})))))))))))))
