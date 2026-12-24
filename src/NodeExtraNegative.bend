import Base
import ./Enlarge.bend as E
import ./NodeExtraHashed.bend as H
import ./NodeExtraHashedRun.bend as G
import ./NodeExtraInsert.bend as I
import ./NodeExtraLoops.bend as L
import ./NodeExtraMachine.bend as N
import ./NodeExtraQuery.bend as Q
import ./NodeExtraRebuild.bend as Y
import ./NodeExtras.bend as X
import ./NodeExtraSearch.bend as T
import ./NodeExtraSteps.bend as P
import ./ProbeResult.bend as D
import ./ProbeTable.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Trek.bend as K
import ./Wasm.bend as W

# The compiled function gives the row of a negative id, or a new one, and
# leaves the record that the source leaves.

# The compiled search of a table that is ready for it.
def replied(+h: X.Hash, +hash: T.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat,
            +ready: T.Ready(slots,S.rows(extras))) -> Q.Reply(N.search(),nodes,slots,direct,extras,count,id,p,m,X.position(h,slots,extras,id)):
  Q.found(h,hash,nodes,slots,direct,extras,count,id,p,m,ready,T.answered(h,hash,slots,extras,id,ready),D.answer(slots,extras,id,B.shape(slots,S.rows(extras),
    %Equal.sym(Bool,S.ready(slots,S.rows(extras)),True{},ready) : {S.bit(_) == S.bit(True{}) : S.Value} {==})))

def row(+h: X.Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat, slot: T.Slot(h,slots,extras,id)) -> {Nat.is_lt(X.position(h,slots,extras,id),S.rows(slots)) == True{} : Bool}:
  (exact,within) = slot
  within

def inside(+h: X.Hash, +hash: T.Hashed(h), +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat, +ready: T.Ready(slots,S.rows(extras))) -> {Nat.is_lt(X.position(h,slots,extras,id),S.rows(slots)) == True{} : Bool}:
  row(h,slots,extras,id,T.answered(h,hash,slots,extras,id,ready))

def Ends(+query: W.Code, +h: X.Hash, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat) -> Type:
  G.Ran(query,nodes,slots,direct,extras,count,id,p,m,X.answer(B.get(slots,X.position(h,slots,extras,id)),S.rows(extras),X.record(nodes,slots,direct,extras,count),X.hashed(h,nodes,slots,direct,extras,count,id)))

def fits(b: Bool, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +fit: I.Fit(b,slots,extras), +same: {b == True{} : Bool}) -> I.Fit(True{},slots,extras):
  %same : I.Fit(_,slots,extras)
  fit

def overfull(n: Nat) -> {Bool.not(Nat.is_lt(n,0n)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

# What the search says before a rebuild. Without slots it does not run.
def Asked(n: Nat, +slots: List<&2,List<&2,Nat>>, +query: W.Code, +h: X.Hash, +nodes: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+k: Q.Reply(query,nodes,slots,direct,extras,count,id,p,m,X.position(h,slots,extras,id))

def viewed(slots: List<&2,List<&2,Nat>>, +n: Nat, view: H.View(slots,n), +some: {Nat.is_lt(0n,S.rows(slots)) == True{} : Bool}) -> T.Ready(slots,n):
  match slots:
    case Nil{}: Empty.absurd(T.Ready(Nil{},n),E.conflict(some))
    case +a <> +rest: view

def filled(+n: Nat, +k: Nat, +same: {n == 1n+k : Nat}) -> {Nat.is_lt(0n,n) == True{} : Bool}:
  %Equal.sym(Nat,n,1n+k,same) : {Nat.is_lt(0n,_) == True{} : Bool}
  {==}

def asked(n: Nat, +slots: List<&2,List<&2,Nat>>, +h: X.Hash, +hash: T.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +view: H.View(slots,S.rows(extras)), +same: {S.rows(slots) == n : Nat}) ->
  Asked(n,slots,N.search(),h,nodes,direct,extras,count,id,p,m):
  match n:
    case 0n: Unit{}
    case 1n+ +k: replied(h,hash,nodes,slots,direct,extras,count,id,p,m,viewed(slots,S.rows(extras),view,filled(S.rows(slots),k,same)))

def vacant(slots: List<&2,List<&2,Nat>>, +i: Nat, +zero: {S.rows(slots) == 0n : Nat}) -> {B.get(slots,i) == 0n : Nat}:
  match slots:
    case Nil{}: H.none(i)
    case +a <> +rest: Empty.absurd({B.get(a <> rest,i) == 0n : Nat},E.conflict(%zero : {Nat.is_lt(0n,_) == True{} : Bool} {==}))

# A function without slots starts with a rebuild. The table stays a name, or
# the checker computes the first 32 slots.
def empty(+slots: List<&2,List<&2,Nat>>, +query: W.Code, +w: Nat, +depth: Y.Depth(w), +h: X.Hash, +hash: T.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat,
          +neg: {Z.high(63n,id) == True{} : Bool}, +few: P.Few(S.rows(extras)), +some: P.Few(count), +small: P.Few(S.rows(slots)), +cells: {S.single_rows(slots) == True{} : Bool},
          +fit: I.Fit(X.crowded(slots,count),slots,extras), +zero: {S.rows(slots) == 0n : Nat}, +full: {X.crowded(slots,count) == True{} : Bool}, +vacant: {B.get(slots,X.position(h,slots,extras,id)) == 0n : Nat},
          again: Q.Reply(query,nodes,I.table(X.crowded(slots,count),h,slots,extras),direct,extras,count,id,p,m,X.position(h,I.table(X.crowded(slots,count),h,slots,extras),extras,id)),
          +within: {Nat.is_lt(X.position(h,I.table(X.crowded(slots,count),h,slots,extras),extras,id),S.rows(I.table(X.crowded(slots,count),h,slots,extras))) == True{} : Bool}) ->
  Ends(query,h,nodes,slots,direct,extras,count,id,p,m):
  %Equal.sym(Nat,B.get(slots,X.position(h,slots,extras,id)),0n,vacant) :
    G.Ran(query,nodes,slots,direct,extras,count,id,p,m,X.answer(_,S.rows(extras),X.record(nodes,slots,direct,extras,count),X.hashed(h,nodes,slots,direct,extras,count,id)))
  %Equal.sym(Bool,X.crowded(slots,count),True{},full) : G.Ran(query,nodes,slots,direct,extras,count,id,p,m,G.made(h,nodes,I.table(_,h,slots,extras),direct,extras,count,id))
  G.begins(query,nodes,slots,direct,extras,count,id,p,m,w,depth,h,hash,neg,few,some,small,cells,full,fits(X.crowded(slots,count),slots,extras,fit,full),zero,
    %full : Q.Reply(query,nodes,I.table(_,h,slots,extras),direct,extras,count,id,p,m,X.position(h,I.table(_,h,slots,extras),extras,id)) again,
    %full : {Nat.is_lt(X.position(h,I.table(_,h,slots,extras),extras,id),S.rows(I.table(_,h,slots,extras))) == True{} : Bool} within)

# The code of the search is an argument here. Otherwise the checker runs it
# to compare two spellings of the table.
def whole(n: Nat, +slots: List<&2,List<&2,Nat>>, +query: W.Code, +w: Nat, +depth: Y.Depth(w), +h: X.Hash, +hash: T.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat,
          +neg: {Z.high(63n,id) == True{} : Bool}, +few: P.Few(S.rows(extras)), +some: P.Few(count), +small: P.Few(S.rows(slots)), +cells: {S.single_rows(slots) == True{} : Bool},
          +fit: I.Fit(X.crowded(slots,count),slots,extras), +view: H.View(slots,S.rows(extras)), first: Asked(n,slots,query,h,nodes,direct,extras,count,id,p,m),
          again: Q.Reply(query,nodes,I.table(X.crowded(slots,count),h,slots,extras),direct,extras,count,id,p,m,X.position(h,I.table(X.crowded(slots,count),h,slots,extras),extras,id)),
          +within: {Nat.is_lt(X.position(h,I.table(X.crowded(slots,count),h,slots,extras),extras,id),S.rows(I.table(X.crowded(slots,count),h,slots,extras))) == True{} : Bool}, +same: {S.rows(slots) == n : Nat}) ->
  Ends(query,h,nodes,slots,direct,extras,count,id,p,m):
  match n:
    case 0n:
      empty(slots,query,w,depth,h,hash,nodes,direct,extras,count,id,p,m,neg,few,some,small,cells,fit,same,
        %Equal.sym(Nat,S.rows(slots),0n,same) : {Bool.not(Nat.is_lt(Z.twice(count),_)) == True{} : Bool} overfull(Z.twice(count)),
        vacant(slots,X.position(h,slots,extras,id),same),again,within)
    case 1n+ +k:
      +j = X.position(h,slots,extras,id)
      +more = filled(S.rows(slots),k,same)
      +ready = viewed(slots,S.rows(extras),view,more)
      +here = inside(h,hash,slots,extras,id,ready)
      G.finds(B.get(slots,j),query,nodes,slots,direct,extras,count,id,p,m,j,w,depth,h,hash,neg,few,some,small,cells,fit,
        first,here,{==},H.light(slots,S.rows(extras),j,H.linked(slots,S.rows(extras),ready),here),more,
        %Equal.sym(Nat,S.rows(slots),1n+k,same) : {Bool.not(Nat.is_eq(_,0n)) == True{} : Bool} {==},
        %Equal.sym(Nat,S.rows(slots),1n+k,same) : {X.capacity(_) == Z.twice(_) : Nat} {==},again,within,{==})

# The search is back in the code of the function.
def ran(+w: Nat, +depth: Y.Depth(w), +h: X.Hash, +hash: T.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat,
        +neg: {Z.high(63n,id) == True{} : Bool}, +cells: {S.single_rows(slots) == True{} : Bool}, +facts: H.Facts(slots,extras,count,id)) ->
  {W.rebuilt_answer(K.run(~W.note_loop,N.code(),N.start(nodes,slots,direct,extras,count,id,p),m,8288n,8288n,8288n)) ==
   X.answer(B.get(slots,X.position(h,slots,extras,id)),S.rows(extras),X.record(nodes,slots,direct,extras,count),X.hashed(h,nodes,slots,direct,extras,count,id)) : S.Value}:
  (+few,(+some,(+small,(+fits,(+fit,+view))))) = facts
  %L.asked() : {W.rebuilt_answer(K.run(~W.note_loop,_,N.start(nodes,slots,direct,extras,count,id,p),m,8288n,8288n,8288n)) ==
    X.answer(B.get(slots,X.position(h,slots,extras,id)),S.rows(extras),X.record(nodes,slots,direct,extras,count),X.hashed(h,nodes,slots,direct,extras,count,id)) : S.Value}
  +t = I.table(X.crowded(slots,count),h,slots,extras)
  +ready = I.searchable(X.crowded(slots,count),w,depth,h,slots,extras,few,fit)
  whole(S.rows(slots),slots,N.search(),w,depth,h,hash,nodes,direct,extras,count,id,p,m,neg,few,some,small,cells,fit,view,
    asked(S.rows(slots),slots,h,hash,nodes,direct,extras,count,id,p,m,view,{==}),replied(h,hash,nodes,t,direct,extras,count,id,p,m,ready),inside(h,hash,t,extras,id,ready),{==})
