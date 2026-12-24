import Base
import ./Bits.bend as Bits
import ./Enlarge.bend as E
import ./NodeExtraCapacity.bend as C
import ./NodeExtraClear.bend as A
import ./NodeExtraDirect.bend as D
import ./NodeExtraFresh.bend as V
import ./NodeExtraHashed.bend as H
import ./NodeExtraInsert.bend as I
import ./NodeExtraLoops.bend as L
import ./NodeExtraMachine.bend as N
import ./NodeExtraPath.bend as R
import ./NodeExtraQuery.bend as Q
import ./NodeExtraRebuild.bend as Y
import ./NodeExtraRefill.bend as F
import ./NodeExtraReplace.bend as G
import ./NodeExtras.bend as X
import ./NodeExtraSearch.bend as T
import ./NodeExtraSteps.bend as P
import ./ProbeTable.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Trek.bend as K
import ./TypeSyncResult.bend as O
import ./TypeSyncSize.bend as M
import ./Wasm.bend as W

# The run of the compiled function for a negative id. The search is a
# parameter, so that no step here runs its code.
def Ran(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +v: S.Value) -> Type:
  {W.rebuilt_answer(K.run(~W.note_loop,L.ask(N.code(),query),N.start(nodes,slots,direct,extras,count,id,p),m,8288n,8288n,8288n)) == v : S.Value}

# The conditions of the paths.
def lower(+r: Nat, +low: {Z.high(31n,1n+r) == False{} : Bool}) -> {Z.high(31n,r) == False{} : Bool}:
  O.shrunk(31n,r,1n+r,%Equal.sym(Bool,Nat.is_lt(r,1n+r),Nat.is_le(r,r),D.before(r,r)) : {_ == True{} : Bool} D.self(r),low)

def negative(+id: Nat, neg: {Z.high(63n,id) == True{} : Bool}) -> {Cmp.is_lt(Z.order(Z.high(63n,id),False{},id,0n)) == True{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,id),True{},neg) : {Cmp.is_lt(Z.order(_,False{},id,0n)) == True{} : Bool}
  {==}

def filled(+n: Nat, +few: P.Few(n), +some: {Nat.is_lt(0n,n) == True{} : Bool}) -> {Bool.not(Cmp.is_gt(Z.order(Z.high(63n,n),False{},n,0n))) == False{} : Bool}:
  %Equal.sym(Cmp,Z.compare(n,0n),Nat.cmp(n,0n),M.unsigned(n,0n,P.low(n,few),{==})) : {Bool.not(Cmp.is_gt(_)) == False{} : Bool}
  %Equal.sym(Bool,Cmp.is_gt(Nat.cmp(n,0n)),True{},H.positive(n,some)) : {Bool.not(_) == False{} : Bool}
  {==}

def opposite(c: Cmp) -> {Bool.not(Cmp.is_ge(c)) == Bool.not(Bool.not(Cmp.is_lt(c))) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

# The machine computes twice a number with wrapping, the source does not.
def twice(+n: Nat, +few: P.Few(n)) -> {S.multiply(64n,n,2n) == Z.twice(n) : Nat}:
  C.multiplied(64n,n,E.next(63n,Z.twice(n),I.wide(n,few)))

def load(+n: Nat, +count: Nat, +b: Bool, +small: P.Few(n), +some: P.Few(count), +same: {Bool.not(Nat.is_lt(Z.twice(count),n)) == b : Bool}) ->
  {Bool.not(Cmp.is_ge(Z.order(Z.high(63n,S.multiply(64n,count,2n)),Z.high(63n,n),S.multiply(64n,count,2n),n))) == Bool.not(b) : Bool}:
  %Equal.sym(Nat,S.multiply(64n,count,2n),Z.twice(count),twice(count,some)) : {Bool.not(Cmp.is_ge(Z.order(Z.high(63n,_),Z.high(63n,n),_,n))) == Bool.not(b) : Bool}
  %Equal.sym(Cmp,Z.compare(Z.twice(count),n),Nat.cmp(Z.twice(count),n),M.unsigned(Z.twice(count),n,I.wide(count,some),P.low(n,small))) : {Bool.not(Cmp.is_ge(_)) == Bool.not(b) : Bool}
  %same : {Bool.not(Cmp.is_ge(Nat.cmp(Z.twice(count),n))) == Bool.not(_) : Bool}
  opposite(Nat.cmp(Z.twice(count),n))

# What a new row leaves in the record when the table t gets its entry.
def made(+h: X.Hash, +nodes: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  S.apply(~S.pair,S.word(S.rows(extras)),X.record(nodes,X.put(t,X.position(h,t,extras,id),1n+S.rows(extras)),direct,X.added(extras,id),1n+count))

def valued(+h: X.Hash, +nodes: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +few: P.Few(S.rows(extras)), +some: P.Few(count)) ->
  {V.stored(nodes,t,direct,extras,count,id,p,X.position(h,t,extras,id)) == made(h,nodes,t,direct,extras,count,id) : S.Value}:
  +n = S.rows(extras)
  +y = X.position(h,t,extras,id)
  %Equal.sym(List<&2,List<&2,Nat>>,R.entered(t,y,n),X.put(t,y,1n+n),R.stored(t,y,n,few)) :
    {R.answer(n,N.fields(nodes,_,direct,X.added(extras,id),S.sum(64n,count,1n),p)) == made(h,nodes,t,direct,extras,count,id) : S.Value}
  %Equal.sym(Nat,S.sum(64n,count,1n),1n+count,E.successor(63n,count,P.low(count,some))) :
    {R.answer(n,N.fields(nodes,X.put(t,y,1n+n),direct,X.added(extras,id),_,p)) == made(h,nodes,t,direct,extras,count,id) : S.Value}
  {==}

def place(+t: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +j: Nat, +inside: {Nat.is_lt(j,S.rows(t)) == True{} : Bool}) -> V.Slot(t,extras,j):
  (R.reversed(Nat.cmp(j,S.rows(t)),inside),(inside,(R.current(S.rows(extras)),R.equal(S.rows(extras)))))

# The three ways to a new row, as statements about the whole run.
def keeps(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +j: Nat, +sign: {Cmp.is_lt(Z.order(Z.high(63n,id),False{},id,0n)) == True{} : Bool},
          +some: {Bool.not(Cmp.is_gt(Z.order(Z.high(63n,S.rows(slots)),False{},S.rows(slots),0n))) == False{} : Bool}, reply: Q.Reply(query,nodes,slots,direct,extras,count,id,p,m,j), +inside: {Nat.is_lt(j,S.rows(slots)) == True{} : Bool}, again: Q.Reply(query,nodes,slots,direct,extras,count,id,p,m,j),
          +free: {Nat.is_eq(S.cell(S.row_at(slots,j),0n),0n) == True{} : Bool}, +light: {Bool.not(Cmp.is_ge(Z.order(Z.high(63n,S.multiply(64n,count,2n)),Z.high(63n,S.rows(slots)),S.multiply(64n,count,2n),S.rows(slots)))) == True{} : Bool}) ->
  Ran(query,nodes,slots,direct,extras,count,id,p,m,V.stored(nodes,slots,direct,extras,count,id,p,j)):
  +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
  K.reached(L.ask(N.code(),query),V.kept_route(L.replied(id,p,N.fields(nodes,slots,direct,extras,count,p),slots,j),V.last(o,slots,W.Unknown{},j,V.missed(o,j))),
    N.start(nodes,slots,direct,extras,count,id,p),m,8288n,V.stored(nodes,slots,direct,extras,count,id,p,j),
    V.keeps(query,nodes,slots,direct,extras,count,id,p,m,j,j,sign,some,reply,R.reversed(Nat.cmp(j,S.rows(slots)),inside),inside,free,light,again,place(slots,extras,j,inside)))

# A nonempty table doubles.
def doubles(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +j: Nat, +y: Nat, +new: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, f: G.Frame, +sign: {Cmp.is_lt(Z.order(Z.high(63n,id),False{},id,0n)) == True{} : Bool},
            +some: {Bool.not(Cmp.is_gt(Z.order(Z.high(63n,S.rows(slots)),False{},S.rows(slots),0n))) == False{} : Bool}, reply: Q.Reply(query,nodes,slots,direct,extras,count,id,p,m,j), +inside: {Nat.is_lt(j,S.rows(slots)) == True{} : Bool}, +free: {Nat.is_eq(S.cell(S.row_at(slots,j),0n),0n) == True{} : Bool},
            +heavy: {Bool.not(Cmp.is_ge(Z.order(Z.high(63n,S.multiply(64n,count,2n)),Z.high(63n,S.rows(slots)),S.multiply(64n,count,2n),S.rows(slots)))) == False{} : Bool}, +size: {Bool.not(Nat.is_eq(S.rows(slots),0n)) == True{} : Bool},
            parts: V.Rebuilt(query,nodes,slots,direct,extras,count,id,p,m,S.multiply(64n,S.rows(slots),2n),new,t,G.held(f),y), +within: {Nat.is_lt(y,S.rows(t)) == True{} : Bool}) ->
  Ran(query,nodes,slots,direct,extras,count,id,p,m,V.stored(nodes,t,direct,extras,count,id,p,y)):
  match f:
    case G.Bare{}:
      K.reached(L.ask(N.code(),query),V.full_route(L.replied(id,p,N.fields(nodes,slots,direct,extras,count,p),slots,j),V.rebuild(25n,A.Site{nodes,slots,direct,extras,count,id,p},slots,extras,S.multiply(64n,S.rows(slots),2n),new,t,W.Unknown{},y)),
        N.start(nodes,slots,direct,extras,count,id,p),m,8288n,V.stored(nodes,t,direct,extras,count,id,p,y),
        V.bare_doubles(query,nodes,slots,direct,extras,count,id,p,m,j,y,new,t,sign,some,reply,R.reversed(Nat.cmp(j,S.rows(slots)),inside),inside,free,heavy,size,parts,place(t,extras,y,within)))
    case G.Row{+row,+columns}:
      K.reached(L.ask(N.code(),query),V.full_route(L.replied(id,p,N.fields(nodes,slots,direct,extras,count,p),slots,j),V.rebuild(25n,A.Site{nodes,slots,direct,extras,count,id,p},slots,extras,S.multiply(64n,S.rows(slots),2n),new,t,W.Cell{4096n,row,columns},y)),
        N.start(nodes,slots,direct,extras,count,id,p),m,8288n,V.stored(nodes,t,direct,extras,count,id,p,y),
        V.doubles(query,nodes,slots,direct,extras,count,id,p,m,j,y,new,t,row,columns,sign,some,reply,R.reversed(Nat.cmp(j,S.rows(slots)),inside),inside,free,heavy,size,parts,place(t,extras,y,within)))

# The first table.
def starts(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +y: Nat, +new: List<&2,List<&2,Nat>>, +t: List<&2,List<&2,Nat>>, f: G.Frame, +sign: {Cmp.is_lt(Z.order(Z.high(63n,id),False{},id,0n)) == True{} : Bool},
            +some: {Bool.not(Cmp.is_gt(Z.order(Z.high(63n,S.rows(slots)),False{},S.rows(slots),0n))) == True{} : Bool}, 
            +heavy: {Bool.not(Cmp.is_ge(Z.order(Z.high(63n,S.multiply(64n,count,2n)),Z.high(63n,S.rows(slots)),S.multiply(64n,count,2n),S.rows(slots)))) == False{} : Bool}, +size: {Bool.not(Nat.is_eq(S.rows(slots),0n)) == False{} : Bool},
            parts: V.Rebuilt(query,nodes,slots,direct,extras,count,id,p,m,32n,new,t,G.held(f),y), +within: {Nat.is_lt(y,S.rows(t)) == True{} : Bool}) ->
  Ran(query,nodes,slots,direct,extras,count,id,p,m,V.stored(nodes,t,direct,extras,count,id,p,y)):
  match f:
    case G.Bare{}:
      K.reached(L.ask(N.code(),query),V.empty_route(V.rebuild(13n,A.Site{nodes,slots,direct,extras,count,id,p},slots,extras,32n,new,t,W.Unknown{},y)),
        N.start(nodes,slots,direct,extras,count,id,p),m,8288n,V.stored(nodes,t,direct,extras,count,id,p,y),
        V.bare_starts(query,nodes,slots,direct,extras,count,id,p,m,y,new,t,sign,some,heavy,size,parts,place(t,extras,y,within)))
    case G.Row{+row,+columns}:
      K.reached(L.ask(N.code(),query),V.empty_route(V.rebuild(13n,A.Site{nodes,slots,direct,extras,count,id,p},slots,extras,32n,new,t,W.Cell{4096n,row,columns},y)),
        N.start(nodes,slots,direct,extras,count,id,p),m,8288n,V.stored(nodes,t,direct,extras,count,id,p,y),
        V.starts(query,nodes,slots,direct,extras,count,id,p,m,y,new,t,row,columns,sign,some,heavy,size,parts,place(t,extras,y,within)))

# The parts of a rebuild, for the size that the source takes.
def capacity(n: Nat, +few: P.Few(n)) -> P.Low(X.capacity(n)):
  match n:
    case 0n: {==}
    case 1n+ +k: I.wide(1n+k,few)

def gains(n: Nat) -> {Nat.is_lt(n,X.capacity(n)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: C.more(k)

def rebuilt(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +w: Nat, +depth: Y.Depth(w), +h: X.Hash, +hash: T.Hashed(h), +edit: W.Slot,
            +few: P.Few(S.rows(extras)), +small: P.Few(S.rows(slots)), +cells: {S.single_rows(slots) == True{} : Bool}, +room: C.Room(slots,extras),
            +same: {F.framed(S.rows(extras),A.Site{nodes,slots,direct,extras,count,id,p},0n,W.Unknown{}) == edit : W.Slot},
            again: Q.Reply(query,nodes,X.rebuilt(h,slots,extras),direct,extras,count,id,p,m,X.position(h,X.rebuilt(h,slots,extras),extras,id))) ->
  V.Rebuilt(query,nodes,slots,direct,extras,count,id,p,m,X.capacity(S.rows(slots)),X.zeros(X.capacity(S.rows(slots))),X.rebuilt(h,slots,extras),edit,X.position(h,X.rebuilt(h,slots,extras),extras,id)):
  +z = X.capacity(S.rows(slots))
  +new = X.zeros(z)
  (G.clears(nodes,slots,direct,extras,count,id,p,z,m,small,cells),
    (G.widens(nodes,slots,direct,extras,count,id,p,z,m,capacity(S.rows(slots),small),gains(S.rows(slots))),
      (%same : V.Refills(A.Site{nodes,slots,direct,extras,count,id,p},m,new,X.rebuilt(h,slots,extras),_)
       G.refills(nodes,slots,direct,extras,count,id,p,new,m,w,depth,h,hash,few,C.started(w,depth,slots,extras,room)),
       again)))

def larger(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +j: Nat, +w: Nat, +depth: Y.Depth(w), +h: X.Hash, +hash: T.Hashed(h), +neg: {Z.high(63n,id) == True{} : Bool}, +few: P.Few(S.rows(extras)), +some: P.Few(count), +small: P.Few(S.rows(slots)), +cells: {S.single_rows(slots) == True{} : Bool}, +full: {Bool.not(Nat.is_lt(Z.twice(count),S.rows(slots))) == True{} : Bool}, +room: C.Room(slots,extras),
           reply: Q.Reply(query,nodes,slots,direct,extras,count,id,p,m,j), +inside: {Nat.is_lt(j,S.rows(slots)) == True{} : Bool}, +free: {Nat.is_eq(S.cell(S.row_at(slots,j),0n),0n) == True{} : Bool}, +pos: {Nat.is_lt(0n,S.rows(slots)) == True{} : Bool}, +size: {Bool.not(Nat.is_eq(S.rows(slots),0n)) == True{} : Bool},
           +grow: {X.capacity(S.rows(slots)) == Z.twice(S.rows(slots)) : Nat}, again: Q.Reply(query,nodes,X.rebuilt(h,slots,extras),direct,extras,count,id,p,m,X.position(h,X.rebuilt(h,slots,extras),extras,id)), +within: {Nat.is_lt(X.position(h,X.rebuilt(h,slots,extras),extras,id),S.rows(X.rebuilt(h,slots,extras))) == True{} : Bool}) ->
  Ran(query,nodes,slots,direct,extras,count,id,p,m,made(h,nodes,X.rebuilt(h,slots,extras),direct,extras,count,id)):
  +f : G.Frame = G.frame(S.rows(extras),A.Site{nodes,slots,direct,extras,count,id,p},0n,G.Bare{})
  +same = G.framed(S.rows(extras),A.Site{nodes,slots,direct,extras,count,id,p},0n,G.Bare{})
  +t = X.rebuilt(h,slots,extras)
  +y = X.position(h,t,extras,id)
  +z = X.capacity(S.rows(slots))
  +double = S.multiply(64n,S.rows(slots),2n)
  +equal : {z == double : Nat} = Equal.trans(Nat,z,Z.twice(S.rows(slots)),double,grow,Equal.sym(Nat,double,Z.twice(S.rows(slots)),twice(S.rows(slots),small)))
  %valued(h,nodes,t,direct,extras,count,id,p,few,some) : Ran(query,nodes,slots,direct,extras,count,id,p,m,_)
  doubles(query,nodes,slots,direct,extras,count,id,p,m,j,y,X.zeros(double),t,f,negative(id,neg),filled(S.rows(slots),small,pos),reply,inside,free,load(S.rows(slots),count,True{},small,some,full),size,
    %equal : V.Rebuilt(query,nodes,slots,direct,extras,count,id,p,m,_,X.zeros(_),t,G.held(f),y) rebuilt(query,nodes,slots,direct,extras,count,id,p,m,w,depth,h,hash,G.held(f),few,small,cells,room,same,again),within)

def begins(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +w: Nat, +depth: Y.Depth(w), +h: X.Hash, +hash: T.Hashed(h), +neg: {Z.high(63n,id) == True{} : Bool}, +few: P.Few(S.rows(extras)), +some: P.Few(count), +small: P.Few(S.rows(slots)), +cells: {S.single_rows(slots) == True{} : Bool}, +full: {Bool.not(Nat.is_lt(Z.twice(count),S.rows(slots))) == True{} : Bool}, +room: C.Room(slots,extras), +zero: {S.rows(slots) == 0n : Nat}, again: Q.Reply(query,nodes,X.rebuilt(h,slots,extras),direct,extras,count,id,p,m,X.position(h,X.rebuilt(h,slots,extras),extras,id)), +within: {Nat.is_lt(X.position(h,X.rebuilt(h,slots,extras),extras,id),S.rows(X.rebuilt(h,slots,extras))) == True{} : Bool}) ->
  Ran(query,nodes,slots,direct,extras,count,id,p,m,made(h,nodes,X.rebuilt(h,slots,extras),direct,extras,count,id)):
  +f : G.Frame = G.frame(S.rows(extras),A.Site{nodes,slots,direct,extras,count,id,p},0n,G.Bare{})
  +same = G.framed(S.rows(extras),A.Site{nodes,slots,direct,extras,count,id,p},0n,G.Bare{})
  +t = X.rebuilt(h,slots,extras)
  +y = X.position(h,t,extras,id)
  +equal : {X.capacity(S.rows(slots)) == 32n : Nat} = %Equal.sym(Nat,S.rows(slots),0n,zero) : {X.capacity(_) == 32n : Nat} {==}
  %valued(h,nodes,t,direct,extras,count,id,p,few,some) : Ran(query,nodes,slots,direct,extras,count,id,p,m,_)
  starts(query,nodes,slots,direct,extras,count,id,p,m,y,X.zeros(32n),t,f,negative(id,neg),
    %Equal.sym(Nat,S.rows(slots),0n,zero) : {Bool.not(Cmp.is_gt(Z.order(Z.high(63n,_),False{},_,0n))) == True{} : Bool} {==},
    load(S.rows(slots),count,True{},small,some,full),
    %Equal.sym(Nat,S.rows(slots),0n,zero) : {Bool.not(Nat.is_eq(_,0n)) == False{} : Bool} {==},
    %equal : V.Rebuilt(query,nodes,slots,direct,extras,count,id,p,m,_,X.zeros(_),t,G.held(f),y) rebuilt(query,nodes,slots,direct,extras,count,id,p,m,w,depth,h,hash,G.held(f),few,small,cells,room,same,again),within)

# A free slot gets the new row, before or after a rebuild.
def enters(b: Bool, +query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +j: Nat, +w: Nat, +depth: Y.Depth(w), +h: X.Hash, +hash: T.Hashed(h), +neg: {Z.high(63n,id) == True{} : Bool}, +few: P.Few(S.rows(extras)), +some: P.Few(count), +small: P.Few(S.rows(slots)), +cells: {S.single_rows(slots) == True{} : Bool},
           +same: {Bool.not(Nat.is_lt(Z.twice(count),S.rows(slots))) == b : Bool}, +fit: I.Fit(b,slots,extras), reply: Q.Reply(query,nodes,slots,direct,extras,count,id,p,m,j), +inside: {Nat.is_lt(j,S.rows(slots)) == True{} : Bool}, +free: {Nat.is_eq(S.cell(S.row_at(slots,j),0n),0n) == True{} : Bool},
           +pos: {Nat.is_lt(0n,S.rows(slots)) == True{} : Bool}, +size: {Bool.not(Nat.is_eq(S.rows(slots),0n)) == True{} : Bool},
           +grow: {X.capacity(S.rows(slots)) == Z.twice(S.rows(slots)) : Nat},
           again: Q.Reply(query,nodes,I.table(b,h,slots,extras),direct,extras,count,id,p,m,X.position(h,I.table(b,h,slots,extras),extras,id)),
           +within: {Nat.is_lt(X.position(h,I.table(b,h,slots,extras),extras,id),S.rows(I.table(b,h,slots,extras))) == True{} : Bool},
           +here: {X.position(h,slots,extras,id) == j : Nat}) ->
  Ran(query,nodes,slots,direct,extras,count,id,p,m,made(h,nodes,I.table(b,h,slots,extras),direct,extras,count,id)):
  match b:
    case True{}:
      larger(query,nodes,slots,direct,extras,count,id,p,m,j,w,depth,h,hash,neg,few,some,small,cells,same,fit,reply,inside,free,pos,size,grow,again,within)
    case False{}:
      %valued(h,nodes,slots,direct,extras,count,id,p,few,some) : Ran(query,nodes,slots,direct,extras,count,id,p,m,_)
      %Equal.sym(Nat,X.position(h,slots,extras,id),j,here) : Ran(query,nodes,slots,direct,extras,count,id,p,m,V.stored(nodes,slots,direct,extras,count,id,p,_))
      keeps(query,nodes,slots,direct,extras,count,id,p,m,j,negative(id,neg),filled(S.rows(slots),small,pos),reply,inside,
        %here : Q.Reply(query,nodes,slots,direct,extras,count,id,p,m,_) again,free,load(S.rows(slots),count,False{},small,some,same))

# The slot that the first search finds names the row, or it is free.
def finds(e: Nat, +query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +j: Nat, +w: Nat, +depth: Y.Depth(w), +h: X.Hash, +hash: T.Hashed(h), +neg: {Z.high(63n,id) == True{} : Bool}, +few: P.Few(S.rows(extras)), +some: P.Few(count), +small: P.Few(S.rows(slots)), +cells: {S.single_rows(slots) == True{} : Bool}, +fit: I.Fit(X.crowded(slots,count),slots,extras),
          reply: Q.Reply(query,nodes,slots,direct,extras,count,id,p,m,j), +inside: {Nat.is_lt(j,S.rows(slots)) == True{} : Bool}, +entry: {B.get(slots,j) == e : Nat}, +low: {Z.high(31n,B.get(slots,j)) == False{} : Bool},
          +pos: {Nat.is_lt(0n,S.rows(slots)) == True{} : Bool}, +size: {Bool.not(Nat.is_eq(S.rows(slots),0n)) == True{} : Bool},
          +grow: {X.capacity(S.rows(slots)) == Z.twice(S.rows(slots)) : Nat}, again: Q.Reply(query,nodes,I.table(X.crowded(slots,count),h,slots,extras),direct,extras,count,id,p,m,X.position(h,I.table(X.crowded(slots,count),h,slots,extras),extras,id)), +within: {Nat.is_lt(X.position(h,I.table(X.crowded(slots,count),h,slots,extras),extras,id),S.rows(I.table(X.crowded(slots,count),h,slots,extras))) == True{} : Bool}, +here: {X.position(h,slots,extras,id) == j : Nat}) ->
  Ran(query,nodes,slots,direct,extras,count,id,p,m,X.answer(e,S.rows(extras),X.record(nodes,slots,direct,extras,count),X.hashed(h,nodes,slots,direct,extras,count,id))):
  match e:
    case 0n:
      enters(X.crowded(slots,count),query,nodes,slots,direct,extras,count,id,p,m,j,w,depth,h,hash,neg,few,some,small,cells,{==},fit,reply,inside,
        %Equal.sym(Nat,B.get(slots,j),0n,entry) : {Nat.is_eq(_,0n) == True{} : Bool} {==},pos,size,grow,again,within,here)
    case 1n+ +r:
      +fs = N.fields(nodes,slots,direct,extras,count,p)
      +fit32 : {Z.high(31n,r) == False{} : Bool} = lower(r,%entry : {Z.high(31n,_) == False{} : Bool} low)
      %R.named(r,fit32) : Ran(query,nodes,slots,direct,extras,count,id,p,m,R.answer(_,fs))
      %entry : Ran(query,nodes,slots,direct,extras,count,id,p,m,R.answer(Bits.extend(31n,32n,S.difference(32n,_,1n)),fs))
      K.reached(L.ask(N.code(),query),Q.used_route(L.replied(id,p,fs,slots,j)),N.start(nodes,slots,direct,extras,count,id,p),m,8288n,R.answer(R.row_of(slots,j),fs),
        Q.used(query,nodes,slots,direct,extras,count,id,p,m,j,negative(id,neg),filled(S.rows(slots),small,pos),reply,R.reversed(Nat.cmp(j,S.rows(slots)),inside),inside,
          %Equal.sym(Nat,B.get(slots,j),1n+r,entry) : {Nat.is_eq(_,0n) == False{} : Bool} {==}))
