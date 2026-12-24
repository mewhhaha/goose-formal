import Base
import ./Bits.bend as B
import ./ClassInvariant.bend as O
import ./Complement.bend as C
import ./Bucket.bend as K
import ./Enlarge.bend as E
import ./IntervalTotal.bend as F
import ./Links.bend as L
import ./NodeExtraDirect.bend as D
import ./NodeExtraHashed.bend as H
import ./NodeExtraSearch.bend as Q
import ./NodeExtraSteps.bend as P
import ./NodeExtraTable.bend as N
import ./NodeExtras.bend as X
import ./ProbeResult.bend as A
import ./ProbeTable.bend as T
import ./Probing.bend as J
import ./Residue.bend as U
import ./RootKeys.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z

# A new row leaves the others as they are.
def extended(xs: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>, r: Nat, inside: {Nat.is_lt(r,S.rows(xs)) == True{} : Bool}) -> {T.get(S.extend_cells(xs,cells),r) == T.get(xs,r) : Nat}:
  match xs r:
    case Nil{} +i: Empty.absurd({T.get(S.extend_cells([],cells),i) == T.get([],i) : Nat},E.conflict(%D.never(i) : {_ == True{} : Bool} inside))
    case h <> t 0n: {==}
    case h <> t 1n+i: extended(t,cells,i,inside)

def newest(xs: List<&2,List<&2,Nat>>, +id: Nat) -> {T.get(X.added(xs,id),S.rows(xs)) == B.low(32n,id) : Nat}:
  match xs:
    case Nil{}: {==}
    case h <> t: newest(t,id)

def least(n: Nat) -> {Nat.is_le(0n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def bound(inside: Bool, +xs: List<&2,List<&2,Nat>>, +count: Nat, +i: Nat, +links: {S.references(xs,count) == True{} : Bool}, +same: {Nat.is_lt(i,S.rows(xs)) == inside : Bool}) -> {Nat.is_le(T.get(xs,i),count) == True{} : Bool}:
  match inside:
    case True{}:
      %D.before(T.get(xs,i),count) : {_ == True{} : Bool}
      L.smaller(T.get(xs,i),1n+count,Pair.snd({Z.high(31n,T.get(xs,i)) == False{} : Bool},Z.Below(T.get(xs,i),1n+count),T.reference(xs,count,i,H.truth(S.references(xs,count),links),F.strict(i,S.rows(xs),same))))
    case False{}:
      %Equal.sym(Nat,T.get(xs,i),0n,D.outside(xs,i,same)) : {Nat.is_le(_,count) == True{} : Bool}
      least(count)

# The same entry is still refused after a row is added.
def refused(e: Nat, +extras: List<&2,List<&2,Nat>>, +id: Nat, fits: {Nat.is_le(e,S.rows(extras)) == True{} : Bool}, miss: {J.accepts(e,extras,id) == False{} : Bool}) ->
  {J.accepts(e,X.added(extras,id),id) == False{} : Bool}:
  match e:
    case 0n: miss
    case 1n+ +r:
      %Equal.sym(Nat,T.get(X.added(extras,id),r),T.get(extras,r),extended(extras,X.fresh(id),r,%Equal.sym(Bool,Nat.is_lt(1n+r,1n+S.rows(extras)),Nat.is_le(1n+r,S.rows(extras)),D.before(1n+r,S.rows(extras))) : {_ == True{} : Bool} fits)) : {Nat.is_eq(B.extend(31n,32n,_),id) == False{} : Bool}
      miss

def missed(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat, +j: Nat, +i: Nat, +links: {S.references(slots,S.rows(extras)) == True{} : Bool}, +other: {Nat.is_eq(i,j) == False{} : Bool},
           +miss: {J.stop(J.Index{slots,extras,id},i) == False{} : Bool}) -> {J.stop(J.Index{X.put(slots,j,1n+S.rows(extras)),X.added(extras,id),id},i) == False{} : Bool}:
  %Equal.sym(Nat,T.get(X.put(slots,j,1n+S.rows(extras)),i),T.get(slots,i),N.kept(slots,j,i,1n+S.rows(extras),other)) : {J.accepts(_,X.added(extras,id),id) == False{} : Bool}
  refused(T.get(slots,i),extras,id,bound(Nat.is_lt(i,S.rows(slots)),slots,S.rows(extras),i,links,{==}),miss)

def accepted(+extras: List<&2,List<&2,Nat>>, +id: Nat, +fit: {G.fit(id) == True{} : Bool}) -> {J.accepts(1n+S.rows(extras),X.added(extras,id),id) == True{} : Bool}:
  %Equal.sym(Nat,T.get(X.added(extras,id),S.rows(extras)),B.low(32n,id),newest(extras,id)) : {Nat.is_eq(B.extend(31n,32n,_),id) == True{} : Bool}
  fit

def hit(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat, +j: Nat, +fit: {G.fit(id) == True{} : Bool}, +inside: {Nat.is_lt(j,S.rows(slots)) == True{} : Bool}) ->
  {J.stop(J.Index{X.put(slots,j,1n+S.rows(extras)),X.added(extras,id),id},j) == True{} : Bool}:
  %Equal.sym(Nat,T.get(X.put(slots,j,1n+S.rows(extras)),j),1n+S.rows(extras),N.written(slots,j,1n+S.rows(extras),F.strict(j,S.rows(slots),inside))) : {J.accepts(_,X.added(extras,id),id) == True{} : Bool}
  accepted(extras,id,fit)

def carried(+b: Bool, +n: Nat, +t: J.Table, +m: Nat, +i: Nat, +j: Nat, +stops: {J.stop(t,i) == b : Bool}, same: {X.scan(1n+n,t,m,i) == j : Nat}) -> {Bool.pick(Nat,b,i,X.scan(n,t,m,U.tick(m,i))) == j : Nat}:
  %N.found(b,n,t,m,i,stops) : {_ == j : Nat} same

def absurdity(+a: Bool, one: {a == True{} : Bool}, two: {a == False{} : Bool}) -> {True{} == False{} : Bool}:
  %one : {_ == False{} : Bool} two

def reflexive(a: Nat) -> {Nat.is_eq(a,a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+k: reflexive(k)

def equal(+a: Nat, +b: Nat, same: {a == b : Nat}) -> {Nat.is_eq(a,b) == True{} : Bool}:
  %same : {Nat.is_eq(a,_) == True{} : Bool}
  reflexive(a)

# The search for the id ends at the slot where its row was entered.
def step(at: Bool, stops: Bool, +k: Nat, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat, +m: Nat, +j: Nat, +i: Nat, +links: {S.references(slots,S.rows(extras)) == True{} : Bool},
         +new: {J.stop(J.Index{X.put(slots,j,1n+S.rows(extras)),X.added(extras,id),id},j) == True{} : Bool}, +here: {Nat.is_eq(i,j) == at : Bool}, +test: {J.stop(J.Index{slots,extras,id},i) == stops : Bool},
         rest: {Bool.pick(Nat,stops,i,X.scan(k,J.Index{slots,extras,id},m,U.tick(m,i))) == j : Nat},
         next: {X.scan(k,J.Index{slots,extras,id},m,U.tick(m,i)) == j : Nat} -> {X.scan(k,J.Index{X.put(slots,j,1n+S.rows(extras)),X.added(extras,id),id},m,U.tick(m,i)) == j : Nat}) ->
  {X.scan(1n+k,J.Index{X.put(slots,j,1n+S.rows(extras)),X.added(extras,id),id},m,i) == j : Nat}:
  match at stops:
    case True{} _:
      +t : J.Table = J.Index{X.put(slots,j,1n+S.rows(extras)),X.added(extras,id),id}
      %Equal.sym(Nat,X.scan(1n+k,t,m,i),i,N.found(True{},k,t,m,i,%Equal.sym(Nat,i,j,O.index(i,j,here)) : {J.stop(t,_) == True{} : Bool} new)) : {_ == j : Nat}
      O.index(i,j,here)
    case False{} True{}:
      Empty.absurd({X.scan(1n+k,J.Index{X.put(slots,j,1n+S.rows(extras)),X.added(extras,id),id},m,i) == j : Nat},E.conflict(Equal.sym(Bool,True{},False{},absurdity(Nat.is_eq(i,j),equal(i,j,rest),here))))
    case False{} False{}:
      +t : J.Table = J.Index{X.put(slots,j,1n+S.rows(extras)),X.added(extras,id),id}
      %Equal.sym(Nat,X.scan(1n+k,t,m,i),X.scan(k,t,m,U.tick(m,i)),N.found(False{},k,t,m,i,missed(slots,extras,id,j,i,links,here,test))) : {_ == j : Nat}
      next(rest)

def again(n: Nat, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat, +m: Nat, +j: Nat, +i: Nat, +links: {S.references(slots,S.rows(extras)) == True{} : Bool},
          +new: {J.stop(J.Index{X.put(slots,j,1n+S.rows(extras)),X.added(extras,id),id},j) == True{} : Bool}, same: {X.scan(n,J.Index{slots,extras,id},m,i) == j : Nat}) ->
  {X.scan(n,J.Index{X.put(slots,j,1n+S.rows(extras)),X.added(extras,id),id},m,i) == j : Nat}:
  match n:
    case 0n: same
    case 1n+ +k:
      step(Nat.is_eq(i,j),J.stop(J.Index{slots,extras,id},i),k,slots,extras,id,m,j,i,links,new,{==},{==},
        carried(J.stop(J.Index{slots,extras,id},i),k,J.Index{slots,extras,id},m,i,j,{==},same),
        rest => again(k,slots,extras,id,m,j,U.tick(m,i),links,new,rest))

def placed(+h: X.Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat, +j: Nat, +at: {X.position(h,slots,extras,id) == j : Nat}, +links: {S.references(slots,S.rows(extras)) == True{} : Bool},
           +fit: {G.fit(id) == True{} : Bool}, +inside: {Nat.is_lt(j,S.rows(slots)) == True{} : Bool}) -> {X.position(h,X.put(slots,j,1n+S.rows(extras)),X.added(extras,id),id) == j : Nat}:
  +t = X.put(slots,j,1n+S.rows(extras))
  %Equal.sym(Nat,S.rows(t),S.rows(slots),N.size(slots,j,1n+S.rows(extras))) : {X.scan(_,J.Index{t,X.added(extras,id),id},X.pred(_),X.home(h,id,X.pred(_))) == j : Nat}
  again(S.rows(slots),slots,extras,id,X.pred(S.rows(slots)),j,X.home(h,id,X.pred(S.rows(slots))),links,hit(slots,extras,id,j,fit,inside),at)

# The search stops at a slot that passes its test.
def halted(d: Nat, +t: J.Table, +m: Nat, +i: Nat, +j: Nat, path: J.First(d,t,m,i,j)) -> {J.stop(t,j) == True{} : Bool}:
  match d:
    case 0n:
      (inside,test,last) = path
      %last : {J.stop(t,_) == True{} : Bool}
      test
    case 1n+ +k:
      (inside,test,rest) = path
      halted(k,t,m,U.tick(m,i),j,rest)

def stopped(+w: Nat, +f: List<&2,Bool>, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, +m: Nat, +size: {S.rows(slots) == 1n+m : Nat}, +d: Nat, +j: Nat, room: Z.Below(d,1n+m),
            paths: J.First(d,J.Index{slots,extras,key},m,K.select(w,K.single(w,32n,f,key),m),j) & J.First(d,J.Index{slots,extras,key},m,K.select(w,K.single(w,32n,f,key),m),j)) ->
  {J.stop(J.Index{slots,extras,key},X.position(X.Hash{w,f},slots,extras,key)) == True{} : Bool}:
  (one,two) = paths
  %Equal.sym(Nat,X.position(X.Hash{w,f},slots,extras,key),j,Q.place(w,f,slots,extras,key,m,size,d,j,one,room)) : {J.stop(J.Index{slots,extras,key},_) == True{} : Bool}
  halted(d,J.Index{slots,extras,key},m,K.select(w,K.single(w,32n,f,key),m),j,two)

def answer(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, answer: A.Answer(slots,extras,key)) -> {J.stop(J.Index{slots,extras,key},X.position(X.Hash{64n,K.first()},slots,extras,key)) == True{} : Bool}:
  (+m,+size,+d,+j,room,small,path,read,again) = answer
  stopped(64n,K.first(),slots,extras,key,m,size,d,j,room,J.copy(d,J.Index{slots,extras,key},m,K.select(64n,K.single(64n,32n,K.first(),key),m),j,path))

def passes(+h: X.Hash, same: Q.Hashed(h), +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, ready: Q.Ready(slots,S.rows(extras))) -> {J.stop(J.Index{slots,extras,key},X.position(h,slots,extras,key)) == True{} : Bool}:
  %Equal.sym(X.Hash,h,X.Hash{64n,K.first()},same) : {J.stop(J.Index{slots,extras,key},X.position(_,slots,extras,key)) == True{} : Bool}
  answer(slots,extras,key,A.answer(slots,extras,key,T.shape(slots,S.rows(extras),
    %Equal.sym(Bool,S.ready(slots,S.rows(extras)),True{},ready) : {S.bit(_) == S.bit(True{}) : S.Value} {==})))
