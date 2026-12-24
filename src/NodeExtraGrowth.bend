import Base
import ./Bits.bend as B
import ./Edges.bend as Edge
import ./Enlarge.bend as E
import ./Laps.bend as Laps
import ./NodeExtraChunk.bend as C
import ./NodeExtraDirect.bend as D
import ./NodeExtraLoops.bend as L
import ./NodeExtraMachine.bend as N
import ./NodeExtras.bend as X
import ./NodeExtraSteps.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Trek.bend as K
import ./TypeSyncResult.bend as Y
import ./Wasm.bend as W

# What the checks of a visit ask about the n entries of the index and the
# number x of entries that it adds.
def Published(+n: Nat, +p: Nat, +l: Nat, +x: Nat, +r: Nat) -> Bool:
  Bool.and(Bool.and(Bool.and(Nat.is_eq(n,n),Nat.is_eq(l,p)),Bool.and(Nat.is_eq(p,Nat.mul(x,4n)),Bool.and(Nat.is_eq(n,n),Nat.is_eq(n,n)))),
    Bool.and(Nat.is_eq(n,n),Nat.is_eq(l,Nat.mul(r,4n))))

def Last(+n: Nat, +x: Nat) -> Type:
  {Cmp.is_le(Z.order(Z.high(63n,x),False{},x,1024n)) == True{} : Bool} & {W.greater(x,1024n) == False{} : Bool} & {Nat.is_le(x,8288n) == True{} : Bool} &
  {Z.high(32n,S.sum(64n,n,B.low(32n,x))) == False{} : Bool} & {Nat.is_le(Nat.mul(x,4n),4096n) == True{} : Bool} &
  {Published(n,S.multiply(64n,B.low(32n,x),4n),B.low(32n,S.multiply(64n,B.low(32n,x),4n)),x,S.rows(S.repeated_rows(x,[0n]))) == True{} : Bool} &
  {Nat.is_eq(B.low(32n,S.sum(64n,n,B.low(32n,x))),Nat.add(n,S.rows(S.repeated_rows(x,[0n])))) == True{} : Bool}

def same(+n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  %Equal.sym(Cmp,Nat.cmp(n,n),EQ{},Edge.same(n)) : {Cmp.is_eq(_) == True{} : Bool}
  {==}

def alike(+a: Bool, +b: Bool, one: {a == True{} : Bool}, two: {b == True{} : Bool}) -> {Bool.and(Bool.and(Bool.and(a,b),Bool.and(b,Bool.and(a,a))),Bool.and(a,b)) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},one) : {Bool.and(Bool.and(Bool.and(_,b),Bool.and(b,Bool.and(_,_))),Bool.and(_,b)) == True{} : Bool}
  %Equal.sym(Bool,b,True{},two) : {Bool.and(Bool.and(Bool.and(True{},_),Bool.and(_,True{})),Bool.and(True{},_)) == True{} : Bool}
  {==}

def published(+n: Nat, +x: Nat, +t: Nat, +narrow: {Z.high(32n,x) == False{} : Bool}, +fours: {Nat.mul(x,4n) == t : Nat}, +small: {Z.high(32n,t) == False{} : Bool}) ->
  {Published(n,S.multiply(64n,B.low(32n,x),4n),B.low(32n,S.multiply(64n,B.low(32n,x),4n)),x,S.rows(S.repeated_rows(x,[0n]))) == True{} : Bool}:
  %Equal.sym(Nat,B.low(32n,x),x,E.bits(32n,x,narrow)) :
    {Published(n,S.multiply(64n,_,4n),B.low(32n,S.multiply(64n,_,4n)),x,S.rows(S.repeated_rows(x,[0n]))) == True{} : Bool}
  +less : {Z.high(32n,Nat.mul(x,4n)) == False{} : Bool} = %Equal.sym(Nat,Nat.mul(x,4n),t,fours) : {Z.high(32n,_) == False{} : Bool} small
  %Equal.sym(Nat,S.multiply(64n,x,4n),Nat.mul(x,4n),C.scaled(64n,x,E.above(32n,32n,Nat.mul(x,4n),less))) :
    {Published(n,_,B.low(32n,_),x,S.rows(S.repeated_rows(x,[0n]))) == True{} : Bool}
  %Equal.sym(Nat,S.rows(S.repeated_rows(x,[0n])),x,C.rows(x,[0n])) : {Published(n,Nat.mul(x,4n),B.low(32n,Nat.mul(x,4n)),x,_) == True{} : Bool}
  %Equal.sym(Nat,Nat.mul(x,4n),t,fours) : {Bool.and(Bool.and(Bool.and(Nat.is_eq(n,n),Nat.is_eq(B.low(32n,_),_)),Bool.and(Nat.is_eq(_,_),Bool.and(Nat.is_eq(n,n),Nat.is_eq(n,n)))),
    Bool.and(Nat.is_eq(n,n),Nat.is_eq(B.low(32n,_),_))) == True{} : Bool}
  %Equal.sym(Nat,B.low(32n,t),t,E.bits(32n,t,small)) : {Bool.and(Bool.and(Bool.and(Nat.is_eq(n,n),Nat.is_eq(_,t)),Bool.and(Nat.is_eq(t,t),Bool.and(Nat.is_eq(n,n),Nat.is_eq(n,n)))),
    Bool.and(Nat.is_eq(n,n),Nat.is_eq(_,t))) == True{} : Bool}
  alike(Nat.is_eq(n,n),Nat.is_eq(t,t),same(n),same(t))

def summed(+n: Nat, +x: Nat, +narrow: {Z.high(32n,x) == False{} : Bool}, +half: {Z.high(32n,Nat.add(n,x)) == False{} : Bool}) -> {S.sum(64n,n,B.low(32n,x)) == Nat.add(n,x) : Nat}:
  %Equal.sym(Nat,B.low(32n,x),x,E.bits(32n,x,narrow)) : {S.sum(64n,n,_) == Nat.add(n,x) : Nat}
  C.total(64n,n,x,E.above(32n,32n,Nat.add(n,x),half))

def counted(+n: Nat, +x: Nat, +y: Nat, +r: Nat, +z: Nat, sum: {S.sum(64n,n,y) == z : Nat}, rows: {Nat.add(n,r) == z : Nat}, +half: {Z.high(32n,z) == False{} : Bool}) ->
  {Nat.is_eq(B.low(32n,S.sum(64n,n,y)),Nat.add(n,r)) == True{} : Bool}:
  %Equal.sym(Nat,S.sum(64n,n,y),z,sum) : {Nat.is_eq(B.low(32n,_),Nat.add(n,r)) == True{} : Bool}
  %Equal.sym(Nat,Nat.add(n,r),z,rows) : {Nat.is_eq(B.low(32n,z),_) == True{} : Bool}
  %Equal.sym(Nat,B.low(32n,z),z,E.bits(32n,z,half)) : {Nat.is_eq(_,z) == True{} : Bool}
  same(z)

def last(+n: Nat, +x: Nat, +small: {Nat.is_le(x,1024n) == True{} : Bool}, +half: {Z.high(32n,Nat.add(n,x)) == False{} : Bool}) -> Last(n,x):
  +fifth : {Nat.is_le(Nat.mul(x,4n),4096n) == True{} : Bool} = C.within(x,1024n,small)
  +narrow : {Z.high(32n,x) == False{} : Bool} = Y.shrunk(32n,x,1025n,C.strict(x,1024n,small),{==})
  +rows : {Nat.add(n,S.rows(S.repeated_rows(x,[0n]))) == Nat.add(n,x) : Nat} =
    %Equal.sym(Nat,S.rows(S.repeated_rows(x,[0n])),x,C.rows(x,[0n])) : {Nat.add(n,_) == Nat.add(n,x) : Nat} {==}
  (C.signed(63n,x,1024n,True{},E.above(31n,32n,x,narrow),small),(C.capped(x,1024n,small),(C.wide(x,1024n,7264n,small),
    (%Equal.sym(Nat,S.sum(64n,n,B.low(32n,x)),Nat.add(n,x),summed(n,x,narrow,half)) : {Z.high(32n,_) == False{} : Bool} half,
      (fifth,(published(n,x,Nat.mul(x,4n),narrow,{==},Y.shrunk(32n,Nat.mul(x,4n),4097n,C.strict(Nat.mul(x,4n),4096n,fifth),{==})),
        counted(n,x,B.low(32n,x),S.rows(S.repeated_rows(x,[0n])),Nat.add(n,x),summed(n,x,narrow,half),rows,half)))))))

# One visit of the loop. The table of the index is the only part of the
# state that changes.
def before(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place) -> W.Flow:
  W.Run{L.scope(size,id,p,N.fields(nodes,slots,first,extras,count,p)),W.EmptyStack{},L.state(N.fields(nodes,slots,direct,extras,count,p))}

def visit(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat) -> W.Lap:
  W.note_lap(Laps.visit(~W.note_inner,L.enlarge(),before(nodes,slots,first,direct,extras,count,id,size,p),m,8288n))

def Next(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat, +x: Nat) -> Type:
  Laps.Goes(visit(nodes,slots,first,direct,extras,count,id,size,p,m),Nil{},L.scope(size,id,p,N.fields(nodes,slots,first,extras,count,p)),
    before(nodes,slots,first,S.join_rows(direct,S.repeated_rows(x,[0n])),extras,count,id,size,p))

def last_route() -> K.Route:
  K.Turn{5n,False{},K.Turn{5n,True{},K.Turn{6n,False{},K.Turn{0n,True{},K.Turn{1n,False{},K.Turn{6n,True{},K.Turn{0n,True{},K.Turn{0n,True{},K.Ahead{}}}}}}}}}

def finished(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat,
             +more: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,S.rows(direct)),Z.high(63n,size),S.rows(direct),size))) == False{} : Bool}, facts: Last(S.rows(direct),S.difference(64n,size,S.rows(direct)))) ->
  Next(nodes,slots,first,direct,extras,count,id,size,p,m,S.difference(64n,size,S.rows(direct))):
  (a,b,c,d,e,f,g) = facts
  Laps.onto(~W.note_inner,L.enlarge(),last_route(),before(nodes,slots,first,direct,extras,count,id,size,p),m,8288n,Nil{},L.scope(size,id,p,N.fields(nodes,slots,first,extras,count,p)),
    before(nodes,slots,first,S.join_rows(direct,S.repeated_rows(S.difference(64n,size,S.rows(direct)),[0n])),extras,count,id,size,p),
    (more,(a,(b,(c,(d,(e,(f,(g,{==})))))))))

def full_route() -> K.Route:
  K.Turn{5n,False{},K.Turn{5n,False{},K.Turn{9n,False{},K.Turn{7n,True{},K.Turn{0n,True{},K.Ahead{}}}}}}

def filled(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat,
           +more: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,S.rows(direct)),Z.high(63n,size),S.rows(direct),size))) == False{} : Bool},
           +long: {Cmp.is_le(Z.order(Z.high(63n,S.difference(64n,size,S.rows(direct))),False{},S.difference(64n,size,S.rows(direct)),1024n)) == False{} : Bool},
           +fits: {Z.high(32n,S.sum(64n,S.rows(direct),1024n)) == False{} : Bool},
           +sum: {Nat.is_eq(B.low(32n,S.sum(64n,S.rows(direct),1024n)),Nat.add(S.rows(direct),1024n)) == True{} : Bool}) ->
  Next(nodes,slots,first,direct,extras,count,id,size,p,m,1024n):
  +n = S.rows(direct)
  Laps.onto(~W.note_inner,L.enlarge(),full_route(),before(nodes,slots,first,direct,extras,count,id,size,p),m,8288n,Nil{},L.scope(size,id,p,N.fields(nodes,slots,first,extras,count,p)),
    before(nodes,slots,first,S.join_rows(direct,S.repeated_rows(1024n,[0n])),extras,count,id,size,p),
    (more,(long,(fits,(alike(Nat.is_eq(n,n),True{},same(n),{==}),(sum,{==}))))))

def behind(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place) -> W.Flow:
  W.Jump{0n,W.SetAt{18n,W.Header{N.head(p,2n),W.Rows{N.data(p,2n),4n,W.Growable{28n,N.number_columns()},direct}},L.scope(size,id,p,N.fields(nodes,slots,first,extras,count,p))},
    L.state(N.fields(nodes,slots,direct,extras,count,p))}

def done(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat,
         +none: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,S.rows(direct)),Z.high(63n,size),S.rows(direct),size))) == True{} : Bool}) ->
  {visit(nodes,slots,first,direct,extras,count,id,size,p,m) == W.Off{behind(nodes,slots,first,direct,extras,count,id,size,p)} : W.Lap}:
  Laps.out(~W.note_inner,L.enlarge(),K.Turn{5n,True{},K.Ahead{}},before(nodes,slots,first,direct,extras,count,id,size,p),m,8288n,behind(nodes,slots,first,direct,extras,count,id,size,p),(none,{==}))

# All visits. The number of visits left is at least the number of entries
# that are missing, because every visit adds one or more.
def laps(k: Nat, l: W.Lap, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat) -> W.Flow:
  W.note_laps(~W.note_inner,k,l,L.enlarge(),Nil{},L.scope(size,id,p,N.fields(nodes,slots,first,extras,count,p)),m,8288n)

def Enlarged(k: Nat, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat, +x: Nat) -> Type:
  {laps(k,visit(nodes,slots,first,direct,extras,count,id,size,p,m),nodes,slots,first,extras,count,id,size,p,m) ==
   behind(nodes,slots,first,S.join_rows(direct,X.zeros(x)),extras,count,id,size,p) : W.Flow}

def rest(+k: Nat, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat, +c: Nat, +r: Nat,
         ok: Next(nodes,slots,first,direct,extras,count,id,size,p,m,c), ih: Enlarged(k,nodes,slots,first,S.join_rows(direct,S.repeated_rows(c,[0n])),extras,count,id,size,p,m,r)) ->
  Enlarged(1n+k,nodes,slots,first,direct,extras,count,id,size,p,m,Nat.add(c,r)):
  +scope = L.scope(size,id,p,N.fields(nodes,slots,first,extras,count,p))
  +next = S.join_rows(direct,S.repeated_rows(c,[0n]))
  %Equal.sym(W.Flow,laps(1n+k,visit(nodes,slots,first,direct,extras,count,id,size,p,m),nodes,slots,first,extras,count,id,size,p,m),
      laps(k,visit(nodes,slots,first,next,extras,count,id,size,p,m),nodes,slots,first,extras,count,id,size,p,m),
      Laps.again(~W.note_inner,visit(nodes,slots,first,direct,extras,count,id,size,p,m),k,L.enlarge(),Nil{},scope,m,8288n,before(nodes,slots,first,next,extras,count,id,size,p),ok)) :
    {_ == behind(nodes,slots,first,S.join_rows(direct,X.zeros(Nat.add(c,r))),extras,count,id,size,p) : W.Flow}
  %C.grown(direct,c,r) : {laps(k,visit(nodes,slots,first,next,extras,count,id,size,p,m),nodes,slots,first,extras,count,id,size,p,m) == behind(nodes,slots,first,_,extras,count,id,size,p) : W.Flow}
  ih

def low(+size: Nat, half: D.Half(size)) -> {Z.high(32n,size) == False{} : Bool}:
  E.next(31n,size,half)

def bounded(+n: Nat, +x: Nat, +size: Nat, sum: {Nat.add(n,x) == size : Nat}, +half: D.Half(size)) -> {Z.high(32n,1n+Nat.add(n,x)) == False{} : Bool}:
  %Equal.sym(Nat,Nat.add(n,x),size,sum) : {Z.high(32n,1n+_) == False{} : Bool}
  P.successor(31n,size,half)

def length(+n: Nat, +x: Nat, +size: Nat, sum: {Nat.add(n,x) == size : Nat}, +half: D.Half(size)) -> {Z.high(32n,n) == False{} : Bool}:
  Y.shrunk(32n,n,1n+Nat.add(n,x),C.front(n,x),bounded(n,x,size,sum,half))

def rest_low(+n: Nat, +x: Nat, +size: Nat, sum: {Nat.add(n,x) == size : Nat}, +half: D.Half(size)) -> {Z.high(32n,x) == False{} : Bool}:
  Y.shrunk(32n,x,1n+Nat.add(n,x),C.behind(n,x),bounded(n,x,size,sum,half))

def gap(+n: Nat, +x: Nat, +size: Nat, sum: {Nat.add(n,x) == size : Nat}) -> {S.difference(64n,size,n) == x : Nat}:
  %sum : {S.difference(64n,_,n) == x : Nat}
  C.missing(n,x)

def unfinished(+n: Nat, +j: Nat, +size: Nat, +sum: {Nat.add(n,1n+j) == size : Nat}, +half: D.Half(size)) -> {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,n),Z.high(63n,size),n,size))) == False{} : Bool}:
  C.unsigned(63n,n,size,True{},E.above(31n,32n,n,length(n,1n+j,size,sum,half)),E.above(31n,32n,size,low(size,half)),%sum : {Nat.is_lt(n,_) == True{} : Bool} C.ahead(n,j))

def small(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat, +j: Nat,
          +sum: {Nat.add(S.rows(direct),1n+j) == size : Nat}, +half: D.Half(size), +short: {Nat.is_le(1n+j,1024n) == True{} : Bool}) ->
  Next(nodes,slots,first,direct,extras,count,id,size,p,m,1n+j):
  +n = S.rows(direct)
  +x : Nat = 1n+j
  +here : {S.difference(64n,size,n) == x : Nat} = gap(n,x,size,sum)
  %here : Next(nodes,slots,first,direct,extras,count,id,size,p,m,_)
  finished(nodes,slots,first,direct,extras,count,id,size,p,m,unfinished(n,j,size,sum,half),
    %Equal.sym(Nat,S.difference(64n,size,n),x,here) : Last(n,_)
    last(n,x,short,%Equal.sym(Nat,Nat.add(n,x),size,sum) : {Z.high(32n,_) == False{} : Bool} low(size,half)))

def full(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat, +j: Nat, +r: Nat,
         +sum: {Nat.add(S.rows(direct),1n+j) == size : Nat}, +half: D.Half(size), +long: {Nat.is_le(1n+j,1024n) == False{} : Bool}, +parts: {Nat.add(Nat.add(S.rows(direct),1024n),r) == size : Nat}) ->
  Next(nodes,slots,first,direct,extras,count,id,size,p,m,1024n):
  +n = S.rows(direct)
  +x : Nat = 1n+j
  +fits : {Z.high(32n,Nat.add(n,1024n)) == False{} : Bool} = length(Nat.add(n,1024n),r,size,parts,half)
  +sums : {S.sum(64n,n,1024n) == Nat.add(n,1024n) : Nat} = C.total(64n,n,1024n,E.above(32n,32n,Nat.add(n,1024n),fits))
  filled(nodes,slots,first,direct,extras,count,id,size,p,m,unfinished(n,j,size,sum,half),
    %Equal.sym(Nat,S.difference(64n,size,n),x,gap(n,x,size,sum)) : {Cmp.is_le(Z.order(Z.high(63n,_),False{},_,1024n)) == False{} : Bool}
    C.signed(63n,x,1024n,False{},E.above(31n,32n,x,rest_low(n,x,size,sum,half)),long),
    %Equal.sym(Nat,S.sum(64n,n,1024n),Nat.add(n,1024n),sums) : {Z.high(32n,_) == False{} : Bool} fits,
    counted(n,1024n,1024n,1024n,Nat.add(n,1024n),sums,{==},fits))

def ended(+k: Nat, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat,
          +sum: {Nat.add(S.rows(direct),0n) == size : Nat}, +half: D.Half(size)) -> Enlarged(k,nodes,slots,first,direct,extras,count,id,size,p,m,0n):
  +n = S.rows(direct)
  +equal : {n == size : Nat} = %C.right_zero(n) : {_ == size : Nat} sum
  +low : {Z.high(63n,size) == False{} : Bool} = E.above(31n,32n,size,low(size,half))
  +goal = behind(nodes,slots,first,direct,extras,count,id,size,p)
  %Equal.sym(List<&2,List<&2,Nat>>,S.join_rows(direct,Nil{}),direct,C.whole(direct)) :
    {laps(k,visit(nodes,slots,first,direct,extras,count,id,size,p,m),nodes,slots,first,extras,count,id,size,p,m) == behind(nodes,slots,first,_,extras,count,id,size,p) : W.Flow}
  Laps.off(~W.note_inner,visit(nodes,slots,first,direct,extras,count,id,size,p,m),k,L.enlarge(),Nil{},L.scope(size,id,p,N.fields(nodes,slots,first,extras,count,p)),m,8288n,goal,
    done(nodes,slots,first,direct,extras,count,id,size,p,m,
      %Equal.sym(Nat,n,size,equal) : {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,_),Z.high(63n,size),_,size))) == True{} : Bool}
      C.unsigned(63n,size,size,False{},low,low,C.never(size))))

def Claim(+k: Nat, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat) -> Type:
  @+d: List<&2,List<&2,Nat>> -> @+x: Nat -> {Nat.add(S.rows(d),x) == size : Nat} -> {Nat.is_le(x,k) == True{} : Bool} -> Enlarged(k,nodes,slots,first,d,extras,count,id,size,p,m,x)

def chosen(b: Bool, +k: Nat, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat, +j: Nat,
           +sum: {Nat.add(S.rows(direct),1n+j) == size : Nat}, +half: D.Half(size), +room: {Nat.is_le(1n+j,1n+k) == True{} : Bool}, +same: {Nat.is_le(1n+j,1024n) == b : Bool}, ih: Claim(k,nodes,slots,first,extras,count,id,size,p,m)) ->
  Enlarged(1n+k,nodes,slots,first,direct,extras,count,id,size,p,m,1n+j):
  match b:
    case True{}:
      +x : Nat = 1n+j
      +all : {Nat.add(x,0n) == x : Nat} = C.right_zero(x)
      %all : Enlarged(1n+k,nodes,slots,first,direct,extras,count,id,size,p,m,_)
      rest(k,nodes,slots,first,direct,extras,count,id,size,p,m,x,0n,small(nodes,slots,first,direct,extras,count,id,size,p,m,j,sum,half,same),
        ih(S.join_rows(direct,S.repeated_rows(x,[0n])),0n,C.moved(direct,x,0n,size,%Equal.sym(Nat,Nat.add(x,0n),x,all) : {Nat.add(S.rows(direct),_) == size : Nat} sum),C.least(k)))
    case False{}:
      +x : Nat = 1n+j
      +r = Nat.sub(x,1024n)
      +parts : {Nat.add(1024n,r) == x : Nat} = C.split(1024n,x,C.beyond(1024n,x,same))
      +sums : {Nat.add(S.rows(direct),Nat.add(1024n,r)) == size : Nat} = %Equal.sym(Nat,Nat.add(1024n,r),x,parts) : {Nat.add(S.rows(direct),_) == size : Nat} sum
      %parts : Enlarged(1n+k,nodes,slots,first,direct,extras,count,id,size,p,m,_)
      rest(k,nodes,slots,first,direct,extras,count,id,size,p,m,1024n,r,
        full(nodes,slots,first,direct,extras,count,id,size,p,m,j,r,sum,half,same,%Equal.sym(Nat,Nat.add(Nat.add(S.rows(direct),1024n),r),Nat.add(S.rows(direct),Nat.add(1024n,r)),C.grouped(S.rows(direct),1024n,r)) : {_ == size : Nat} sums),
        ih(S.join_rows(direct,S.repeated_rows(1024n,[0n])),r,C.moved(direct,1024n,r,size,sums),
          C.dropped(1023n,r,k,%Equal.sym(Nat,Nat.add(1024n,r),x,parts) : {Nat.is_le(_,1n+k) == True{} : Bool} room)))

def enlarges(k: Nat, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat, x: Nat,
             +sum: {Nat.add(S.rows(direct),x) == size : Nat}, +half: D.Half(size), +room: {Nat.is_le(x,k) == True{} : Bool}) -> Enlarged(k,nodes,slots,first,direct,extras,count,id,size,p,m,x):
  match k x:
    case +k 0n: ended(k,nodes,slots,first,direct,extras,count,id,size,p,m,sum,half)
    case 0n 1n+j: Empty.absurd(Enlarged(0n,nodes,slots,first,direct,extras,count,id,size,p,m,1n+j),E.conflict(room))
    case 1n+ +k 1n+ +j:
      chosen(Nat.is_le(1n+j,1024n),k,nodes,slots,first,direct,extras,count,id,size,p,m,j,sum,half,room,{==},
        +d => +y => s => r => enlarges(k,nodes,slots,first,d,extras,count,id,size,p,m,y,s,half,r))
