import Base
import ./Enlarge.bend as E
import ./Laps.bend as Laps
import ./NodeExtraChunk.bend as C
import ./NodeExtraClear.bend as A
import ./NodeExtraGrowth.bend as G
import ./NodeExtraLoops.bend as L
import ./NodeExtraMachine.bend as N
import ./NodeExtras.bend as X
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Trek.bend as K
import ./TypeSyncResult.bend as Y
import ./Wasm.bend as W

# The second loop of a rebuild. It adds one empty slot at a time.
def before(+z: Nat, +h: Nat, +o: A.Site, +g: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Run{A.scope(W.Long{z},W.Long{h},o),W.EmptyStack{},L.working(A.fields(o,g))}

def at(o: A.Site) -> N.Place:
  match o:
    case A.Site{nodes,slots,direct,extras,count,id,p}: p

def behind(+z: Nat, +h: Nat, +o: A.Site, +g: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Jump{0n,W.SetAt{16n,W.Header{N.head(at(o),1n),L.slot_rows(at(o),g)},A.scope(W.Long{z},W.Long{h},o)},L.working(A.fields(o,g))}

def visit(+z: Nat, +h: Nat, +o: A.Site, +g: List<&2,List<&2,Nat>>, +m: Nat) -> W.Lap:
  W.note_lap(Laps.visit(~W.note_inner,L.widen(),before(z,h,o,g),m,8288n))

def laps(+k: Nat, +l: W.Lap, +z: Nat, +h: Nat, +o: A.Site, +m: Nat) -> W.Flow:
  W.note_laps(~W.note_inner,k,l,L.widen(),Nil{},A.scope(W.Long{z},W.Long{h},o),m,8288n)

def pushes(+z: Nat, +h: Nat, o: A.Site, +g: List<&2,List<&2,Nat>>, +m: Nat,
           +more: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,S.rows(g)),Z.high(63n,z),S.rows(g),z))) == False{} : Bool}) ->
  Laps.Goes(visit(z,h,o,g,m),Nil{},A.scope(W.Long{z},W.Long{h},o),before(z,h,o,S.extend_cells(g,[S.Scalar{0n}]))):
  match o:
    case A.Site{+nodes,+slots,+direct,+extras,+count,+id,+p}:
      +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
      +n = S.rows(g)
      Laps.onto(~W.note_inner,L.widen(),K.Turn{5n,False{},K.Turn{13n,True{},K.Turn{0n,True{},K.Ahead{}}}},before(z,h,o,g),m,8288n,Nil{},A.scope(W.Long{z},W.Long{h},o),
        before(z,h,o,S.extend_cells(g,[S.Scalar{0n}])),(more,(G.alike(Nat.is_eq(n,n),True{},G.same(n),{==}),(G.same(n),{==}))))

def leaves(+z: Nat, +h: Nat, o: A.Site, +g: List<&2,List<&2,Nat>>, +m: Nat,
           +none: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,S.rows(g)),Z.high(63n,z),S.rows(g),z))) == True{} : Bool}) ->
  {visit(z,h,o,g,m) == W.Off{behind(z,h,o,g)} : W.Lap}:
  match o:
    case A.Site{+nodes,+slots,+direct,+extras,+count,+id,+p}:
      +o : A.Site = A.Site{nodes,slots,direct,extras,count,id,p}
      Laps.out(~W.note_inner,L.widen(),K.Turn{5n,True{},K.Ahead{}},before(z,h,o,g),m,8288n,behind(z,h,o,g),(none,{==}))

def pushed(g: List<&2,List<&2,Nat>>) -> {S.extend_cells(g,[S.Scalar{0n}]) == S.join_rows(g,S.repeated_rows(1n,[0n])) : List<&2,List<&2,Nat>>}:
  match g:
    case Nil{}: {==}
    case +h <> +t:
      %Equal.sym(List<&2,List<&2,Nat>>,S.extend_cells(t,[S.Scalar{0n}]),S.join_rows(t,S.repeated_rows(1n,[0n])),pushed(t)) : {h <> _ == h <> S.join_rows(t,S.repeated_rows(1n,[0n])) : List<&2,List<&2,Nat>>}
      {==}

def Widened(+k: Nat, +z: Nat, +h: Nat, +o: A.Site, +m: Nat, +g: List<&2,List<&2,Nat>>, +x: Nat) -> Type:
  {laps(k,visit(z,h,o,g,m),z,h,o,m) == behind(z,h,o,S.join_rows(g,X.zeros(x))) : W.Flow}

def ended(+k: Nat, +z: Nat, +h: Nat, +o: A.Site, +m: Nat, +g: List<&2,List<&2,Nat>>, +low: {Z.high(63n,z) == False{} : Bool}, +sum: {Nat.add(S.rows(g),0n) == z : Nat}) -> Widened(k,z,h,o,m,g,0n):
  +same : {S.rows(g) == z : Nat} = %C.right_zero(S.rows(g)) : {_ == z : Nat} sum
  %Equal.sym(List<&2,List<&2,Nat>>,S.join_rows(g,Nil{}),g,C.whole(g)) : {laps(k,visit(z,h,o,g,m),z,h,o,m) == behind(z,h,o,_) : W.Flow}
  Laps.off(~W.note_inner,visit(z,h,o,g,m),k,L.widen(),Nil{},A.scope(W.Long{z},W.Long{h},o),m,8288n,behind(z,h,o,g),
    leaves(z,h,o,g,m,%Equal.sym(Nat,S.rows(g),z,same) : {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,_),Z.high(63n,z),_,z))) == True{} : Bool}
      C.unsigned(63n,z,z,False{},low,low,C.never(z))))

def turn(+k: Nat, +z: Nat, +h: Nat, +o: A.Site, +m: Nat, +g: List<&2,List<&2,Nat>>, +x: Nat, +low: {Z.high(63n,z) == False{} : Bool}, +less: {Nat.is_lt(S.rows(g),z) == True{} : Bool},
         ih: Widened(k,z,h,o,m,S.join_rows(g,S.repeated_rows(1n,[0n])),x)) -> Widened(1n+k,z,h,o,m,g,1n+x):
  +new = S.join_rows(g,S.repeated_rows(1n,[0n]))
  ok : Laps.Goes(visit(z,h,o,g,m),Nil{},A.scope(W.Long{z},W.Long{h},o),before(z,h,o,new)) =
    %pushed(g) : Laps.Goes(visit(z,h,o,g,m),Nil{},A.scope(W.Long{z},W.Long{h},o),before(z,h,o,_))
    pushes(z,h,o,g,m,C.unsigned(63n,S.rows(g),z,True{},Y.shrunk(63n,S.rows(g),z,less,low),low,less))
  %C.grown(g,1n,x) : {laps(1n+k,visit(z,h,o,g,m),z,h,o,m) == behind(z,h,o,_) : W.Flow}
  Equal.trans(W.Flow,laps(1n+k,visit(z,h,o,g,m),z,h,o,m),laps(k,visit(z,h,o,new,m),z,h,o,m),behind(z,h,o,S.join_rows(new,X.zeros(x))),
    Laps.again(~W.note_inner,visit(z,h,o,g,m),k,L.widen(),Nil{},A.scope(W.Long{z},W.Long{h},o),m,8288n,before(z,h,o,new),ok),ih)

def widens(k: Nat, +z: Nat, +h: Nat, +o: A.Site, +m: Nat, +g: List<&2,List<&2,Nat>>, x: Nat, +low: {Z.high(63n,z) == False{} : Bool},
           +sum: {Nat.add(S.rows(g),x) == z : Nat}, +room: {Nat.is_le(x,k) == True{} : Bool}) -> Widened(k,z,h,o,m,g,x):
  match k x:
    case +k 0n: ended(k,z,h,o,m,g,low,sum)
    case 0n 1n+ +j: Empty.absurd(Widened(0n,z,h,o,m,g,1n+j),E.conflict(room))
    case 1n+ +k 1n+ +j:
      turn(k,z,h,o,m,g,j,low,%sum : {Nat.is_lt(S.rows(g),_) == True{} : Bool} C.ahead(S.rows(g),j),
        widens(k,z,h,o,m,S.join_rows(g,S.repeated_rows(1n,[0n])),j,low,C.moved(g,1n,j,z,sum),room))
