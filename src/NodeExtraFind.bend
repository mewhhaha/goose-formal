import Base
import ./Bits.bend as B
import ./Bounds.bend as V
import ./Enlarge.bend as I
import ./Bucket.bend as H
import ./Links.bend as L
import ./IntervalTotal.bend as F
import ./NodeExtraClear.bend as A
import ./NodeExtraMachine.bend as N
import ./NodeExtraPath.bend as R
import ./NodeExtraProbe.bend as O
import ./NodeExtras.bend as X
import ./NodeExtraSearch.bend as Q
import ./NodeExtraSeek.bend as U
import ./NodeExtraSteps.bend as P
import ./ProbeResult.bend as D
import ./ProbeTable.bend as T
import ./Probing.bend as J
import ./Refine.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Complement.bend as C
import ./NodeExtraRebuild.bend as Y
import ./NodeExtraHashed.bend as G
import ./Wasm.bend as W

# The search inside the third loop ends at the slot that the source finds.

# The search for a row's key, as the program starts it.
def masked(+g: List<&2,List<&2,Nat>>) -> Nat:
  S.difference(64n,S.rows(g),1n)

def hunt(+site: A.Site, +g: List<&2,List<&2,Nat>>, +i: Nat, +key: Nat, +edit: W.Slot) -> U.Hunt:
  U.Hunt{site,g,i,key,masked(g),O.first(key,masked(g)),edit}

def before(r: Nat) -> {S.difference(64n,1n+r,1n) == r : Nat}:
  match r:
    case 0n: {==}
    case 1n+k: {==}

def capped(+g: List<&2,List<&2,Nat>>, +k: Nat, size: {S.rows(g) == 1n+Z.mask(k) : Nat}) -> {masked(g) == Z.mask(k) : Nat}:
  %Equal.sym(Nat,S.rows(g),1n+Z.mask(k),size) : {S.difference(64n,_,1n) == Z.mask(k) : Nat}
  before(Z.mask(k))

# The start of the search is the hash of the key.
def worded(+key: Nat, +m: Nat) -> {S.word(O.first(key,m)) == S.word(H.select(64n,H.single(64n,32n,H.first(),key),m)) : S.Value}:
  %D.initial(key,m) : {S.word(O.first(key,m)) == _ : S.Value}
  {==}

def numbered(+a: Nat, +b: Nat, same: {S.word(a) == S.word(b) : S.Value}) -> {a == b : Nat}:
  %same : {a == U.number(_) : Nat}
  {==}

def hashed(+key: Nat, +m: Nat) -> {O.first(key,m) == H.select(64n,H.single(64n,32n,H.first(),key),m) : Nat}:
  numbered(O.first(key,m),H.select(64n,H.single(64n,32n,H.first(),key),m),worded(key,m))

def begins(+g: List<&2,List<&2,Nat>>, +key: Nat, +k: Nat, +same: {masked(g) == Z.mask(k) : Nat}) -> {H.select(64n,H.single(64n,32n,H.first(),key),Z.mask(k)) == O.first(key,masked(g)) : Nat}:
  %Equal.sym(Nat,masked(g),Z.mask(k),same) : {H.select(64n,H.single(64n,32n,H.first(),key),Z.mask(k)) == O.first(key,_) : Nat}
  Equal.sym(Nat,O.first(key,Z.mask(k)),H.select(64n,H.single(64n,32n,H.first(),key),Z.mask(k)),hashed(key,Z.mask(k)))

def Finds(+n: Nat, +o: U.Hunt, +i: Nat, +m: Nat, +j: Nat) -> Type:
  U.Hunted(n,o,i,m,j)

def more(d: Nat, a: Nat, b: Nat, less: Z.Below(d,a), le: {Nat.is_le(a,b) == True{} : Bool}) -> Z.Below(d,b):
  match d a b:
    case +d 0n _: Empty.absurd(Z.Below(d,b),B.impossible(d,less))
    case _ 1n+a 0n: Empty.absurd(Z.Below(d,0n),I.conflict(le))
    case 0n 1n+a 1n+b: Unit{}
    case 1n+d 1n+a 1n+b: more(d,a,b,less,le)

# The number of visits left suffices, because each one reads another slot.
def walked(+w: Nat, +f: List<&2,Bool>, +n: Nat, +o: U.Hunt, +home: Nat, +m: Nat, +k: Nat, +d: Nat, +j: Nat,
           fine: U.Fine(o,k), +size: {S.rows(U.slots(o)) == 1n+Z.mask(k) : Nat}, +room: {Nat.is_le(S.rows(U.slots(o)),n) == True{} : Bool}, +limit: {Nat.is_lt(d,1n+Z.mask(k)) == True{} : Bool},
           +begin: {H.select(w,H.single(w,32n,f,U.key_of(o)),Z.mask(k)) == home : Nat},
           paths: J.First(d,J.Index{U.slots(o),U.rows(o),U.key_of(o)},Z.mask(k),H.select(w,H.single(w,32n,f,U.key_of(o)),Z.mask(k)),j) & J.First(d,J.Index{U.slots(o),U.rows(o),U.key_of(o)},Z.mask(k),H.select(w,H.single(w,32n,f,U.key_of(o)),Z.mask(k)),j)) ->
  U.Hunted(n,o,home,m,X.position(X.Hash{w,f},U.slots(o),U.rows(o),U.key_of(o))):
  (one,two) = paths
  %Equal.sym(Nat,X.position(X.Hash{w,f},U.slots(o),U.rows(o),U.key_of(o)),j,Q.place(w,f,U.slots(o),U.rows(o),U.key_of(o),Z.mask(k),size,d,j,one,F.strict(d,1n+Z.mask(k),limit))) : U.Hunted(n,o,home,m,_)
  %begin : U.Hunted(n,o,_,m,j)
  U.hunts(n,d,o,k,H.select(w,H.single(w,32n,f,U.key_of(o)),Z.mask(k)),m,j,fine,more(d,1n+Z.mask(k),n,F.strict(d,1n+Z.mask(k),limit),%size : {Nat.is_le(_,n) == True{} : Bool} room),two)

# What a table that can be searched gives.
def shaped(+w: Nat, +f: List<&2,Bool>, +n: Nat, +o: U.Hunt, +home: Nat, +m: Nat, +k: Nat, fine: U.Fine(o,k), +size: {S.rows(U.slots(o)) == 1n+Z.mask(k) : Nat}, +room: {Nat.is_le(S.rows(U.slots(o)),n) == True{} : Bool},
           +begin: {H.select(w,H.single(w,32n,f,U.key_of(o)),Z.mask(k)) == home : Nat},
           found: J.Found(Z.mask(k),J.Index{U.slots(o),U.rows(o),U.key_of(o)},Z.mask(k),H.select(w,H.single(w,32n,f,U.key_of(o)),Z.mask(k)))) ->
  U.Hunted(n,o,home,m,X.position(X.Hash{w,f},U.slots(o),U.rows(o),U.key_of(o))):
  (+d,+j,limit,bound,path) = found
  walked(w,f,n,o,home,m,k,d,j,fine,size,room,L.smaller(d,1n+Z.mask(k),limit),begin,J.copy(d,J.Index{U.slots(o),U.rows(o),U.key_of(o)},Z.mask(k),H.select(w,H.single(w,32n,f,U.key_of(o)),Z.mask(k)),j,path))

# The three steps at the hash that the compiler uses. Each has the exact form
# of its use, so that comparing two of them never computes a hash.
def begun(+o: U.Hunt, +k: Nat, +same: {masked(U.slots(o)) == Z.mask(k) : Nat}) -> {H.select(64n,H.single(64n,32n,H.first(),U.key_of(o)),Z.mask(k)) == O.first(U.key_of(o),masked(U.slots(o))) : Nat}:
  begins(U.slots(o),U.key_of(o),k,same)

def listed(+o: U.Hunt, +k: Nat, +size: {S.rows(U.slots(o)) == 1n+Z.mask(k) : Nat}, hole: T.Hole(U.slots(o))) -> J.Found(Z.mask(k),J.Index{U.slots(o),U.rows(o),U.key_of(o)},Z.mask(k),H.select(64n,H.single(64n,32n,H.first(),U.key_of(o)),Z.mask(k))):
  J.first(U.slots(o),U.rows(o),U.key_of(o),Z.mask(k),size,hole)

def settled(+n: Nat, +o: U.Hunt, +k: Nat, +m: Nat, fine: U.Fine(o,k), +size: {S.rows(U.slots(o)) == 1n+Z.mask(k) : Nat}, +room: {Nat.is_le(S.rows(U.slots(o)),n) == True{} : Bool}, +begin: {H.select(64n,H.single(64n,32n,H.first(),U.key_of(o)),Z.mask(k)) == O.first(U.key_of(o),masked(U.slots(o))) : Nat}, found: J.Found(Z.mask(k),J.Index{U.slots(o),U.rows(o),U.key_of(o)},Z.mask(k),H.select(64n,H.single(64n,32n,H.first(),U.key_of(o)),Z.mask(k)))) ->
  U.Hunted(n,o,O.first(U.key_of(o),masked(U.slots(o))),m,X.position(X.Hash{64n,H.first()},U.slots(o),U.rows(o),U.key_of(o))):
  shaped(64n,H.first(),n,o,O.first(U.key_of(o),masked(U.slots(o))),m,k,fine,size,room,begin,found)

def opened(+n: Nat, +o: U.Hunt, +m: Nat, +mask: {U.mask_of(o) == masked(U.slots(o)) : Nat}, +few: P.Few(S.rows(U.rows(o))),
           +links: {S.references(U.slots(o),S.rows(U.rows(o))) == True{} : Bool}, +room: {Nat.is_le(S.rows(U.slots(o)),n) == True{} : Bool}, shape: T.Shape(U.slots(o),S.rows(U.rows(o)))) ->
  U.Hunted(n,o,O.first(U.key_of(o),masked(U.slots(o))),m,X.position(X.Hash{64n,H.first()},U.slots(o),U.rows(o),U.key_of(o))):
  ((+k,len,cap),hole,valid) = shape
  +size : {S.rows(U.slots(o)) == 1n+Z.mask(k) : Nat} = len
  +same : {masked(U.slots(o)) == Z.mask(k) : Nat} = capped(U.slots(o),k,size)
  settled(n,o,k,m,(Equal.trans(Nat,U.mask_of(o),masked(U.slots(o)),Z.mask(k),mask,same),(size,(L.smaller(k,63n,cap),(few,links)))),size,room,begun(o,k,same),listed(o,k,size,hole))

# The hash stays a variable, so that no proof about the loop computes it.
def finds(+h: X.Hash, +hash: Q.Hashed(h), +n: Nat, +o: U.Hunt, +m: Nat, +mask: {U.mask_of(o) == masked(U.slots(o)) : Nat}, +few: P.Few(S.rows(U.rows(o))),
          +ready: Q.Ready(U.slots(o),S.rows(U.rows(o))), +room: {Nat.is_le(S.rows(U.slots(o)),n) == True{} : Bool}) ->
  U.Hunted(n,o,O.first(U.key_of(o),masked(U.slots(o))),m,X.position(h,U.slots(o),U.rows(o),U.key_of(o))):
  %Equal.sym(X.Hash,h,X.Hash{64n,H.first()},hash) : U.Hunted(n,o,O.first(U.key_of(o),masked(U.slots(o))),m,X.position(_,U.slots(o),U.rows(o),U.key_of(o)))
  opened(n,o,m,mask,few,G.linked(U.slots(o),S.rows(U.rows(o)),ready),room,
    T.shape(U.slots(o),S.rows(U.rows(o)),%Equal.sym(Bool,S.ready(U.slots(o),S.rows(U.rows(o))),True{},ready) : {S.bit(_) == S.bit(True{}) : S.Value} {==}))
