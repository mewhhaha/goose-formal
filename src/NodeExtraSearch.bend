import Base
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Bits.bend as B
import ./Bucket.bend as K
import ./Links.bend as L
import ./NodeExtraModel.bend as M
import ./NodeExtras.bend as X
import ./NodeExtraTable.bend as N
import ./ProbeResult.bend as D
import ./ProbeTable.bend as T
import ./ProbeWalk.bend as W
import ./Probing.bend as J
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

# The search reads only the two tables of the wider record.
def walked(n: Nat, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>,
           +count: Nat, +key: S.Value, +m: S.Value, +v: S.Value) ->
  {W.walk(n,X.record(nodes,slots,direct,extras,count),key,m,v,S.Exact{}) == W.walk(n,W.root(slots,extras),key,m,v,S.Exact{}) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %walked(k,nodes,slots,direct,extras,count,key,m,W.step(m,v,S.Exact{})) :
        {W.walk(1n+k,X.record(nodes,slots,direct,extras,count),key,m,v,S.Exact{}) == W.round(W.root(slots,extras),key,m,v,S.Exact{},_) : S.Value}
      {==}

def begun(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +key: Nat) ->
  {M.search(X.record(nodes,slots,direct,extras,count),S.word(key)) == D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}) : S.Value}:
  +r = X.record(nodes,slots,direct,extras,count)
  +m = M.mask(r)
  +v = M.hash(S.word(key),m)
  %walked(1n+S.rows(slots),nodes,slots,direct,extras,count,S.word(key),m,v) :
    {M.search(r,S.word(key)) == S.seq(m,S.seq(v,_)) : S.Value}
  {==}

def Inside(+x: Nat, +n: Nat) -> Data:
  {Nat.is_lt(x,n) == True{} : Bool}

# One slot answers the search, and it is a row of the table.
def Slot(+h: X.Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat) -> Data:
  +Sigma<{D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}) == S.word(X.position(h,slots,extras,key)) : S.Value}, _ =>
    Inside(X.position(h,slots,extras,key),S.rows(slots))>

def Read(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, +d: Nat, +j: Nat) -> Data:
  {D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}) == D.quota(1n+S.rows(slots),d,j) : S.Value}

def masks(+n: Nat, +m: Nat, same: {n == 1n+m : Nat}) -> {X.pred(n) == m : Nat}:
  %Equal.sym(Nat,n,1n+m,same) : {X.pred(_) == m : Nat} {==}

def moved(+w: Nat, +f: List<&2,Bool>, +n: Nat, +t: J.Table, +key: Nat, +m: Nat, +p: Nat, +d: Nat, +j: Nat, one: {p == m : Nat},
          path: J.First(d,t,m,K.select(w,K.single(w,32n,f,key),m),j), room: Z.Below(d,n)) -> {X.scan(n,t,p,X.home(X.Hash{w,f},key,p)) == j : Nat}:
  %Equal.sym(Nat,p,m,one) : {X.scan(n,t,_,X.home(X.Hash{w,f},key,_)) == j : Nat}
  N.scanned(n,d,t,m,X.home(X.Hash{w,f},key,m),j,room,path)

def place(+w: Nat, +f: List<&2,Bool>, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, +m: Nat, +size: {S.rows(slots) == 1n+m : Nat}, +d: Nat, +j: Nat,
          path: J.First(d,J.Index{slots,extras,key},m,K.select(w,K.single(w,32n,f,key),m),j), room: Z.Below(d,1n+m)) -> {X.position(X.Hash{w,f},slots,extras,key) == j : Nat}:
  moved(w,f,S.rows(slots),J.Index{slots,extras,key},key,m,X.pred(S.rows(slots)),d,j,masks(S.rows(slots),m,size),path,
    %Equal.sym(Nat,S.rows(slots),1n+m,size) : Z.Below(d,_) room)

def settle(+h: X.Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, +m: Nat, +size: {S.rows(slots) == 1n+m : Nat}, +d: Nat, +j: Nat,
           +at: {X.position(h,slots,extras,key) == j : Nat}, room: Z.Below(d,1n+m), small: Z.Below(j,1n+m), read: Read(slots,extras,key,d,j)) -> Slot(h,slots,extras,key):
  %Equal.sym(Nat,X.position(h,slots,extras,key),j,at) : +Sigma<{D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}) == S.word(_) : S.Value}, _ => Inside(_,S.rows(slots))>
  (Equal.trans(S.Value,D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}),D.quota(1n+S.rows(slots),d,j),S.word(j),read,
     D.enough(1n+S.rows(slots),d,j,
       %Equal.sym(Nat,S.rows(slots),1n+m,size) : Z.Below(d,1n+_)
       A.weaken(d,1n+m,room))),
   %Equal.sym(Nat,S.rows(slots),1n+m,size) : Inside(j,_)
   L.smaller(j,1n+m,small))

def paired(+w: Nat, +f: List<&2,Bool>, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, +m: Nat, +size: {S.rows(slots) == 1n+m : Nat}, +d: Nat, +j: Nat,
           rooms: Z.Below(d,1n+m) & Z.Below(d,1n+m), small: Z.Below(j,1n+m), path: J.First(d,J.Index{slots,extras,key},m,K.select(w,K.single(w,32n,f,key),m),j),
           read: Read(slots,extras,key,d,j)) -> Slot(X.Hash{w,f},slots,extras,key):
  (a,b) = rooms
  settle(X.Hash{w,f},slots,extras,key,m,size,d,j,place(w,f,slots,extras,key,m,size,d,j,path,a),b,small,read)

def slot(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, answer: D.Answer(slots,extras,key)) -> Slot(X.Hash{64n,K.first()},slots,extras,key):
  (+m,+size,+d,+j,room,small,path,read,again) = answer
  paired(64n,K.first(),slots,extras,key,m,size,d,j,C.twice(d,1n+m,room),small,path,read(1n+S.rows(slots),S.Exact{}))

def Ready(+slots: List<&2,List<&2,Nat>>, +count: Nat) -> Data:
  {S.ready(slots,count) == True{} : Bool}

# The hash that the compiler uses.
def Hashed(+h: X.Hash) -> Data:
  {h == X.Hash{64n,K.first()} : X.Hash}

def answered(+h: X.Hash, same: Hashed(h), +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, ready: Ready(slots,S.rows(extras))) -> Slot(h,slots,extras,key):
  %Equal.sym(X.Hash,h,X.Hash{64n,K.first()},same) : Slot(_,slots,extras,key)
  slot(slots,extras,key,D.answer(slots,extras,key,T.shape(slots,S.rows(extras),
    %Equal.sym(Bool,S.ready(slots,S.rows(extras)),True{},ready) : {S.bit(_) == S.bit(True{}) : S.Value} {==})))
