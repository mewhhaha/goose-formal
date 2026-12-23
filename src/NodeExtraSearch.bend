import Base
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Bits.bend as B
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
def Slot(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat) -> Type:
  {D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}) == S.word(X.position(slots,extras,key)) : S.Value} &
  Inside(X.position(slots,extras,key),S.rows(slots))

def Read(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, +d: Nat, +j: Nat) -> Type:
  {D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}) == D.quota(1n+S.rows(slots),d,j) : S.Value}

def place(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, +m: Nat, +size: {S.rows(slots) == 1n+m : Nat}, +d: Nat, +j: Nat,
          path: J.First(d,J.Index{slots,extras,key},m,J.home(key,m),j), room: Z.Below(d,1n+m)) -> {X.position(slots,extras,key) == j : Nat}:
  %Equal.sym(Nat,S.rows(slots),1n+m,size) : {X.seat(_,J.Index{slots,extras,key},key) == j : Nat}
  N.scanned(1n+m,d,J.Index{slots,extras,key},m,J.home(key,m),j,room,path)

def settle(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, +m: Nat, +size: {S.rows(slots) == 1n+m : Nat}, +d: Nat, +j: Nat,
           +at: {X.position(slots,extras,key) == j : Nat}, room: Z.Below(d,1n+m), small: Z.Below(j,1n+m), read: Read(slots,extras,key,d,j)) -> Slot(slots,extras,key):
  %Equal.sym(Nat,X.position(slots,extras,key),j,at) : {D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}) == S.word(_) : S.Value} & Inside(_,S.rows(slots))
  (Equal.trans(S.Value,D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}),D.quota(1n+S.rows(slots),d,j),S.word(j),read,
     D.enough(1n+S.rows(slots),d,j,
       %Equal.sym(Nat,S.rows(slots),1n+m,size) : Z.Below(d,1n+_)
       A.weaken(d,1n+m,room))),
   %Equal.sym(Nat,S.rows(slots),1n+m,size) : Inside(j,_)
   L.smaller(j,1n+m,small))

def both_ways(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, +m: Nat, +size: {S.rows(slots) == 1n+m : Nat}, +d: Nat, +j: Nat,
              rooms: Z.Below(d,1n+m) & Z.Below(d,1n+m), small: Z.Below(j,1n+m), path: J.First(d,J.Index{slots,extras,key},m,J.home(key,m),j), read: Read(slots,extras,key,d,j)) -> Slot(slots,extras,key):
  (a,b) = rooms
  settle(slots,extras,key,m,size,d,j,place(slots,extras,key,m,size,d,j,path,a),b,small,read)

def slot(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, answer: D.Answer(slots,extras,key)) -> Slot(slots,extras,key):
  (+m,+size,+d,+j,room,small,path,read,again) = answer
  both_ways(slots,extras,key,m,size,d,j,C.twice(d,1n+m,room),small,path,read(1n+S.rows(slots),S.Exact{}))

def Ready(+slots: List<&2,List<&2,Nat>>, +count: Nat) -> Data:
  {S.ready(slots,count) == True{} : Bool}

def answered(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, ready: Ready(slots,S.rows(extras))) -> Slot(slots,extras,key):
  slot(slots,extras,key,D.answer(slots,extras,key,T.shape(slots,S.rows(extras),
    %Equal.sym(Bool,S.ready(slots,S.rows(extras)),True{},ready) : {S.bit(_) == S.bit(True{}) : S.Value} {==})))
