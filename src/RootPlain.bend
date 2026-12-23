import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Model.bend as Model
import ./Enlarge.bend as E
import ./RootKeys.bend as K
import ./RootLists.bend as L
import ./RootStore.bend as R
import ./RootCopy.bend as C
import ./RootPath.bend as P
import ./RootShare.bend as Share
import ./RootRound.bend as V

# The source's own walk with every check in place.
def run(+k: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +b: S.Value, +f: S.Value, +stop: Nat, +at: Nat) -> S.Value:
  Model.relay1959_6(k,L.receiver(rows,xs,ys),S.word(i),b,f,S.word(stop),S.word(at))

def now(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +at: Nat) -> S.Value:
  +inside = Nat.is_lt(at,S.rows(rows))
  V.calling(V.field(inside,rows,at,1n),V.field(inside,rows,at,2n),V.field(inside,rows,at,3n),V.added(rows,xs,ys,i,V.field(inside,rows,at,1n),V.field(inside,rows,at,2n)))

def later(+n: Nat, +i: Nat, +b: S.Value, +f: S.Value, +stop: Nat, +done: S.Value) -> S.Value:
  Model.relay1959_6(n,S.first(done),S.word(i),b,f,S.word(stop),S.second(done))

def unrolled(+n: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +b: S.Value, +f: S.Value, +stop: Nat, +at: Nat) ->
  {run(1n+n,rows,xs,ys,i,b,f,stop,at) ==
   V.step(V.gate(Z.compare(at,0n),Nat.is_eq(at,stop)),now(rows,xs,ys,i,at),L.receiver(rows,xs,ys),later(n,i,b,f,stop,now(rows,xs,ys,i,at))) : S.Value}:
  {==}

def resumed(+n: Nat, +i: Nat, +b: S.Value, +f: S.Value, +stop: Nat, +done: S.Value, +value: S.Value, +link: Nat, +goal: S.Value,
            same: {done == V.left(value,link) : S.Value},
            rest: {run(n,C.table(value,10n),C.table(value,11n),C.table(value,12n),i,b,f,stop,link) == goal : S.Value}) -> {later(n,i,b,f,stop,done) == goal : S.Value}:
  %Equal.sym(S.Value,done,V.left(value,link),same) : {later(n,i,b,f,stop,_) == goal : S.Value}
    rest

def Same(+k: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +b: S.Value, +f: S.Value, +stop: Nat, +at: Nat) -> Type:
  {run(k,rows,xs,ys,i,b,f,stop,at) == Share.copies(k,Z.high(63n,i),rows,xs,ys,i,j,B.low(32n,i),at,stop) : S.Value}

def visited(+n: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +b: S.Value, +f: S.Value, +stop: Nat, +at: Nat,
            +same: R.Index(i,j), +lo: R.Low(i,j), +fit: {K.fit(i) == True{} : Bool}, +good: {P.good(1n+n,rows,at) == True{} : Bool},
            +room: P.Room(31n,1n+n,S.rows(rows)), +sorted: P.Sorted(rows), +side: R.Selection(xs,ys,i,S.rows(rows)),
            more: Share.Next(n,V.then(rows,xs,ys,i,j,at),i,C.column(rows,at,3n)) ->
              Same(n,C.table(V.then(rows,xs,ys,i,j,at),10n),C.table(V.then(rows,xs,ys,i,j,at),11n),C.table(V.then(rows,xs,ys,i,j,at),12n),i,j,b,f,stop,C.column(rows,at,3n))) ->
  Same(1n+n,rows,xs,ys,i,j,b,f,stop,at):
  +neg = Z.high(63n,i)
  +link = C.column(rows,at,3n)
  +value = V.then(rows,xs,ys,i,j,at)
  +done = now(rows,xs,ys,i,at)
  +goal = Share.copies(n,neg,C.table(value,10n),C.table(value,11n),C.table(value,12n),i,j,B.low(32n,i),link,stop)
  Equal.trans(S.Value,run(1n+n,rows,xs,ys,i,b,f,stop,at),
    V.step(V.gate(Z.compare(at,0n),Nat.is_eq(at,stop)),done,L.receiver(rows,xs,ys),later(n,i,b,f,stop,done)),
    Share.copies(1n+n,neg,rows,xs,ys,i,j,B.low(32n,i),at,stop),
    unrolled(n,rows,xs,ys,i,b,f,stop,at),
    V.turn(Z.compare(at,0n),Nat.is_eq(at,stop),done,value,link,later(n,i,b,f,stop,done),goal,L.receiver(rows,xs,ys),
      on => V.visit(n,rows,xs,ys,i,j,at,same,lo,fit,P.counted(1n+n,S.rows(rows),room),sorted,side,P.visited(Cmp.is_lt(Z.compare(at,0n)),n,rows,at,on,good)),
      on => here => resumed(n,i,b,f,stop,done,value,link,goal,here,
        more(V.next(n,rows,xs,ys,i,j,at,same,lo,room,sorted,side,P.visited(Cmp.is_lt(Z.compare(at,0n)),n,rows,at,on,good))))))

def walk(k: Nat, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +b: S.Value, +f: S.Value, +stop: Nat, +at: Nat,
         +same: R.Index(i,j), +lo: R.Low(i,j), +fit: {K.fit(i) == True{} : Bool}, held: Share.Held(k,rows,xs,ys,i,at)) -> Same(k,rows,xs,ys,i,j,b,f,stop,at):
  match k:
    case 0n: Empty.absurd(Same(0n,rows,xs,ys,i,j,b,f,stop,at),V.ended(rows,xs,ys,i,at,held))
    case 1n+ +n:
      (good,room,sorted,side) = held
      +value = V.then(rows,xs,ys,i,j,at)
      visited(n,rows,xs,ys,i,j,b,f,stop,at,same,lo,fit,good,room,sorted,side,
        next => walk(n,C.table(value,10n),C.table(value,11n),C.table(value,12n),i,j,b,f,stop,C.column(rows,at,3n),same,lo,fit,next))
