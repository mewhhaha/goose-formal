import Base
import ./Bounds.bend as A
import ./Enlarge.bend as E
import ./NodeExtraModel.bend as M
import ./NodeExtras.bend as X
import ./NodeExtraSearch.bend as Q
import ./NodeExtraSteps.bend as P
import ./NodeExtraTable.bend as N
import ./IntervalTotal.bend as I
import ./ProbeResult.bend as D
import ./ProbeTable.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeSyncLoops.bend as H
import ./TypeSyncResult.bend as Y

# A search of a table that is ready finds the slot of the key. The checked
# form tests exactly that the table is ready.
def probed(checked: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
           +key: Nat, +ready: Q.Ready(slots,S.rows(extras)), +found: {D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}) == S.word(X.position(slots,extras,key)) : S.Value}) ->
  {M.probe(checked,X.record(nodes,slots,direct,extras,count),S.word(key)) == S.word(X.position(slots,extras,key)) : S.Value}:
  match checked:
    case False{}:
      %Equal.sym(S.Value,M.search(X.record(nodes,slots,direct,extras,count),S.word(key)),D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}),
        Q.begun(nodes,slots,direct,extras,count,key)) : {_ == S.word(X.position(slots,extras,key)) : S.Value}
      found
    case True{}:
      %Equal.sym(S.Value,M.search(X.record(nodes,slots,direct,extras,count),S.word(key)),D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}),
        Q.begun(nodes,slots,direct,extras,count,key)) : {S.choose(S.bit(S.ready(slots,S.rows(extras))),_,S.Fault{}) == S.word(X.position(slots,extras,key)) : S.Value}
      %Equal.sym(Bool,S.ready(slots,S.rows(extras)),True{},ready) :
        {S.choose(S.bit(_),D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}),S.Fault{}) == S.word(X.position(slots,extras,key)) : S.Value}
      found

# What the rebuild keeps: the size is a power of two, every entry names a
# row, and there is room for the negative rows that are left.
def Kept(+slots: List<&2,List<&2,Nat>>, +count: Nat, +left: Nat) -> Data:
  {S.power_of_two(63n,S.rows(slots)) == True{} : Bool} & ({S.references(slots,count) == True{} : Bool} &
  {Nat.is_lt(Nat.add(left,N.used(slots)),S.rows(slots)) == True{} : Bool})

# Room for the rows that are left is room for one more search.
def fewer(left: Nat, +x: Nat, +m: Nat, less: {Nat.is_lt(Nat.add(left,x),m) == True{} : Bool}) -> {Nat.is_lt(x,m) == True{} : Bool}:
  match left:
    case 0n: less
    case 1n+k:
      +k = k
      fewer(k,x,m,Y.less(Nat.add(k,x),1n+Nat.add(k,x),m,E.last(Nat.add(k,x)),less))

def ready(+slots: List<&2,List<&2,Nat>>, +count: Nat, +left: Nat, kept: Kept(slots,count,left)) -> Q.Ready(slots,count):
  (power,(links,room)) = kept
  N.joined(S.power_of_two(63n,S.rows(slots)),Bool.and(S.vacancy(slots),S.references(slots,count)),power,
    N.joined(S.vacancy(slots),S.references(slots,count),N.vacant(slots,I.strict(N.used(slots),S.rows(slots),fewer(left,N.used(slots),S.rows(slots),room))),links))

# One entry takes the room that was kept for its row.
def paid(+k: Nat, +u: Nat, +w: Nat, +m: Nat, less: {Nat.is_lt(Nat.add(1n+k,u),m) == True{} : Bool}, more: {Nat.is_le(w,1n+u) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(k,w),m) == True{} : Bool}:
  match k:
    case 0n: under(w,1n+u,m,more,less)
    case 1n+ +j:
      match m:
        case 0n: Empty.absurd({Nat.is_lt(Nat.add(1n+j,w),0n) == True{} : Bool},E.conflict(less))
        case 1n+ +t: paid(j,u,w,t,less,more)

def under(x: Nat, y: Nat, z: Nat, le: {Nat.is_le(x,y) == True{} : Bool}, lt: {Nat.is_lt(y,z) == True{} : Bool}) -> {Nat.is_lt(x,z) == True{} : Bool}:
  match x y z:
    case _ 0n 0n: Empty.absurd({Nat.is_lt(x,0n) == True{} : Bool},E.conflict(lt))
    case _ 1n+j 0n: Empty.absurd({Nat.is_lt(x,0n) == True{} : Bool},E.conflict(lt))
    case 0n _ 1n+k: {==}
    case 1n+i 0n 1n+k: Empty.absurd({Nat.is_lt(1n+i,1n+k) == True{} : Bool},E.conflict(le))
    case 1n+i 1n+j 1n+k: under(i,j,k,le,lt)
