import Base
import ./Bits.bend as B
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
def searched(checked: Bool, +h: X.Hash, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
           +key: Nat, +ready: Q.Ready(slots,S.rows(extras)), +found: {D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}) == S.word(X.position(h,slots,extras,key)) : S.Value}) ->
  {M.probe(checked,X.record(nodes,slots,direct,extras,count),S.word(key)) == S.word(X.position(h,slots,extras,key)) : S.Value}:
  match checked:
    case False{}:
      %Equal.sym(S.Value,M.search(X.record(nodes,slots,direct,extras,count),S.word(key)),D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}),
        Q.begun(nodes,slots,direct,extras,count,key)) : {_ == S.word(X.position(h,slots,extras,key)) : S.Value}
      found
    case True{}:
      %Equal.sym(S.Value,M.search(X.record(nodes,slots,direct,extras,count),S.word(key)),D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}),
        Q.begun(nodes,slots,direct,extras,count,key)) : {S.choose(S.bit(S.ready(slots,S.rows(extras))),_,S.Fault{}) == S.word(X.position(h,slots,extras,key)) : S.Value}
      %Equal.sym(Bool,S.ready(slots,S.rows(extras)),True{},ready) :
        {S.choose(S.bit(_),D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}),S.Fault{}) == S.word(X.position(h,slots,extras,key)) : S.Value}
      found

def answered(+checked: Bool, +h: X.Hash, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
             +key: Nat, +ready: Q.Ready(slots,S.rows(extras)), slot: Q.Slot(h,slots,extras,key)) ->
  +Sigma<{M.probe(checked,X.record(nodes,slots,direct,extras,count),S.word(key)) == S.word(X.position(h,slots,extras,key)) : S.Value}, _ =>
    {Nat.is_lt(X.position(h,slots,extras,key),S.rows(slots)) == True{} : Bool}>:
  (+found,+inside) = slot
  (searched(checked,h,nodes,slots,direct,extras,count,key,ready,found),inside)

def probed(+checked: Bool, +h: X.Hash, +same: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
           +key: Nat, +ready: Q.Ready(slots,S.rows(extras))) ->
  +Sigma<{M.probe(checked,X.record(nodes,slots,direct,extras,count),S.word(key)) == S.word(X.position(h,slots,extras,key)) : S.Value}, _ =>
    {Nat.is_lt(X.position(h,slots,extras,key),S.rows(slots)) == True{} : Bool}>:
  answered(checked,h,nodes,slots,direct,extras,count,key,ready,Q.answered(h,same,slots,extras,key,ready))

# The checker tests 63 halvings. Keep the number a variable here.
def Depth(+w: Nat) -> Data:
  {w == 63n : Nat}

# What the rebuild keeps: the size is a power of two, every entry names a
# row, and there is room for the negative rows that are left.
def Kept(+w: Nat, +slots: List<&2,List<&2,Nat>>, +count: Nat, +left: Nat) -> Data:
  +Sigma<{S.power_of_two(w,S.rows(slots)) == True{} : Bool}, _ => +Sigma<{S.references(slots,count) == True{} : Bool}, _ =>
    {Nat.is_lt(Nat.add(left,N.used(slots)),S.rows(slots)) == True{} : Bool}>>

# Room for the rows that are left is room for one more search.
def fewer(left: Nat, +x: Nat, +m: Nat, less: {Nat.is_lt(Nat.add(left,x),m) == True{} : Bool}) -> {Nat.is_lt(x,m) == True{} : Bool}:
  match left:
    case 0n: less
    case 1n+k:
      +k = k
      fewer(k,x,m,Y.less(Nat.add(k,x),1n+Nat.add(k,x),m,E.last(Nat.add(k,x)),less))

def ready(+w: Nat, +depth: Depth(w), +slots: List<&2,List<&2,Nat>>, +count: Nat, +left: Nat, kept: Kept(w,slots,count,left)) -> Q.Ready(slots,count):
  (power,(links,room)) = kept
  N.joined(S.power_of_two(63n,S.rows(slots)),Bool.and(S.vacancy(slots),S.references(slots,count)),%depth : {S.power_of_two(_,S.rows(slots)) == True{} : Bool} power,
    N.joined(S.vacancy(slots),S.references(slots,count),N.vacant(slots,I.strict(N.used(slots),S.rows(slots),fewer(left,N.used(slots),S.rows(slots),room))),links))

def under(x: Nat, y: Nat, z: Nat, le: {Nat.is_le(x,y) == True{} : Bool}, lt: {Nat.is_lt(y,z) == True{} : Bool}) -> {Nat.is_lt(x,z) == True{} : Bool}:
  match x y z:
    case +x 0n 0n: Empty.absurd({Nat.is_lt(x,0n) == True{} : Bool},E.conflict(lt))
    case +x 1n+j 0n: Empty.absurd({Nat.is_lt(x,0n) == True{} : Bool},E.conflict(lt))
    case 0n _ 1n+k: {==}
    case 1n+ +i 0n 1n+ +k: Empty.absurd({Nat.is_lt(1n+i,1n+k) == True{} : Bool},E.conflict(le))
    case 1n+i 1n+j 1n+k: under(i,j,k,le,lt)

# One entry takes the room that was kept for its row.
def paid(k: Nat, +u: Nat, +w: Nat, m: Nat, less: {Nat.is_lt(Nat.add(1n+k,u),m) == True{} : Bool}, more: {Nat.is_le(w,1n+u) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(k,w),m) == True{} : Bool}:
  match k:
    case 0n: under(w,1n+u,m,more,less)
    case 1n+ +j:
      match m:
        case 0n: Empty.absurd({Nat.is_lt(Nat.add(1n+j,w),0n) == True{} : Bool},E.conflict(less))
        case 1n+ +t: paid(j,u,w,t,less,more)


def zero_order(b: Bool, c: Nat) -> {S.bit(Cmp.is_lt(Z.order(b,False{},c,0n))) == S.bit(b) : S.Value}:
  match b c:
    case True{} _: {==}
    case False{} 0n: {==}
    case False{} 1n+n: {==}

# A row is entered if its node is negative.
def sign(+b: Bool, +c: Nat, same: {Z.high(31n,c) == b : Bool}) -> {S.binary(S.SignedLt32{},S.Exact{},S.word(c),S.word(0n)) == S.bit(b) : S.Value}:
  %Equal.sym(Bool,Z.high(31n,c),b,same) : {S.bit(Cmp.is_lt(Z.order(_,False{},c,0n))) == S.bit(b) : S.Value}
  zero_order(b,c)

def skipped(+checked: Bool, +h: X.Hash, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
            +i: Nat, +high: {Z.high(31n,T.get(extras,i)) == False{} : Bool}) ->
  {M.entered(checked,X.record(nodes,slots,direct,extras,count),S.Good{S.Row{S.row_at(extras,i)}},S.word(i)) ==
   X.record(nodes,X.enter(h,slots,extras,i),direct,extras,count) : S.Value}:
  +r = X.record(nodes,slots,direct,extras,count)
  +node = T.get(extras,i)
  +put = X.put(slots,X.position(h,slots,extras,B.extend(31n,32n,node)),1n+i)
  %Equal.sym(S.Value,S.binary(S.SignedLt32{},S.Exact{},S.word(node),S.word(0n)),S.bit(False{}),sign(False{},node,high)) :
    {S.chain(S.choose(_,S.chain(M.store(r,6n,M.probe(checked,r,S.word(B.extend(31n,32n,node))),S.word(i)),+r => r),r),+r => r) ==
     X.record(nodes,Bool.pick(List<&2,List<&2,Nat>>,Z.high(31n,node),put,slots),direct,extras,count) : S.Value}
  %Equal.sym(Bool,Z.high(31n,node),False{},high) : {r == X.record(nodes,Bool.pick(List<&2,List<&2,Nat>>,_,put,slots),direct,extras,count) : S.Value}
  {==}

def put_in(+checked: Bool, +h: X.Hash, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
           +i: Nat, +few: P.Few(i), +high: {Z.high(31n,T.get(extras,i)) == True{} : Bool},
           slot: +Sigma<{M.probe(checked,X.record(nodes,slots,direct,extras,count),S.word(B.extend(31n,32n,T.get(extras,i)))) == S.word(X.position(h,slots,extras,B.extend(31n,32n,T.get(extras,i)))) : S.Value}, _ =>
             {Nat.is_lt(X.position(h,slots,extras,B.extend(31n,32n,T.get(extras,i))),S.rows(slots)) == True{} : Bool}>) ->
  {M.entered(checked,X.record(nodes,slots,direct,extras,count),S.Good{S.Row{S.row_at(extras,i)}},S.word(i)) ==
   X.record(nodes,X.enter(h,slots,extras,i),direct,extras,count) : S.Value}:
  (+found,+inside) = slot
  +r = X.record(nodes,slots,direct,extras,count)
  +node = T.get(extras,i)
  +key = B.extend(31n,32n,node)
  +put = X.put(slots,X.position(h,slots,extras,key),1n+i)
  %Equal.sym(S.Value,S.binary(S.SignedLt32{},S.Exact{},S.word(node),S.word(0n)),S.bit(True{}),sign(True{},node,high)) :
    {S.chain(S.choose(_,S.chain(M.store(r,6n,M.probe(checked,r,S.word(key)),S.word(i)),+r => r),r),+r => r) ==
     X.record(nodes,Bool.pick(List<&2,List<&2,Nat>>,Z.high(31n,node),put,slots),direct,extras,count) : S.Value}
  %Equal.sym(Bool,Z.high(31n,node),True{},high) : {S.chain(S.chain(M.store(r,6n,M.probe(checked,r,S.word(key)),S.word(i)),+r => r),+r => r) ==
     X.record(nodes,Bool.pick(List<&2,List<&2,Nat>>,_,put,slots),direct,extras,count) : S.Value}
  %Equal.sym(S.Value,M.probe(checked,r,S.word(key)),S.word(X.position(h,slots,extras,key)),found) :
    {S.chain(S.chain(M.store(r,6n,_,S.word(i)),+r => r),+r => r) == X.record(nodes,put,direct,extras,count) : S.Value}
  %Equal.sym(S.Value,M.store(r,6n,S.word(X.position(h,slots,extras,key)),S.word(i)),X.record(nodes,put,direct,extras,count),
      P.slot_stored(nodes,slots,direct,extras,count,X.position(h,slots,extras,key),i,few,inside)) :
    {S.chain(S.chain(_,+r => r),+r => r) == X.record(nodes,put,direct,extras,count) : S.Value}
  {==}

def entered(b: Bool, +checked: Bool, +h: X.Hash, +same: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
            +i: Nat, +few: P.Few(i), +ready: Q.Ready(slots,S.rows(extras)), +high: {Z.high(31n,T.get(extras,i)) == b : Bool}) ->
  {M.entered(checked,X.record(nodes,slots,direct,extras,count),S.Good{S.Row{S.row_at(extras,i)}},S.word(i)) ==
   X.record(nodes,X.enter(h,slots,extras,i),direct,extras,count) : S.Value}:
  match b:
    case False{}: skipped(checked,h,nodes,slots,direct,extras,count,i,high)
    case True{}: put_in(checked,h,nodes,slots,direct,extras,count,i,few,high,probed(checked,h,same,nodes,slots,direct,extras,count,B.extend(31n,32n,T.get(extras,i)),ready))

def nothing(j: Nat, less: {Nat.is_lt(j,0n) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match j:
    case 0n: less
    case 1n+k: less

def no_more(x: Nat, y: Nat, less: {Nat.is_lt(x,1n+y) == True{} : Bool}) -> {Nat.is_le(x,y) == True{} : Bool}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+k: {==}
    case 1n+ +j 0n: Empty.absurd({Nat.is_le(1n+j,0n) == True{} : Bool},E.conflict(nothing(j,less)))
    case 1n+j 1n+k: no_more(j,k,less)

def one_more(+slots: List<&2,List<&2,Nat>>, +j: Nat, +v: Nat) -> {Nat.is_le(N.used(X.put(slots,j,v)),1n+N.used(slots)) == True{} : Bool}:
  no_more(N.used(X.put(slots,j,v)),1n+N.used(slots),I.inside(N.used(X.put(slots,j,v)),2n+N.used(slots),
    N.taken(slots,j,v,1n+N.used(slots),I.strict(N.used(slots),1n+N.used(slots),E.last(N.used(slots))))))

def from_zero(k: Nat) -> {Nat.is_le(1n,1n+k) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+j: {==}

def at_most(i: Nat, n: Nat, row: {Nat.is_lt(i,n) == True{} : Bool}) -> {Nat.is_le(1n+i,n) == True{} : Bool}:
  match i n:
    case +j 0n: Empty.absurd({Nat.is_le(1n+j,0n) == True{} : Bool},E.conflict(nothing(j,row)))
    case 0n 1n+k: from_zero(k)
    case 1n+j 1n+k: at_most(j,k,row)

def named(+i: Nat, +n: Nat, few: P.Few(i), row: {Nat.is_lt(i,n) == True{} : Bool}) -> N.Entry(1n+i,n):
  %Equal.sym(Bool,Z.high(31n,1n+i),False{},P.successor(30n,i,few)) : {Bool.and(Bool.not(_),Nat.is_le(1n+i,n)) == True{} : Bool}
  at_most(i,n,row)

# The rebuild keeps its invariant at each row.
def keeps(b: Bool, +w: Nat, +h: X.Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +i: Nat, +left: Nat, +few: P.Few(i),
         +row: {Nat.is_lt(i,S.rows(extras)) == True{} : Bool}, +high: {Z.high(31n,T.get(extras,i)) == b : Bool},
         +power: {S.power_of_two(w,S.rows(slots)) == True{} : Bool}, +links: {S.references(slots,S.rows(extras)) == True{} : Bool},
         +room: {Nat.is_lt(Nat.add(Nat.add(Bool.pick(Nat,b,1n,0n),left),N.used(slots)),S.rows(slots)) == True{} : Bool}) -> Kept(w,X.enter(h,slots,extras,i),S.rows(extras),left):
  match b:
    case False{}:
      %Equal.sym(Bool,Z.high(31n,T.get(extras,i)),False{},high) :
        Kept(w,Bool.pick(List<&2,List<&2,Nat>>,_,X.put(slots,X.position(h,slots,extras,B.extend(31n,32n,T.get(extras,i))),1n+i),slots),S.rows(extras),left)
      (power,(links,room))
    case True{}:
      +j = X.position(h,slots,extras,B.extend(31n,32n,T.get(extras,i)))
      %Equal.sym(Bool,Z.high(31n,T.get(extras,i)),True{},high) : Kept(w,Bool.pick(List<&2,List<&2,Nat>>,_,X.put(slots,j,1n+i),slots),S.rows(extras),left)
      (%Equal.sym(Nat,S.rows(X.put(slots,j,1n+i)),S.rows(slots),N.size(slots,j,1n+i)) : {S.power_of_two(w,_) == True{} : Bool} power,
       (N.stored(slots,j,1n+i,S.rows(extras),named(i,S.rows(extras),few,row),links),
        %Equal.sym(Nat,S.rows(X.put(slots,j,1n+i)),S.rows(slots),N.size(slots,j,1n+i)) : {Nat.is_lt(Nat.add(left,N.used(X.put(slots,j,1n+i))),_) == True{} : Bool}
        paid(left,N.used(slots),N.used(X.put(slots,j,1n+i)),S.rows(slots),room,one_more(slots,j,1n+i))))

def kept(+b: Bool, +w: Nat, +h: X.Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +i: Nat, +left: Nat, +few: P.Few(i),
         +row: {Nat.is_lt(i,S.rows(extras)) == True{} : Bool}, +high: {Z.high(31n,T.get(extras,i)) == b : Bool},
         before: Kept(w,slots,S.rows(extras),Nat.add(Bool.pick(Nat,b,1n,0n),left))) -> Kept(w,X.enter(h,slots,extras,i),S.rows(extras),left):
  (+power,(+links,+room)) = before
  keeps(b,w,h,slots,extras,i,left,few,row,high,power,links,room)

def later(+k: Nat, +checked: Bool, +i: S.Value, +r: S.Value) -> S.Value:
  S.bind(M.following(i),+i => M.rounds(k,checked,r,i))

def body(+k: Nat, +checked: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +i: Nat) -> S.Value:
  S.chain(S.bind(S.within(Nat.is_lt(i,S.rows(extras)),S.Good{S.Row{S.row_at(extras,i)}}),+row => M.entered(checked,X.record(nodes,slots,direct,extras,count),row,S.word(i))),+r => later(k,checked,S.word(i),r))

def opened(+k: Nat, +checked: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +i: Nat) ->
  {M.rounds(1n+k,checked,X.record(nodes,slots,direct,extras,count),S.word(i)) == S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(i),S.word(S.rows(extras))),body(k,checked,nodes,slots,direct,extras,count,i),X.record(nodes,slots,direct,extras,count)) : S.Value}:
  {==}

def over(+k: Nat, +checked: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +i: Nat, +done: {i == S.rows(extras) : Nat}) ->
  {M.rounds(1n+k,checked,X.record(nodes,slots,direct,extras,count),S.word(i)) == X.record(nodes,slots,direct,extras,count) : S.Value}:
  %Equal.sym(S.Value,M.rounds(1n+k,checked,X.record(nodes,slots,direct,extras,count),S.word(i)),S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(i),S.word(S.rows(extras))),body(k,checked,nodes,slots,direct,extras,count,i),X.record(nodes,slots,direct,extras,count)),
      opened(k,checked,nodes,slots,direct,extras,count,i)) : {_ == X.record(nodes,slots,direct,extras,count) : S.Value}
  %done : {S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(i),S.word(_)),body(k,checked,nodes,slots,direct,extras,count,i),X.record(nodes,slots,direct,extras,count)) == X.record(nodes,slots,direct,extras,count) : S.Value}
  H.left(i,body(k,checked,nodes,slots,direct,extras,count,i),X.record(nodes,slots,direct,extras,count))

def turned(+k: Nat, +checked: Bool, +h: X.Hash, +same: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +i: Nat, +few: P.Few(S.rows(extras)),
           +row: {Nat.is_lt(i,S.rows(extras)) == True{} : Bool}, +small: P.Few(i), +ready: Q.Ready(slots,S.rows(extras))) ->
  {M.rounds(1n+k,checked,X.record(nodes,slots,direct,extras,count),S.word(i)) == M.rounds(k,checked,X.record(nodes,X.enter(h,slots,extras,i),direct,extras,count),S.word(1n+i)) : S.Value}:
  +goal = M.rounds(k,checked,X.record(nodes,X.enter(h,slots,extras,i),direct,extras,count),S.word(1n+i))
  %Equal.sym(S.Value,M.rounds(1n+k,checked,X.record(nodes,slots,direct,extras,count),S.word(i)),S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(i),S.word(S.rows(extras))),body(k,checked,nodes,slots,direct,extras,count,i),X.record(nodes,slots,direct,extras,count)),
      opened(k,checked,nodes,slots,direct,extras,count,i)) : {_ == goal : S.Value}
  %Equal.sym(S.Value,S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(i),S.word(S.rows(extras))),body(k,checked,nodes,slots,direct,extras,count,i),X.record(nodes,slots,direct,extras,count)),body(k,checked,nodes,slots,direct,extras,count,i),
      H.visited(i,S.rows(extras),body(k,checked,nodes,slots,direct,extras,count,i),X.record(nodes,slots,direct,extras,count),row,P.low(S.rows(extras),few))) : {_ == goal : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(extras)),True{},row) :
    {S.chain(S.bind(S.within(_,S.Good{S.Row{S.row_at(extras,i)}}),+row => M.entered(checked,X.record(nodes,slots,direct,extras,count),row,S.word(i))),+r => later(k,checked,S.word(i),r)) == goal : S.Value}
  %Equal.sym(S.Value,M.entered(checked,X.record(nodes,slots,direct,extras,count),S.Good{S.Row{S.row_at(extras,i)}},S.word(i)),X.record(nodes,X.enter(h,slots,extras,i),direct,extras,count),
      entered(Z.high(31n,T.get(extras,i)),checked,h,same,nodes,slots,direct,extras,count,i,small,ready,{==})) :
    {S.chain(_,+r => later(k,checked,S.word(i),r)) == goal : S.Value}
  %Equal.sym(S.Value,M.following(S.word(i)),S.word(1n+i),P.following(i,small)) :
    {S.bind(_,+v => M.rounds(k,checked,X.record(nodes,X.enter(h,slots,extras,i),direct,extras,count),v)) == goal : S.Value}
  {==}

# The rounds of the rebuild enter the rows from row i on.
def rounds(n: Nat, +w: Nat, +depth: Depth(w), +checked: Bool, +h: X.Hash, +same: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
           +i: Nat, +few: P.Few(S.rows(extras)), +sum: {Nat.add(n,i) == S.rows(extras) : Nat}, +before: Kept(w,slots,S.rows(extras),P.ahead(n,extras,i))) ->
  {M.rounds(1n+n,checked,X.record(nodes,slots,direct,extras,count),S.word(i)) == X.record(nodes,X.rehash(n,h,slots,extras,i),direct,extras,count) : S.Value}:
  match n:
    case 0n: over(0n,checked,nodes,slots,direct,extras,count,i,sum)
    case 1n+ +k:
      +row = H.before(k,i,S.rows(extras),sum)
      +small = Y.shrunk(30n,i,S.rows(extras),row,few)
      Equal.trans(S.Value,M.rounds(2n+k,checked,X.record(nodes,slots,direct,extras,count),S.word(i)),M.rounds(1n+k,checked,X.record(nodes,X.enter(h,slots,extras,i),direct,extras,count),S.word(1n+i)),
        X.record(nodes,X.rehash(k,h,X.enter(h,slots,extras,i),extras,1n+i),direct,extras,count),
        turned(1n+k,checked,h,same,nodes,slots,direct,extras,count,i,few,row,small,ready(w,depth,slots,S.rows(extras),P.ahead(1n+k,extras,i),before)),
        rounds(k,w,depth,checked,h,same,nodes,X.enter(h,slots,extras,i),direct,extras,count,1n+i,few,H.next(k,i,S.rows(extras),sum),
          kept(Z.high(31n,T.get(extras,i)),w,h,slots,extras,i,P.ahead(k,extras,1n+i),small,row,{==},before)))
