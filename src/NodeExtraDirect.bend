import Base
import ./Enlarge.bend as E
import ./IntervalTotal.bend as B
import ./NodeExtraCapacity.bend as C
import ./NodeExtraHashed.bend as H
import ./NodeExtraInsert.bend as I
import ./NodeExtraModel.bend as M
import ./NodeExtraRebuild.bend as R
import ./NodeExtras.bend as X
import ./NodeExtraSteps.bend as P
import ./NodeExtraTable.bend as N
import ./ProbeTable.bend as T
import ./RootTables.bend as L
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeSyncResult.bend as Y

def never(i: Nat) -> {Nat.is_lt(i,0n) == False{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+k: {==}

# Two comparisons that say the same.
def before(a: Nat, b: Nat) -> {Nat.is_lt(a,1n+b) == Nat.is_le(a,b) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 0n: never(i)
    case 1n+i 1n+j: before(i,j)

def past(a: Nat, b: Nat, out: {Nat.is_lt(a,b) == False{} : Bool}) -> {Nat.is_le(b,a) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: Empty.absurd({Nat.is_le(1n+j,0n) == True{} : Bool},E.conflict(Equal.sym(Bool,True{},False{},out)))
    case 1n+i 0n: {==}
    case 1n+i 1n+j: past(i,j,out)

def self(a: Nat) -> {Nat.is_le(a,a) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n+i: self(i)

def weaker(a: Nat, b: Nat, less: {Nat.is_lt(a,b) == True{} : Bool}) -> {Nat.is_le(a,b) == True{} : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 0n: Empty.absurd({Nat.is_le(1n+i,0n) == True{} : Bool},E.conflict(less))
    case 1n+i 1n+j: weaker(i,j,less)

def chained(a: Nat, b: Nat, c: Nat, less: {Nat.is_lt(a,b) == True{} : Bool}, le: {Nat.is_le(b,c) == True{} : Bool}) -> {Nat.is_lt(a,c) == True{} : Bool}:
  match a b c:
    case _ 0n _: Empty.absurd({Nat.is_lt(a,c) == True{} : Bool},E.conflict(less))
    case _ 1n+j 0n: Empty.absurd({Nat.is_lt(a,0n) == True{} : Bool},E.conflict(le))
    case 0n 1n+j 1n+k: {==}
    case 1n+i 1n+j 1n+k: chained(i,j,k,less,le)

# The larger of two numbers.
def left(b: Bool, +x: Nat, +y: Nat, +same: {Nat.is_lt(x,y) == b : Bool}) -> {Nat.is_le(x,Bool.pick(Nat,b,y,x)) == True{} : Bool}:
  match b:
    case True{}: weaker(x,y,same)
    case False{}: self(x)

def right(b: Bool, +x: Nat, +y: Nat, +same: {Nat.is_lt(x,y) == b : Bool}) -> {Nat.is_le(y,Bool.pick(Nat,b,y,x)) == True{} : Bool}:
  match b:
    case True{}: self(y)
    case False{}: past(x,y,same)

def limited(b: Bool, +k: Nat, +x: Nat, +y: Nat, one: {Z.high(k,x) == False{} : Bool}, two: {Z.high(k,y) == False{} : Bool}) -> {Z.high(k,Bool.pick(Nat,b,y,x)) == False{} : Bool}:
  match b:
    case True{}: two
    case False{}: one

def chosen(b: Bool, +x: Nat, +y: Nat) -> {S.choose(S.bit(b),S.word(y),S.word(x)) == S.word(Bool.pick(Nat,b,y,x)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def larger_of(+a: S.Value, +b: S.Value, +x: Nat, +y: Nat, one: {a == S.word(x) : S.Value}, two: {b == S.word(y) : S.Value}, low: P.Low(x), small: P.Low(y)) ->
  {S.choose(S.binary(S.SignedLt{},S.Exact{},a,b),b,a) == S.word(X.most(x,y)) : S.Value}:
  %Equal.sym(S.Value,a,S.word(x),one) : {S.choose(S.binary(S.SignedLt{},S.Exact{},_,b),b,_) == S.word(X.most(x,y)) : S.Value}
  %Equal.sym(S.Value,b,S.word(y),two) : {S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(x),_),_,S.word(x)) == S.word(X.most(x,y)) : S.Value}
  %Equal.sym(S.Value,S.binary(S.SignedLt{},S.Exact{},S.word(x),S.word(y)),S.bit(Nat.is_lt(x,y)),P.less(x,y,low,small)) : {S.choose(_,S.word(y),S.word(x)) == S.word(X.most(x,y)) : S.Value}
  chosen(Nat.is_lt(x,y),x,y)

def beyond(+n: Nat, +id: Nat, +few: P.Few(n), +small: P.Few(id)) ->
  {S.choose(S.binary(S.SignedLe{},S.Exact{},S.word(n),S.word(id)),M.following(S.word(id)),S.word(n)) == S.word(X.most(n,1n+id)) : S.Value}:
  %Equal.sym(S.Value,M.following(S.word(id)),S.word(1n+id),P.following(id,small)) : {S.choose(S.binary(S.SignedLe{},S.Exact{},S.word(n),S.word(id)),_,S.word(n)) == S.word(X.most(n,1n+id)) : S.Value}
  %Equal.sym(S.Value,S.binary(S.SignedLe{},S.Exact{},S.word(n),S.word(id)),S.bit(Nat.is_le(n,id)),P.least(n,id,P.low(n,few),P.low(id,small))) : {S.choose(_,S.word(1n+id),S.word(n)) == S.word(X.most(n,1n+id)) : S.Value}
  %before(n,id) : {S.choose(S.bit(_),S.word(1n+id),S.word(n)) == S.word(X.most(n,1n+id)) : S.Value}
  chosen(Nat.is_lt(n,1n+id),n,1n+id)

# The program computes the new length of the direct index in three steps.
def Half(+n: Nat) -> Data:
  {Z.high(31n,n) == False{} : Bool}

def wide(+n: Nat, half: Half(n)) -> P.Low(n):
  E.above(32n,31n,n,half)

def bound_to(+a: S.Value, +n: Nat, -f: @+v:S.Value -> S.Value, +goal: S.Value, same: {a == S.word(n) : S.Value}, rest: {f(S.word(n)) == goal : S.Value}) -> {S.bind(a,f) == goal : S.Value}:
  %Equal.sym(S.Value,a,S.word(n),same) : {S.bind(_,f) == goal : S.Value}
  rest

def reach(+r: S.Value, +n: Nat, +l: Nat, +id: Nat, +cap: S.Value, +c: Nat, +eq: {cap == S.word(c) : S.Value}, +low: Half(c), +few: P.Few(n), +some: P.Few(l), +small: P.Few(id), +goal: S.Value, f: @+v:S.Value -> S.Value,
          +nodes: {S.length(S.member(r,4n)) == S.word(n) : S.Value}, +direct: {S.length(S.member(r,7n)) == S.word(l) : S.Value},
          rest: {f(S.word(X.most(X.most(X.most(n,1n+id),Z.twice(l)),c))) == goal : S.Value}) ->
  {S.bind(S.length(S.member(r,4n)),+a =>
    S.bind(S.choose(S.binary(S.SignedLe{},S.Exact{},a,S.word(id)),M.following(S.word(id)),a),+b =>
      S.bind(S.choose(S.binary(S.SignedLt{},S.Exact{},b,M.double(r,7n)),M.double(r,7n),b),+c =>
        S.bind(S.choose(S.binary(S.SignedLt{},S.Exact{},c,cap),cap,c),f)))) == goal : S.Value}:
  +one = X.most(n,1n+id)
  +two = X.most(one,Z.twice(l))
  +half_one : Half(one) = limited(Nat.is_lt(n,1n+id),31n,n,1n+id,E.next(30n,n,few),P.successor(30n,id,small))
  +half_two : Half(two) = limited(Nat.is_lt(one,Z.twice(l)),31n,one,Z.twice(l),half_one,C.fits(l,some))
  %Equal.sym(S.Value,S.length(S.member(r,4n)),S.word(n),nodes) :
    {S.bind(_,+a =>
      S.bind(S.choose(S.binary(S.SignedLe{},S.Exact{},a,S.word(id)),M.following(S.word(id)),a),+b =>
        S.bind(S.choose(S.binary(S.SignedLt{},S.Exact{},b,M.double(r,7n)),M.double(r,7n),b),+c =>
          S.bind(S.choose(S.binary(S.SignedLt{},S.Exact{},c,cap),cap,c),f)))) == goal : S.Value}
  %Equal.sym(S.Value,S.choose(S.binary(S.SignedLe{},S.Exact{},S.word(n),S.word(id)),M.following(S.word(id)),S.word(n)),S.word(one),beyond(n,id,few,small)) :
    {S.bind(_,+b => S.bind(S.choose(S.binary(S.SignedLt{},S.Exact{},b,M.double(r,7n)),M.double(r,7n),b),+c =>
        S.bind(S.choose(S.binary(S.SignedLt{},S.Exact{},c,cap),cap,c),f))) == goal : S.Value}
  %Equal.sym(S.Value,S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(one),M.double(r,7n)),M.double(r,7n),S.word(one)),S.word(two),
      larger_of(S.word(one),M.double(r,7n),one,Z.twice(l),{==},C.scaled(S.length(S.member(r,7n)),l,Equal.sym(S.Value,S.length(S.member(r,7n)),S.word(l),direct),some),wide(one,half_one),wide(Z.twice(l),C.fits(l,some)))) :
    {S.bind(_,+c => S.bind(S.choose(S.binary(S.SignedLt{},S.Exact{},c,cap),cap,c),f)) == goal : S.Value}
  %Equal.sym(S.Value,S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(two),cap),cap,S.word(two)),S.word(X.most(two,c)),larger_of(S.word(two),cap,two,c,{==},eq,wide(two,half_two),wide(c,low))) :
    {S.bind(_,f) == goal : S.Value}
  rest

# The new length has a place for the id and stays below 2^31.
def fits(+n: Nat, +l: Nat, +id: Nat, +c: Nat, +low: Half(c), +few: P.Few(n), +some: P.Few(l), +small: P.Few(id)) -> Half(X.most(X.most(X.most(n,1n+id),Z.twice(l)),c)):
  +one = X.most(n,1n+id)
  +two = X.most(one,Z.twice(l))
  limited(Nat.is_lt(two,c),31n,two,c,
    limited(Nat.is_lt(one,Z.twice(l)),31n,one,Z.twice(l),limited(Nat.is_lt(n,1n+id),31n,n,1n+id,E.next(30n,n,few),P.successor(30n,id,small)),C.fits(l,some)),low)

def covers(+n: Nat, +l: Nat, +id: Nat, +c: Nat) -> {Nat.is_le(1n+id,X.most(X.most(X.most(n,1n+id),Z.twice(l)),c)) == True{} : Bool}:
  +one = X.most(n,1n+id)
  +two = X.most(one,Z.twice(l))
  N.ordered(1n+id,one,X.most(two,c),right(Nat.is_lt(n,1n+id),n,1n+id,{==}),
    N.ordered(one,two,X.most(two,c),left(Nat.is_lt(one,Z.twice(l)),one,Z.twice(l),{==}),left(Nat.is_lt(two,c),two,c,{==})))

# The append and the entry for a row that is new.
def after_store(+a: S.Value, +x: S.Atom, +id: S.Value, +row: S.Value, +goal: S.Value, same: {a == S.Good{x} : S.Value}, rest: {S.chain(M.append(S.Good{x},id),+r => M.finished(row,r)) == goal : S.Value}) ->
  {S.chain(a,+r => S.chain(M.append(r,id),+r => M.finished(row,r))) == goal : S.Value}:
  %Equal.sym(S.Value,a,S.Good{x},same) : {S.chain(_,+r => S.chain(M.append(r,id),+r => M.finished(row,r))) == goal : S.Value}
  rest

def unfolded(+r: S.Value, +id: S.Value, +n: Nat, same: {S.length(S.member(r,8n)) == S.word(n) : S.Value}) ->
  {M.placed(r,id) == S.chain(M.store(r,7n,id,S.word(n)),+r => S.chain(M.append(r,id),+r => M.finished(S.word(n),r))) : S.Value}:
  I.opened(S.length(S.member(r,8n)),S.Word{n},same,+row => S.chain(M.store(r,7n,id,row),+r => S.chain(M.append(r,id),+r => M.finished(row,r))))

def newer(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  X.record(nodes,slots,X.put(direct,id,1n+S.rows(extras)),X.added(extras,id),count)

def placed(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +few: P.Few(S.rows(extras)), +narrow: I.Narrow(id), +inside: {Nat.is_lt(id,S.rows(direct)) == True{} : Bool}) ->
  {M.placed(X.record(nodes,slots,direct,extras,count),S.word(id)) == M.finished(S.word(S.rows(extras)),newer(nodes,slots,direct,extras,count,id)) : S.Value}:
  +n = S.rows(extras)
  +r = X.record(nodes,slots,direct,extras,count)
  +t = X.put(direct,id,1n+n)
  +one = C.content(nodes,slots,t,extras,count)
  +two = C.content(nodes,slots,t,X.added(extras,id),count)
  +goal = M.finished(S.word(n),S.Good{two})
  %Equal.sym(S.Value,M.placed(r,S.word(id)),S.chain(M.store(r,7n,S.word(id),S.word(n)),+r => S.chain(M.append(r,S.word(id)),+r => M.finished(S.word(n),r))),unfolded(r,S.word(id),n,{==})) : {_ == goal : S.Value}
  after_store(M.store(r,7n,S.word(id),S.word(n)),one,S.word(id),S.word(n),goal,P.direct_stored(nodes,slots,direct,extras,count,id,n,few,inside),
    I.after_count(M.append(S.Good{one},S.word(id)),two,S.word(n),I.appended(nodes,slots,t,extras,count,id,narrow)))

# The direct index grows with zeros.
def enlarged(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +size: Nat,
             +small: P.Low(S.rows(direct)), +half: Half(size), +more: {Nat.is_lt(S.rows(direct),size) == True{} : Bool}) ->
  {M.larger(X.record(nodes,slots,direct,extras,count),7n,S.word(size)) == X.record(nodes,slots,X.longer(direct,size),extras,count) : S.Value}:
  +r = X.record(nodes,slots,direct,extras,count)
  +goal = X.record(nodes,slots,X.longer(direct,size),extras,count)
  %Equal.sym(S.Value,S.binary(S.SignedLt{},S.Exact{},S.word(S.rows(direct)),S.word(size)),S.bit(Nat.is_lt(S.rows(direct),size)),P.less(S.rows(direct),size,small,wide(size,half))) :
    {S.choose(_,S.update(S.apply(~S.resize,S.table(direct),S.apply(~S.pair,S.word(size),M.zero())),r,7n),r) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_lt(S.rows(direct),size),True{},more) :
    {S.choose(S.bit(_),S.update(S.apply(~S.resize,S.table(direct),S.apply(~S.pair,S.word(size),M.zero())),r,7n),r) == goal : S.Value}
  %Equal.sym(S.Value,S.apply(~S.resize,S.table(direct),S.apply(~S.pair,S.word(size),M.zero())),S.table(X.longer(direct,size)),P.resized(direct,size,E.next(31n,size,half),more)) :
    {S.update(_,r,7n) == goal : S.Value}
  {==}

def lengthened(+xs: List<&2,List<&2,Nat>>, +size: Nat, +more: {Nat.is_lt(S.rows(xs),size) == True{} : Bool}) -> {S.rows(X.longer(xs,size)) == size : Nat}:
  L.size([S.Scalar{0n}],xs,size,more)

def outside(xs: List<&2,List<&2,Nat>>, i: Nat, out: {Nat.is_lt(i,S.rows(xs)) == False{} : Bool}) -> {T.get(xs,i) == 0n : Nat}:
  match xs i:
    case Nil{} +j: H.none(j)
    case h <> t 0n: Empty.absurd({T.get(h <> t,0n) == 0n : Nat},E.conflict(Equal.sym(Bool,True{},False{},out)))
    case h <> t 1n+j: outside(t,j,out)

def stretched(b: Bool, +direct: List<&2,List<&2,Nat>>, +nodes: Nat, +id: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,b,direct,X.longer(direct,X.reach(nodes,S.rows(direct),id)))

# What the entry condition says when the id is not negative.
def Entry(b: Bool, +nodes: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat) -> Data:
  match b:
    case True{}: {Nat.is_le(T.get(direct,id),S.rows(extras)) == True{} : Bool}
    case False{}: +Sigma<P.Few(S.rows(nodes)), _ => P.Few(S.rows(direct))>

def compared(+r: S.Value, +id: Nat, +l: Nat, +b: Bool, +low: P.Low(id), +small: P.Low(l), +here: {S.length(S.member(r,7n)) == S.word(l) : S.Value}, +same: {Nat.is_lt(id,l) == b : Bool}) ->
  {S.binary(S.SignedLt{},S.Exact{},S.word(id),S.length(S.member(r,7n))) == S.bit(b) : S.Value}:
  %Equal.sym(S.Value,S.length(S.member(r,7n)),S.word(l),here) : {S.binary(S.SignedLt{},S.Exact{},S.word(id),_) == S.bit(b) : S.Value}
  %same : {S.binary(S.SignedLt{},S.Exact{},S.word(id),S.word(l)) == S.bit(_) : S.Value}
  P.less(id,l,low,small)

def picked(b: Bool, +c: S.Value, +x: S.Value, +y: S.Value, +goal: S.Value, +same: {c == S.bit(b) : S.Value}, rest: {Bool.pick(S.Value,b,x,y) == goal : S.Value}) -> {S.choose(c,x,y) == goal : S.Value}:
  %Equal.sym(S.Value,S.choose(c,x,y),Bool.pick(S.Value,b,x,y),I.shown(b,c,x,y,same)) : {_ == goal : S.Value}
  rest

def read(+a: S.Value, +e: Nat, +r: S.Value, +made: S.Value, +goal: S.Value, +found: {a == S.word(e) : S.Value}, +rest: {M.known(S.word(e),r,made) == goal : S.Value}) ->
  {S.bind(a,+entry => M.known(entry,r,made)) == goal : S.Value}:
  %Equal.sym(S.Value,a,S.word(e),found) : {S.bind(_,+entry => M.known(entry,r,made)) == goal : S.Value}
  rest

def lighter(+e: Nat, +n: Nat, le: {Nat.is_le(e,n) == True{} : Bool}, few: P.Few(n)) -> Half(e):
  Y.shrunk(31n,e,1n+n,%Equal.sym(Bool,Nat.is_lt(e,1n+n),Nat.is_le(e,n),before(e,n)) : {_ == True{} : Bool} le,P.successor(30n,n,few))

def continued(+r: S.Value, +x: S.Atom, +id: S.Value, +size: S.Value, +goal: S.Value, same: {M.larger(r,7n,size) == S.Good{x} : S.Value}, rest: {M.placed(S.Good{x},id) == goal : S.Value}) ->
  {S.chain(M.larger(r,7n,size),+r => M.placed(r,id)) == goal : S.Value}:
  %Equal.sym(S.Value,M.larger(r,7n,size),S.Good{x},same) : {S.chain(_,+r => M.placed(r,id)) == goal : S.Value}
  rest

# An id past the end of the direct index makes it longer.
def grown(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +c: Nat, +cap: S.Value, +eq: {cap == S.word(c) : S.Value}, +low: Half(c),
          +few: P.Few(S.rows(extras)), +small: P.Few(id), +narrow: I.Narrow(id), +out: {Nat.is_lt(id,S.rows(direct)) == False{} : Bool}, both: Entry(False{},nodes,direct,extras,id)) ->
  {S.bind(S.length(S.member(X.record(nodes,slots,direct,extras,count),4n)),+a =>
    S.bind(S.choose(S.binary(S.SignedLe{},S.Exact{},a,S.word(id)),M.following(S.word(id)),a),+b =>
      S.bind(S.choose(S.binary(S.SignedLt{},S.Exact{},b,M.double(X.record(nodes,slots,direct,extras,count),7n)),M.double(X.record(nodes,slots,direct,extras,count),7n),b),+c =>
        S.bind(S.choose(S.binary(S.SignedLt{},S.Exact{},c,cap),cap,c),+size => S.chain(M.larger(X.record(nodes,slots,direct,extras,count),7n,size),+r => M.placed(r,S.word(id))))))) ==
   M.finished(S.word(S.rows(extras)),newer(nodes,slots,X.longer(direct,X.most(X.most(X.most(S.rows(nodes),1n+id),Z.twice(S.rows(direct))),c)),extras,count,id)) : S.Value}:
  (+some,+short) = both
  +r = X.record(nodes,slots,direct,extras,count)
  +l = S.rows(direct)
  +size = X.most(X.most(X.most(S.rows(nodes),1n+id),Z.twice(l)),c)
  +long = X.longer(direct,size)
  +goal = M.finished(S.word(S.rows(extras)),newer(nodes,slots,long,extras,count,id))
  +inside : {Nat.is_lt(id,size) == True{} : Bool} = chained(id,1n+id,size,%Equal.sym(Bool,Nat.is_lt(id,1n+id),Nat.is_le(id,id),before(id,id)) : {_ == True{} : Bool} self(id),covers(S.rows(nodes),l,id,c))
  +more : {Nat.is_lt(l,size) == True{} : Bool} = R.under(l,id,size,past(id,l,out),inside)
  reach(r,S.rows(nodes),l,id,cap,c,eq,low,some,short,small,goal,+size => S.chain(M.larger(r,7n,size),+r => M.placed(r,S.word(id))),{==},{==},
    continued(r,C.content(nodes,slots,long,extras,count),S.word(id),S.word(size),goal,enlarged(nodes,slots,direct,extras,count,size,P.low(l,short),fits(S.rows(nodes),l,id,c,low,some,short,small),more),
      placed(nodes,slots,long,extras,count,id,few,narrow,%Equal.sym(Nat,S.rows(long),size,lengthened(direct,size,more)) : {Nat.is_lt(id,_) == True{} : Bool} inside)))

def outer(+direct: List<&2,List<&2,Nat>>, +id: Nat, +fresh: Nat, +r: S.Value, +new: S.Value, +out: {Nat.is_lt(id,S.rows(direct)) == False{} : Bool}) -> {M.finished(S.word(fresh),new) == X.answer(T.get(direct,id),fresh,r,new) : S.Value}:
  %Equal.sym(Nat,T.get(direct,id),0n,outside(direct,id,out)) : {M.finished(S.word(fresh),new) == X.answer(_,fresh,r,new) : S.Value}
  {==}

def branch(b: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
           +few: P.Few(S.rows(extras)), +small: P.Few(id), +narrow: I.Narrow(id), +same: {Nat.is_lt(id,S.rows(direct)) == b : Bool}, +entry: Entry(b,nodes,direct,extras,id)) ->
  {Bool.pick(S.Value,b,
      S.bind(S.apply(~S.column,S.member(X.record(nodes,slots,direct,extras,count),7n),S.apply(~S.pair,S.word(id),S.word(0n))),+entry => M.known(entry,X.record(nodes,slots,direct,extras,count),M.placed(X.record(nodes,slots,direct,extras,count),S.word(id)))),
      M.reach(X.record(nodes,slots,direct,extras,count),S.word(id),+size => S.chain(M.larger(X.record(nodes,slots,direct,extras,count),7n,size),+r => M.placed(r,S.word(id))))) ==
   X.answer(T.get(direct,id),S.rows(extras),X.record(nodes,slots,direct,extras,count),newer(nodes,slots,stretched(b,direct,S.rows(nodes),id),extras,count,id)) : S.Value}:
  match b:
    case True{}:
      +r = X.record(nodes,slots,direct,extras,count)
      +n = S.rows(extras)
      +e = T.get(direct,id)
      +new = newer(nodes,slots,direct,extras,count,id)
      read(S.apply(~S.column,S.table(direct),S.apply(~S.pair,S.word(id),S.word(0n))),e,r,M.placed(r,S.word(id)),X.answer(e,n,r,new),H.loaded(direct,S.word(id),id,{==},same),
        I.known(e,r,n,new,lighter(e,n,entry,few),M.placed(r,S.word(id)),placed(nodes,slots,direct,extras,count,id,few,narrow,same)))
    case False{}:
      +r = X.record(nodes,slots,direct,extras,count)
      +new = newer(nodes,slots,X.longer(direct,X.reach(S.rows(nodes),S.rows(direct),id)),extras,count,id)
      %outer(direct,id,S.rows(extras),r,new,same) :
        {M.reach(r,S.word(id),+size => S.chain(M.larger(r,7n,size),+r => M.placed(r,S.word(id)))) == _ : S.Value}
      grown(nodes,slots,direct,extras,count,id,64n,S.word(64n),{==},{==},few,small,narrow,same,entry)

# An id that is not negative finds its row in the direct index or gets a new one.
def indexed(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +b: Bool,
            +few: P.Few(S.rows(extras)), +small: P.Few(id), +low: P.Low(S.rows(direct)), +narrow: I.Narrow(id), +same: {Nat.is_lt(id,S.rows(direct)) == b : Bool}, +entry: Entry(b,nodes,direct,extras,id)) ->
  {M.indexed(X.record(nodes,slots,direct,extras,count),S.word(id)) ==
   X.answer(T.get(direct,id),S.rows(extras),X.record(nodes,slots,direct,extras,count),newer(nodes,slots,stretched(b,direct,S.rows(nodes),id),extras,count,id)) : S.Value}:
  +r = X.record(nodes,slots,direct,extras,count)
  picked(b,S.binary(S.SignedLt{},S.Exact{},S.word(id),S.length(S.member(r,7n))),
    S.bind(S.apply(~S.column,S.member(r,7n),S.apply(~S.pair,S.word(id),S.word(0n))),+entry => M.known(entry,r,M.placed(r,S.word(id)))),
    M.reach(r,S.word(id),+size => S.chain(M.larger(r,7n,size),+r => M.placed(r,S.word(id)))),
    X.answer(T.get(direct,id),S.rows(extras),r,newer(nodes,slots,stretched(b,direct,S.rows(nodes),id),extras,count,id)),
    compared(r,id,S.rows(direct),b,P.low(id,small),low,{==},same),
    branch(b,nodes,slots,direct,extras,count,id,few,small,narrow,same,entry))
