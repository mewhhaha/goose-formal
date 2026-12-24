import Base
import ./Bounds.bend as A
import ./Enlarge.bend as E
import ./NodeExtraModel.bend as M
import ./NodeExtras.bend as X
import ./NodeExtraRebuild.bend as R
import ./NodeExtraSearch.bend as Q
import ./NodeExtraSteps.bend as P
import ./NodeExtraTable.bend as N
import ./Residue.bend as D
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./ProbeTable.bend as T
import ./TypeSyncLoops.bend as H
import ./TypeSyncResult.bend as Y
import ./TypeSyncSize.bend as W

# Twice a small number.
def limited(+n: Nat, +low: P.Low(n), +fits: P.Low(Z.twice(n))) -> {S.product_fits(n,2n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      %Equal.sym(Bool,Z.high(63n,1n+p),False{},low) : {S.product_limit(63n,Bool.xor(_,False{}),Nat.mul(S.absolute(_,1n+p),2n)) == True{} : Bool}
      %Equal.sym(Bool,Z.high(63n,Z.twice(1n+p)),False{},fits) : {Bool.not(_) == True{} : Bool}
      {==}

def multiplied(+k: Nat, n: Nat, low: {Z.high(k,Z.twice(n)) == False{} : Bool}) -> {S.multiply(k,n,2n) == Z.twice(n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p: W.wrapped(k,Z.twice(1n+p),low)

def product(+n: Nat, +low: P.Low(n), +fits: P.Low(Z.twice(n))) ->
  {S.binary(S.SignedMul{False{}},S.Exact{},S.word(n),S.word(2n)) == S.word(Z.twice(n)) : S.Value}:
  %Equal.sym(Nat,S.multiply(64n,n,2n),Z.twice(n),multiplied(64n,n,E.next(63n,Z.twice(n),fits))) : {S.checked(S.product_fits(n,2n),_) == S.word(Z.twice(n)) : S.Value}
  %Equal.sym(Bool,S.product_fits(n,2n),True{},limited(n,low,fits)) : {S.checked(_,Z.twice(n)) == S.word(Z.twice(n)) : S.Value}
  {==}

def doubled(+n: Nat, +few: P.Few(n)) -> {S.binary(S.SignedMul{False{}},S.Exact{},S.word(n),S.word(2n)) == S.word(Z.twice(n)) : S.Value}:
  product(n,P.low(n,few),E.above(32n,31n,Z.twice(n),W.doubled(30n,n,few)))

# Fill a table of zeros up to a larger size.
def Slots(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat) -> S.Value:
  X.record(nodes,slots,direct,extras,count)

def larger(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +size: Nat,
           +small: P.Low(S.rows(slots)), +fits: {Z.high(31n,size) == False{} : Bool}, +more: {Nat.is_lt(S.rows(slots),size) == True{} : Bool}) ->
  {M.larger(X.record(nodes,slots,direct,extras,count),6n,S.word(size)) == X.record(nodes,X.longer(slots,size),direct,extras,count) : S.Value}:
  +r = X.record(nodes,slots,direct,extras,count)
  +goal = X.record(nodes,X.longer(slots,size),direct,extras,count)
  %Equal.sym(S.Value,S.binary(S.SignedLt{},S.Exact{},S.word(S.rows(slots)),S.word(size)),S.bit(Nat.is_lt(S.rows(slots),size)),P.less(S.rows(slots),size,small,E.above(32n,31n,size,fits))) :
    {S.choose(_,S.update(S.apply(~S.resize,S.table(slots),S.apply(~S.pair,S.word(size),M.zero())),r,6n),r) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_lt(S.rows(slots),size),True{},more) :
    {S.choose(S.bit(_),S.update(S.apply(~S.resize,S.table(slots),S.apply(~S.pair,S.word(size),M.zero())),r,6n),r) == goal : S.Value}
  %Equal.sym(S.Value,S.apply(~S.resize,S.table(slots),S.apply(~S.pair,S.word(size),M.zero())),S.table(X.longer(slots,size)),P.resized(slots,size,E.next(31n,size,fits),more)) :
    {S.update(_,r,6n) == goal : S.Value}
  {==}

# Removing the old entries leaves as many zeros.
def cleared(+nodes: List<&2,List<&2,Nat>>, +h: List<&2,Nat>, +t: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
            +few: P.Few(1n+S.rows(t))) ->
  {M.cleared(X.record(nodes,h <> t,direct,extras,count)) == X.record(nodes,X.zeros(1n+S.rows(t)),direct,extras,count) : S.Value}:
  +n : Nat = 1n+S.rows(t)
  +r = X.record(nodes,h <> t,direct,extras,count)
  +goal = X.record(nodes,X.zeros(n),direct,extras,count)
  %Equal.sym(S.Value,S.binary(S.SignedLt{},S.Exact{},S.word(0n),S.word(n)),S.bit(True{}),P.less(0n,n,{==},P.low(n,few))) :
    {S.choose(_,S.update(S.apply(~S.resize,S.table([]),S.apply(~S.pair,S.word(n),M.zero())),r,6n),r) == goal : S.Value}
  %Equal.sym(S.Value,S.apply(~S.resize,S.table([]),S.apply(~S.pair,S.word(n),M.zero())),S.table(X.zeros(n)),P.resized([],n,E.above(2n,30n,n,few),{==})) :
    {S.update(_,r,6n) == goal : S.Value}
  {==}

def grown(+n: Nat, +size: Nat, +more: {Nat.is_lt(n,size) == True{} : Bool}) -> {X.longer(X.zeros(n),size) == X.zeros(size) : List<&2,List<&2,Nat>>}:
  %Equal.sym(Nat,S.rows(X.zeros(n)),n,E.repeated(n,[S.Scalar{0n}])) : {S.join_rows(X.zeros(n),X.zeros(S.shortfall(_,size))) == X.zeros(size) : List<&2,List<&2,Nat>>}
  %Equal.sym(List<&2,List<&2,Nat>>,S.join_rows(X.zeros(n),X.zeros(S.shortfall(n,size))),X.zeros(Nat.add(n,S.shortfall(n,size))),P.zeros_join(n,S.shortfall(n,size))) :
    {_ == X.zeros(size) : List<&2,List<&2,Nat>>}
  %Equal.sym(Nat,Nat.add(n,S.shortfall(n,size)),size,E.filled(n,size,more)) : {X.zeros(_) == X.zeros(size) : List<&2,List<&2,Nat>>}
  {==}

def enlarged(+nodes: List<&2,List<&2,Nat>>, +n: Nat, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +size: Nat,
             +small: P.Low(n), +fits: {Z.high(31n,size) == False{} : Bool}, +more: {Nat.is_lt(n,size) == True{} : Bool}) ->
  {M.larger(X.record(nodes,X.zeros(n),direct,extras,count),6n,S.word(size)) == X.record(nodes,X.zeros(size),direct,extras,count) : S.Value}:
  +same = E.repeated(n,[S.Scalar{0n}])
  %grown(n,size,more) : {M.larger(X.record(nodes,X.zeros(n),direct,extras,count),6n,S.word(size)) == X.record(nodes,_,direct,extras,count) : S.Value}
  larger(nodes,X.zeros(n),direct,extras,count,size,
    %Equal.sym(Nat,S.rows(X.zeros(n)),n,same) : P.Low(_) small,fits,
    %Equal.sym(Nat,S.rows(X.zeros(n)),n,same) : {Nat.is_lt(_,size) == True{} : Bool} more)

def more(n: Nat) -> {Nat.is_lt(1n+n,Z.twice(1n+n)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k:
      +k = k
      Y.later(1n+k,Z.twice(1n+k),more(k))

def refilled(+checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +same: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
             +few: P.Few(S.rows(extras)), +before: R.Kept(w,slots,S.rows(extras),P.ahead(S.rows(extras),extras,0n))) ->
  {M.refilled(checked,X.record(nodes,slots,direct,extras,count)) == X.record(nodes,X.rehash(S.rows(extras),h,slots,extras,0n),direct,extras,count) : S.Value}:
  +r = X.record(nodes,slots,direct,extras,count)
  %Equal.sym(S.Value,M.rounds(1n+S.rows(extras),checked,r,S.word(0n)),X.record(nodes,X.rehash(S.rows(extras),h,slots,extras,0n),direct,extras,count),
      R.rounds(S.rows(extras),w,depth,checked,h,same,nodes,slots,direct,extras,count,0n,few,A.right_zero(S.rows(extras)),before)) :
    {S.chain(_,+r => r) == X.record(nodes,X.rehash(S.rows(extras),h,slots,extras,0n),direct,extras,count) : S.Value}
  {==}

# An empty table with room for every negative row.
def fresh(+w: Nat, +depth: R.Depth(w), +c: Nat, +count: Nat, +left: Nat, power: {S.power_of_two(63n,c) == True{} : Bool}, room: {Nat.is_lt(left,c) == True{} : Bool}) ->
  R.Kept(w,X.zeros(c),count,left):
  (%Equal.sym(Nat,w,63n,depth) : {S.power_of_two(_,S.rows(X.zeros(c))) == True{} : Bool}
   %Equal.sym(Nat,S.rows(X.zeros(c)),c,E.repeated(c,[S.Scalar{0n}])) : {S.power_of_two(63n,_) == True{} : Bool}
   power,
   (N.blank(c,count),
    %Equal.sym(Nat,S.rows(X.zeros(c)),c,E.repeated(c,[S.Scalar{0n}])) : {Nat.is_lt(Nat.add(left,N.used(X.zeros(c))),_) == True{} : Bool}
    %Equal.sym(Nat,N.used(X.zeros(c)),0n,N.unused(c)) : {Nat.is_lt(Nat.add(left,_),c) == True{} : Bool}
    %Equal.sym(Nat,Nat.add(left,0n),left,A.right_zero(left)) : {Nat.is_lt(_,c) == True{} : Bool}
    room))

def widened(+d: Nat, +n: Nat, low: {Z.high(d,n) == False{} : Bool}, ok: {S.power_of_two(1n+d,n) == True{} : Bool}) -> {S.power_of_two(1n+d,Z.twice(n)) == True{} : Bool}:
  N.doubled(d,n,N.lower(d,n,low,ok))

# Every length is a power of two, except that the first table has no slot.
def Shaped(n: Nat) -> Data:
  match n:
    case 0n: {True{} == True{} : Bool}
    case 1n+ +k: {S.power_of_two(63n,1n+k) == True{} : Bool}

def powers(n: Nat, few: P.Few(n), shaped: Shaped(n)) -> {S.power_of_two(63n,X.capacity(n)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +k: widened(62n,1n+k,E.above(32n,30n,1n+k,few),shaped)

# What a rebuild of the table needs.
def Room(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>) -> Data:
  +Sigma<P.Few(S.rows(slots)), _ => +Sigma<Shaped(S.rows(slots)), _ => {Nat.is_lt(S.negative_rows(extras,0n),X.capacity(S.rows(slots))) == True{} : Bool}>>

def started(+w: Nat, +depth: R.Depth(w), +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, room: Room(slots,extras)) ->
  R.Kept(w,X.zeros(X.capacity(S.rows(slots))),S.rows(extras),P.ahead(S.rows(extras),extras,0n)):
  (+few,(+shaped,+free)) = room
  fresh(w,depth,X.capacity(S.rows(slots)),S.rows(extras),P.ahead(S.rows(extras),extras,0n),powers(S.rows(slots),few,shaped),
    %Equal.sym(Nat,P.ahead(S.rows(extras),extras,0n),S.negative_rows(extras,0n),P.totalled(extras)) : {Nat.is_lt(_,X.capacity(S.rows(slots))) == True{} : Bool}
    free)

# Rewrite one operand and leave the product folded.
def scaled(+a: S.Value, +n: Nat, same: {S.word(n) == a : S.Value}, few: P.Few(n)) ->
  {S.binary(S.SignedMul{False{}},S.Exact{},a,S.word(2n)) == S.word(Z.twice(n)) : S.Value}:
  %same : {S.binary(S.SignedMul{False{}},S.Exact{},_,S.word(2n)) == S.word(Z.twice(n)) : S.Value}
  doubled(n,few)

def otherwise(+c: S.Value, +x: S.Value, +y: S.Value, +z: S.Value, no: {S.bit(False{}) == c : S.Value}, same: {y == z : S.Value}) -> {S.choose(c,x,y) == z : S.Value}:
  %no : {S.choose(_,x,y) == z : S.Value}
  same

def nonzero(+a: S.Value, +k: Nat, same: {S.word(1n+k) == a : S.Value}) -> {S.bit(False{}) == S.binary(S.Eq{},S.Exact{},a,S.word(0n)) : S.Value}:
  %same : {S.bit(False{}) == S.binary(S.Eq{},S.Exact{},_,S.word(0n)) : S.Value}
  {==}

def capacity(+a: S.Value, +k: Nat, +same: {S.word(1n+k) == a : S.Value}, +small: P.Few(1n+k)) -> {M.sized(a) == S.word(Z.twice(1n+k)) : S.Value}:
  otherwise(S.binary(S.Eq{},S.Exact{},a,S.word(0n)),S.word(32n),S.binary(S.SignedMul{False{}},S.Exact{},a,S.word(2n)),S.word(Z.twice(1n+k)),nonzero(a,k,same),
    scaled(a,1n+k,same,small))

def resumed(+checked: Bool, +r: S.Value, +a: S.Value, +b: S.Value, +goal: S.Value, same: {a == b : S.Value}, rest: {M.rebuild(checked,r,b) == goal : S.Value}) ->
  {M.rebuild(checked,r,a) == goal : S.Value}:
  %Equal.sym(S.Value,a,b,same) : {M.rebuild(checked,r,_) == goal : S.Value}
  rest

def content(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat) -> S.Atom:
  S.Field{4n,S.Table{nodes},S.Field{6n,S.Table{slots},S.Field{7n,S.Table{direct},S.Field{8n,S.Table{extras},S.Field{9n,S.Word{count},S.EmptyRecord{}}}}}}

def begun(+checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +same: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +size: Nat,
          +few: P.Few(S.rows(extras)), +before: R.Kept(w,X.zeros(size),S.rows(extras),P.ahead(S.rows(extras),extras,0n))) ->
  {M.refilled(checked,S.Good{content(nodes,X.zeros(size),direct,extras,count)}) == X.record(nodes,X.refill(h,size,extras),direct,extras,count) : S.Value}:
  refilled(checked,w,depth,h,same,nodes,X.zeros(size),direct,extras,count,few,before)

# The first two steps make the new table and the third one fills it.
def made(+checked: Bool, +size: Nat, +y: S.Atom, +goal: S.Value, +b: S.Value, two: {b == S.Good{y} : S.Value}, three: {M.refilled(checked,S.Good{y}) == goal : S.Value}) ->
  {S.chain(b,+r => M.refilled(checked,r)) == goal : S.Value}:
  %Equal.sym(S.Value,b,S.Good{y},two) : {S.chain(_,+r => M.refilled(checked,r)) == goal : S.Value}
  three

def stepped(+checked: Bool, +r: S.Value, +size: Nat, +x: S.Atom, +y: S.Atom, +goal: S.Value, one: {M.cleared(r) == S.Good{x} : S.Value},
            two: {M.larger(S.Good{x},6n,S.word(size)) == S.Good{y} : S.Value}, three: {M.refilled(checked,S.Good{y}) == goal : S.Value}) ->
  {M.rebuild(checked,r,S.word(size)) == goal : S.Value}:
  %Equal.sym(S.Value,M.cleared(r),S.Good{x},one) : {S.chain(_,+r => S.chain(M.larger(r,6n,S.word(size)),+r => M.refilled(checked,r))) == goal : S.Value}
  made(checked,size,y,goal,M.larger(S.Good{x},6n,S.word(size)),two,three)

def empty(+checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +same: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
          +few: P.Few(S.rows(extras)), +before: R.Kept(w,X.zeros(32n),S.rows(extras),P.ahead(S.rows(extras),extras,0n))) ->
  {M.rebuild(checked,X.record(nodes,[],direct,extras,count),S.word(32n)) == X.record(nodes,X.refill(h,32n,extras),direct,extras,count) : S.Value}:
  stepped(checked,X.record(nodes,[],direct,extras,count),32n,content(nodes,[],direct,extras,count),content(nodes,X.zeros(32n),direct,extras,count),
    X.record(nodes,X.refill(h,32n,extras),direct,extras,count),{==},larger(nodes,[],direct,extras,count,32n,{==},{==},{==}),
    begun(checked,w,depth,h,same,nodes,direct,extras,count,32n,few,before))

def counted(+nodes: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, +t: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
            +small: P.Few(1n+S.rows(t))) -> {M.sized(S.length(S.member(X.record(nodes,row <> t,direct,extras,count),6n))) == S.word(Z.twice(1n+S.rows(t))) : S.Value}:
  capacity(S.length(S.member(X.record(nodes,row <> t,direct,extras,count),6n)),S.rows(t),{==},small)

def fits(+n: Nat, small: P.Few(n)) -> {Z.high(31n,Z.twice(n)) == False{} : Bool}:
  W.doubled(30n,n,small)

def spread(+nodes: List<&2,List<&2,Nat>>, +n: Nat, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +small: P.Few(n),
           +more: {Nat.is_lt(n,Z.twice(n)) == True{} : Bool}) ->
  {M.larger(X.record(nodes,X.zeros(n),direct,extras,count),6n,S.word(Z.twice(n))) == X.record(nodes,X.zeros(Z.twice(n)),direct,extras,count) : S.Value}:
  enlarged(nodes,n,direct,extras,count,Z.twice(n),P.low(n,small),fits(n,small),more)

# Unfold the rebuild while its record is a variable.
def unfolded(+checked: Bool, +r: S.Value) -> {M.rebuilt(checked,r) == M.rebuild(checked,r,M.sized(S.length(S.member(r,6n)))) : S.Value}:
  {==}

def full(+checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +same: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, +t: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
         +few: P.Few(S.rows(extras)), +small: P.Few(1n+S.rows(t)), +before: R.Kept(w,X.zeros(Z.twice(1n+S.rows(t))),S.rows(extras),P.ahead(S.rows(extras),extras,0n))) ->
  {M.rebuilt(checked,X.record(nodes,row <> t,direct,extras,count)) ==
   X.record(nodes,X.refill(h,Z.twice(1n+S.rows(t)),extras),direct,extras,count) : S.Value}:
  +n : Nat = 1n+S.rows(t)
  +r = X.record(nodes,row <> t,direct,extras,count)
  +goal = X.record(nodes,X.refill(h,Z.twice(1n+S.rows(t)),extras),direct,extras,count)
  %Equal.sym(S.Value,M.rebuilt(checked,r),M.rebuild(checked,r,M.sized(S.length(S.member(r,6n)))),unfolded(checked,r)) : {_ == goal : S.Value}
  resumed(checked,r,M.sized(S.length(S.member(r,6n))),S.word(Z.twice(1n+S.rows(t))),goal,counted(nodes,row,t,direct,extras,count,small),
    stepped(checked,r,Z.twice(1n+S.rows(t)),content(nodes,X.zeros(n),direct,extras,count),content(nodes,X.zeros(Z.twice(n)),direct,extras,count),goal,
      cleared(nodes,row,t,direct,extras,count,small),
      spread(nodes,n,direct,extras,count,small,more(S.rows(t))),
      begun(checked,w,depth,h,same,nodes,direct,extras,count,Z.twice(1n+S.rows(t)),few,before)))

def from_full(+checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +row: List<&2,Nat>, +t: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
              +size: Nat, +same: {Z.twice(1n+S.rows(t)) == size : Nat}, +few: P.Few(S.rows(extras)), +small: P.Few(1n+S.rows(t)), +before: R.Kept(w,X.zeros(size),S.rows(extras),P.ahead(S.rows(extras),extras,0n))) ->
  {M.rebuilt(checked,X.record(nodes,row <> t,direct,extras,count)) == X.record(nodes,X.refill(h,size,extras),direct,extras,count) : S.Value}:
  %same : {M.rebuilt(checked,X.record(nodes,row <> t,direct,extras,count)) == X.record(nodes,X.refill(h,_,extras),direct,extras,count) : S.Value}
  full(checked,w,depth,h,hash,nodes,row,t,direct,extras,count,few,small,
    %Equal.sym(Nat,Z.twice(1n+S.rows(t)),size,same) : R.Kept(w,X.zeros(_),S.rows(extras),P.ahead(S.rows(extras),extras,0n)) before)

def from_empty(+checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
               +size: Nat, +same: {32n == size : Nat}, +few: P.Few(S.rows(extras)), +before: R.Kept(w,X.zeros(size),S.rows(extras),P.ahead(S.rows(extras),extras,0n))) ->
  {M.rebuilt(checked,X.record(nodes,[],direct,extras,count)) == X.record(nodes,X.refill(h,size,extras),direct,extras,count) : S.Value}:
  %same : {M.rebuilt(checked,X.record(nodes,[],direct,extras,count)) == X.record(nodes,X.refill(h,_,extras),direct,extras,count) : S.Value}
  empty(checked,w,depth,h,hash,nodes,direct,extras,count,few,
    %Equal.sym(Nat,32n,size,same) : R.Kept(w,X.zeros(_),S.rows(extras),P.ahead(S.rows(extras),extras,0n)) before)

# The size is a variable, so that comparing two tables stays cheap.
def resized(+checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
            +size: Nat, +same: {X.capacity(S.rows(slots)) == size : Nat}, +few: P.Few(S.rows(extras)), +small: P.Few(S.rows(slots)), +before: R.Kept(w,X.zeros(size),S.rows(extras),P.ahead(S.rows(extras),extras,0n))) ->
  {M.rebuilt(checked,X.record(nodes,slots,direct,extras,count)) == X.record(nodes,X.refill(h,size,extras),direct,extras,count) : S.Value}:
  match slots:
    case Nil{}: from_empty(checked,w,depth,h,hash,nodes,direct,extras,count,size,same,few,before)
    case +row <> +t: from_full(checked,w,depth,h,hash,nodes,row,t,direct,extras,count,size,same,few,small,before)

def rebuilt(+checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
            +few: P.Few(S.rows(extras)), +small: P.Few(S.rows(slots)), +before: R.Kept(w,X.zeros(X.capacity(S.rows(slots))),S.rows(extras),P.ahead(S.rows(extras),extras,0n))) ->
  {M.rebuilt(checked,X.record(nodes,slots,direct,extras,count)) == X.record(nodes,X.rebuilt(h,slots,extras),direct,extras,count) : S.Value}:
  resized(checked,w,depth,h,hash,nodes,slots,direct,extras,count,X.capacity(S.rows(slots)),{==},few,small,before)

# The finished table still has every property.
def filled(n: Nat, +w: Nat, +h: X.Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +i: Nat, +few: P.Few(S.rows(extras)),
           +sum: {Nat.add(n,i) == S.rows(extras) : Nat}, +before: R.Kept(w,slots,S.rows(extras),P.ahead(n,extras,i))) ->
  R.Kept(w,X.rehash(n,h,slots,extras,i),S.rows(extras),0n):
  match n:
    case 0n: before
    case 1n+ +k:
      +row = H.before(k,i,S.rows(extras),sum)
      filled(k,w,h,X.enter(h,slots,extras,i),extras,1n+i,few,H.next(k,i,S.rows(extras),sum),
        R.kept(Z.high(31n,T.get(extras,i)),w,h,slots,extras,i,P.ahead(k,extras,1n+i),Y.shrunk(30n,i,S.rows(extras),row,few),row,{==},before))

def after(+w: Nat, +h: X.Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +few: P.Few(S.rows(extras)),
          +before: R.Kept(w,X.zeros(X.capacity(S.rows(slots))),S.rows(extras),P.ahead(S.rows(extras),extras,0n))) -> R.Kept(w,X.rebuilt(h,slots,extras),S.rows(extras),0n):
  filled(S.rows(extras),w,h,X.zeros(X.capacity(S.rows(slots))),extras,0n,few,A.right_zero(S.rows(extras)),before)
