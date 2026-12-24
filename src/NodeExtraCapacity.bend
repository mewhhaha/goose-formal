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

def multiplied(n: Nat, low: {Z.high(64n,Z.twice(n)) == False{} : Bool}) -> {S.multiply(64n,n,2n) == Z.twice(n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p: W.wrapped(64n,Z.twice(1n+p),low)

def product(+n: Nat, +low: P.Low(n), +fits: P.Low(Z.twice(n))) ->
  {S.binary(S.SignedMul{False{}},S.Exact{},S.word(n),S.word(2n)) == S.word(Z.twice(n)) : S.Value}:
  %Equal.sym(Nat,S.multiply(64n,n,2n),Z.twice(n),multiplied(n,E.next(63n,Z.twice(n),fits))) : {S.checked(S.product_fits(n,2n),_) == S.word(Z.twice(n)) : S.Value}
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
  +n = 1n+S.rows(t)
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
      Y.later(1n+k,1n+Z.twice(1n+k),Y.later(1n+k,Z.twice(1n+k),more(k)))

def refilled(+checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +same: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
             +few: P.Few(S.rows(extras)), +before: R.Kept(w,slots,S.rows(extras),P.ahead(S.rows(extras),extras,0n))) ->
  {M.refilled(checked,X.record(nodes,slots,direct,extras,count)) == X.record(nodes,X.rehash(S.rows(extras),h,slots,extras,0n),direct,extras,count) : S.Value}:
  +r = X.record(nodes,slots,direct,extras,count)
  %Equal.sym(S.Value,M.rounds(1n+S.rows(extras),checked,r,S.word(0n)),X.record(nodes,X.rehash(S.rows(extras),h,slots,extras,0n),direct,extras,count),
      R.rounds(S.rows(extras),w,depth,checked,h,same,nodes,slots,direct,extras,count,0n,few,A.right_zero(S.rows(extras)),before)) :
    {S.chain(_,+r => r) == X.record(nodes,X.rehash(S.rows(extras),h,slots,extras,0n),direct,extras,count) : S.Value}
  {==}
