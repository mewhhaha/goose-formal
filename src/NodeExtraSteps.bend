import Base
import ./BitmapMath.bend as A
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./Groups.bend as D
import ./NodeExtraModel.bend as M
import ./NodeExtras.bend as X
import ./NodeExtraTable.bend as N
import ./ProbeTable.bend as T
import ./RootKeys.bend as K
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeSyncResult.bend as Y
import ./TypeSyncSize.bend as W

# A number below 2^30. All lengths and the count are this small.
def Few(+n: Nat) -> Data:
  {Z.high(30n,n) == False{} : Bool}

def Low(+n: Nat) -> Data:
  {Z.high(63n,n) == False{} : Bool}

def low(+n: Nat, few: Few(n)) -> Low(n):
  E.above(33n,30n,n,few)

def odd_half(n: Nat) -> {B.half(1n+Z.twice(n)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+k:
      +k = k
      %Equal.sym(Nat,B.half(1n+Z.twice(k)),k,odd_half(k)) : {1n+_ == 1n+k : Nat} {==}

def odd_high(+k: Nat, +n: Nat) -> {Z.high(1n+k,1n+Z.twice(n)) == Z.high(k,n) : Bool}:
  %D.division(1n+Z.twice(n)) : {Z.high(k,_) == Z.high(k,n) : Bool}
  %Equal.sym(Nat,B.half(1n+Z.twice(n)),n,odd_half(n)) : {Z.high(k,_) == Z.high(k,n) : Bool}
  {==}

def exceeds(n: Nat) -> {Nat.is_lt(1n+n,2n+Z.twice(n)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k:
      +k = k
      Y.later(1n+k,2n+Z.twice(k),exceeds(k))

# One more than a number below 2^k is below 2^(k+1).
def successor(+k: Nat, n: Nat, few: {Z.high(k,n) == False{} : Bool}) -> {Z.high(1n+k,1n+n) == False{} : Bool}:
  match n:
    case 0n: N.unsigned_zero(k)
    case 1n+ +m:
      Y.shrunk(1n+k,2n+m,3n+Z.twice(m),exceeds(m),
        %Equal.sym(Bool,Z.high(1n+k,1n+Z.twice(1n+m)),Z.high(k,1n+m),odd_high(k,1n+m)) : {_ == False{} : Bool}
        few)

def following(+n: Nat, +few: Few(n)) -> {M.following(S.word(n)) == S.word(1n+n) : S.Value}:
  A.increment(n,E.below(32n,n,E.above(2n,30n,n,few)))

def narrow(+x: Nat, +ok: {Z.high(31n,x) == False{} : Bool}) -> {S.cast32(S.Exact{},S.word(x)) == S.word(x) : S.Value}:
  %Equal.sym(Bool,Z.high(31n,x),False{},ok) :
    {S.within(Bool.or(Bool.not(_),Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)),S.word(B.low(32n,x))) == S.word(x) : S.Value}
  %Equal.sym(Nat,B.low(32n,x),x,E.bits(32n,x,E.next(31n,x,ok))) : {S.word(_) == S.word(x) : S.Value}
  {==}

def number(+n: Nat, +few: Few(n)) -> {M.number(S.word(n)) == S.word(1n+n) : S.Value}:
  %Equal.sym(S.Value,M.following(S.word(n)),S.word(1n+n),following(n,few)) : {S.cast32(S.Exact{},_) == S.word(1n+n) : S.Value}
  narrow(1n+n,successor(30n,n,few))

def less(+a: Nat, +b: Nat, x: Low(a), y: Low(b)) -> {S.binary(S.SignedLt{},S.Exact{},S.word(a),S.word(b)) == S.bit(Nat.is_lt(a,b)) : S.Value}:
  %Equal.sym(Cmp,Z.compare(a,b),Nat.cmp(a,b),W.unsigned(a,b,x,y)) : {S.bit(Cmp.is_lt(_)) == S.bit(Nat.is_lt(a,b)) : S.Value} {==}

def least(+a: Nat, +b: Nat, x: Low(a), y: Low(b)) -> {S.binary(S.SignedLe{},S.Exact{},S.word(a),S.word(b)) == S.bit(Nat.is_le(a,b)) : S.Value}:
  %Equal.sym(Cmp,Z.compare(a,b),Nat.cmp(a,b),W.unsigned(a,b,x,y)) : {S.bit(Cmp.is_le(_)) == S.bit(Nat.is_le(a,b)) : S.Value} {==}

def at_least(c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def most(+a: Nat, +b: Nat, x: Low(a), y: Low(b)) -> {S.binary(S.SignedGe{},S.Exact{},S.word(a),S.word(b)) == S.bit(Bool.not(Nat.is_lt(a,b))) : S.Value}:
  %Equal.sym(Cmp,Z.compare(a,b),Nat.cmp(a,b),W.unsigned(a,b,x,y)) : {S.bit(Cmp.is_ge(_)) == S.bit(Bool.not(Nat.is_lt(a,b))) : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Nat.cmp(a,b)),Bool.not(Nat.is_lt(a,b)),at_least(Nat.cmp(a,b))) : {S.bit(_) == S.bit(Bool.not(Nat.is_lt(a,b))) : S.Value} {==}

# Storing into an existing row.
def rewritten(xs: List<&2,List<&2,Nat>>, i: Nat, +v: Nat, inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {S.set_row(xs,i,0n,v) == S.table(X.put(xs,i,v)) : S.Value}:
  match xs i:
    case Nil{} 0n: Empty.absurd({S.set_row([],0n,0n,v) == S.table(X.put([],0n,v)) : S.Value},E.conflict(inside))
    case Nil{} 1n+ +j: Empty.absurd({S.set_row([],1n+j,0n,v) == S.table(X.put([],1n+j,v)) : S.Value},E.conflict(inside))
    case h <> t 0n: {==}
    case +h <> +t 1n+n:
      +n = n
      %Equal.sym(S.Value,S.set_row(t,n,0n,v),S.table(X.put(t,n,v)),rewritten(t,n,v,inside)) : {S.prepend_row(h,_) == S.table(h <> X.put(t,n,v)) : S.Value}
      {==}

def slot_stored(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
                +j: Nat, +n: Nat, +few: Few(n), inside: {Nat.is_lt(j,S.rows(slots)) == True{} : Bool}) ->
  {M.store(X.record(nodes,slots,direct,extras,count),6n,S.word(j),S.word(n)) == X.record(nodes,X.put(slots,j,1n+n),direct,extras,count) : S.Value}:
  +r = X.record(nodes,slots,direct,extras,count)
  %Equal.sym(S.Value,M.number(S.word(n)),S.word(1n+n),number(n,few)) :
    {S.update(S.apply(~S.revise,S.table(slots),S.apply(~S.pair,S.word(j),S.apply(~S.pair,S.word(0n),_))),r,6n) == X.record(nodes,X.put(slots,j,1n+n),direct,extras,count) : S.Value}
  %Equal.sym(S.Value,S.set_row(slots,j,0n,1n+n),S.table(X.put(slots,j,1n+n)),rewritten(slots,j,1n+n,inside)) :
    {S.update(_,r,6n) == X.record(nodes,X.put(slots,j,1n+n),direct,extras,count) : S.Value}
  {==}

def direct_stored(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat,
                  +j: Nat, +n: Nat, +few: Few(n), inside: {Nat.is_lt(j,S.rows(direct)) == True{} : Bool}) ->
  {M.store(X.record(nodes,slots,direct,extras,count),7n,S.word(j),S.word(n)) == X.record(nodes,slots,X.put(direct,j,1n+n),extras,count) : S.Value}:
  +r = X.record(nodes,slots,direct,extras,count)
  %Equal.sym(S.Value,M.number(S.word(n)),S.word(1n+n),number(n,few)) :
    {S.update(S.apply(~S.revise,S.table(direct),S.apply(~S.pair,S.word(j),S.apply(~S.pair,S.word(0n),_))),r,7n) == X.record(nodes,slots,X.put(direct,j,1n+n),extras,count) : S.Value}
  %Equal.sym(S.Value,S.set_row(direct,j,0n,1n+n),S.table(X.put(direct,j,1n+n)),rewritten(direct,j,1n+n,inside)) :
    {S.update(_,r,7n) == X.record(nodes,slots,X.put(direct,j,1n+n),extras,count) : S.Value}
  {==}

# The negative rows among the n rows from row i on.
def ahead(n: Nat, +extras: List<&2,List<&2,Nat>>, +i: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+k: Nat.add(Bool.pick(Nat,Z.high(31n,T.get(extras,i)),1n,0n),ahead(k,extras,1n+i))

def shifted(n: Nat, +h: List<&2,Nat>, +t: List<&2,List<&2,Nat>>, +i: Nat) -> {ahead(n,h <> t,1n+i) == ahead(n,t,i) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %Equal.sym(Nat,ahead(k,h <> t,2n+i),ahead(k,t,1n+i),shifted(k,h,t,1n+i)) :
        {Nat.add(Bool.pick(Nat,Z.high(31n,T.get(t,i)),1n,0n),_) == ahead(1n+k,t,i) : Nat}
      {==}

def totalled(extras: List<&2,List<&2,Nat>>) -> {ahead(S.rows(extras),extras,0n) == S.negative_rows(extras,0n) : Nat}:
  match extras:
    case Nil{}: {==}
    case +h <> +t:
      %Equal.sym(Nat,ahead(S.rows(t),h <> t,1n),ahead(S.rows(t),t,0n),shifted(S.rows(t),h,t,0n)) :
        {Nat.add(Bool.pick(Nat,Z.high(31n,S.cell(h,0n)),1n,0n),_) == S.negative_rows(h <> t,0n) : Nat}
      %Equal.sym(Nat,ahead(S.rows(t),t,0n),S.negative_rows(t,0n),totalled(t)) :
        {Nat.add(Bool.pick(Nat,Z.high(31n,S.cell(h,0n)),1n,0n),_) == S.negative_rows(h <> t,0n) : Nat}
      {==}

# Zeros joined to zeros.
def zeros_join(a: Nat, +b: Nat) -> {S.join_rows(X.zeros(a),X.zeros(b)) == X.zeros(Nat.add(a,b)) : List<&2,List<&2,Nat>>}:
  match a:
    case 0n: {==}
    case 1n+k:
      +k = k
      %Equal.sym(List<&2,List<&2,Nat>>,S.join_rows(X.zeros(k),X.zeros(b)),X.zeros(Nat.add(k,b)),zeros_join(k,b)) :
        {[0n] <> _ == [0n] <> X.zeros(Nat.add(k,b)) : List<&2,List<&2,Nat>>}
      {==}

# A resize to a small length fills up to it with zeros.
def resized(+xs: List<&2,List<&2,Nat>>, +size: Nat, +wide: {Z.high(32n,size) == False{} : Bool}, +more: {Nat.is_lt(S.rows(xs),size) == True{} : Bool}) ->
  {S.apply(~S.resize,S.table(xs),S.apply(~S.pair,S.word(size),M.zero())) == S.table(X.longer(xs,size)) : S.Value}:
  %Equal.sym(Bool,Z.high(32n,size),False{},wide) : {S.within(Bool.and(Bool.not(_),Nat.is_lt(S.rows(xs),size)),S.table(X.longer(xs,size))) == S.table(X.longer(xs,size)) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(S.rows(xs),size),True{},more) : {S.within(_,S.table(X.longer(xs,size))) == S.table(X.longer(xs,size)) : S.Value}
  {==}
