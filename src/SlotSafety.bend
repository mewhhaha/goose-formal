import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./BitmapMath.bend as BM
import ./BucketIndex.bend as Bi
import ./ProbeStep.bend as Pr
import ./RowBound.bend as H
import ./RowReverse.bend as Rev
import ./SignedGroups.bend as SG
import ./DownSweep.bend as DS
import ./DownBound.bend as DB
import ./Token.bend as Tk
import ./SlotAppend.bend as A

# The entry condition once the guard has reached the search.
def room(+n: Nat, +len: Nat) -> S.Value:
  S.choose(S.bit(A.negative(n)),S.bit(False{}),S.bit(Cmp.is_le(Z.compare(n,len))))

def entry(+n: Nat, +len: Nat, +x: Nat) -> S.Value:
  S.choose(S.choose(S.bit(A.negative(x)),S.bit(True{}),S.bit(A.full(n))),S.bit(True{}),room(n,len))

def Fits(n: Nat, len: Nat) -> Type:
  +n = n
  +len = len
  {Z.high(63n,n) == False{} : Bool} & {Z.high(63n,len) == False{} : Bool} & {Cmp.is_le(Nat.cmp(n,len)) == True{} : Bool}

def signs(+a: Bool, +b: Bool, +n: Nat, +len: Nat,
          ok: {S.choose(S.bit(a),S.bit(False{}),S.bit(Cmp.is_le(Z.order(a,b,n,len)))) == S.bit(True{}) : S.Value}) ->
  {a == False{} : Bool} & {b == False{} : Bool} & {Cmp.is_le(Nat.cmp(n,len)) == True{} : Bool}:
  match a b:
    case True{} _: Empty.absurd({True{} == False{} : Bool} & {b == False{} : Bool} & {Cmp.is_le(Nat.cmp(n,len)) == True{} : Bool},Tk.yes(S.bit(False{}),ok))
    case False{} True{}: Empty.absurd({False{} == False{} : Bool} & {True{} == False{} : Bool} & {Cmp.is_le(Nat.cmp(n,len)) == True{} : Bool},Tk.yes(S.bit(False{}),ok))
    case False{} False{}: ({==},{==},Tk.enabled(True{},Cmp.is_le(Nat.cmp(n,len)),Tk.yes(S.bit(Cmp.is_le(Nat.cmp(n,len))),ok)))

def fits(+n: Nat, +len: Nat, ok: {room(n,len) == S.bit(True{}) : S.Value}) -> Fits(n,len):
  +a = Z.high(63n,n)
  +b = Z.high(63n,len)
  signs(a,b,n,len,%SG.sign_test(a,n) :
    {S.choose(S.bit(_),S.bit(False{}),S.bit(Cmp.is_le(Z.order(a,b,n,len)))) == S.bit(True{}) : S.Value} ok)

# The predecessor of a legal count is a legal search start. Below an
# empty prefix it is minus one, and the search ends without a load.
def before(+j: Nat, +len: Nat, ok: {Cmp.is_le(Nat.cmp(1n+j,len)) == True{} : Bool}) -> {Nat.is_lt(j,len) == True{} : Bool}:
  match j len:
    case _ 0n: Empty.absurd({Nat.is_lt(j,0n) == True{} : Bool},Tk.yes(S.bit(False{}),%ok : {S.bit(False{}) == S.bit(_) : S.Value} {==}))
    case 0n 1n+k: {==}
    case 1n+i 1n+k: before(i,k,ok)

def outside(+xs: List<&2,List<&2,Nat>>, +i: Nat, sign: {Z.high(63n,i) == True{} : Bool}) ->
  {DB.inside(xs,S.word(i)) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,Z.high(63n,i),True{},sign) :
    {S.choose(S.bit(Cmp.is_lt(Z.order(_,False{},i,0n))),S.bit(True{}),S.bit(Nat.is_lt(i,S.rows(xs)))) == S.bit(True{}) : S.Value}
  {==}

def within(+xs: List<&2,List<&2,Nat>>, +i: Nat, sign: {Z.high(63n,i) == False{} : Bool}, inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {DB.inside(xs,S.word(i)) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,DS.negative(i),Z.high(63n,i),SG.sign_test(Z.high(63n,i),i)) :
    {S.choose(S.bit(_),S.bit(True{}),S.bit(Nat.is_lt(i,S.rows(xs)))) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,Z.high(63n,i),False{},sign) :
    {S.choose(S.bit(_),S.bit(True{}),S.bit(Nat.is_lt(i,S.rows(xs)))) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) : {S.bit(_) == S.bit(True{}) : S.Value}
  {==}

def joined(+xs: List<&2,List<&2,Nat>>, +n: Nat, +i: Nat, safe: {S.safe(S.Minus{},63n,n,1n) == True{} : Bool},
           step: {DS.step(S.word(n),S.Exact{}) == S.word(i) : S.Value}, inside: {DB.inside(xs,S.word(i)) == S.bit(True{}) : S.Value}) ->
  {DB.allowed(xs,n) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,S.safe(S.Minus{},63n,n,1n),True{},safe) :
    {S.choose(S.bit(_),DB.inside(xs,DS.step(S.word(n),S.Exact{})),S.bit(False{})) == S.bit(True{}) : S.Value}
  %Equal.sym(S.Value,DS.step(S.word(n),S.Exact{}),S.word(i),step) : {DB.inside(xs,_) == S.bit(True{}) : S.Value}
  inside

# Keep the count symbolic here. Reducing 0 - 1 would expand 2^64 - 1.
def empty(+n: Nat, +xs: List<&2,List<&2,Nat>>, +eq: {n == 0n : Nat}) ->
  {DB.allowed(xs,n) == S.bit(True{}) : S.Value}:
  +safe : {S.safe(S.Minus{},63n,n,1n) == True{} : Bool} =
    %Equal.sym(Nat,n,0n,eq) : {S.safe(S.Minus{},63n,_,1n) == True{} : Bool} {==}
  joined(xs,n,DS.previous(n),safe,DB.subtract(n,safe),outside(xs,DS.previous(n),DB.wrapped(63n,n,eq)))

def later(+n: Nat, +j: Nat, +xs: List<&2,List<&2,Nat>>, +eq: {n == 1n+j : Nat}, +clear: {Z.high(63n,n) == False{} : Bool},
          le: {Cmp.is_le(Nat.cmp(n,S.rows(xs))) == True{} : Bool}) ->
  {DB.allowed(xs,n) == S.bit(True{}) : S.Value}:
  +high : {Z.high(63n,1n+j) == False{} : Bool} = %eq : {Z.high(63n,_) == False{} : Bool} clear
  most : {Cmp.is_le(Nat.cmp(1n+j,S.rows(xs))) == True{} : Bool} = %eq : {Cmp.is_le(Nat.cmp(_,S.rows(xs))) == True{} : Bool} le
  %Equal.sym(Nat,n,1n+j,eq) : {DB.allowed(xs,_) == S.bit(True{}) : S.Value}
  joined(xs,1n+j,j,Bi.safe(61n,j,high),DB.prior(1n+j,j,Rev.previous(61n,j,S.Exact{},high)),within(xs,j,Rev.clear(j,high),before(j,S.rows(xs),most)))

def legal(k: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, eq: {n == k : Nat}, clear: {Z.high(63n,n) == False{} : Bool},
          le: {Cmp.is_le(Nat.cmp(n,S.rows(xs))) == True{} : Bool}) ->
  {DB.allowed(xs,n) == S.bit(True{}) : S.Value}:
  match k:
    case 0n: empty(n,xs,eq)
    case 1n+j: later(n,j,xs,eq,clear,le)

def found(+xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +clear: {Z.high(63n,n) == False{} : Bool},
          le: {Cmp.is_le(Nat.cmp(n,S.rows(xs))) == True{} : Bool}) ->
  {DS.start(xs,n,x,S.Exact{}) == S.bit(DS.any(n,xs,x)) : S.Value}:
  %DB.active(n,xs,x,DS.previous(n),{==},clear) : {DS.start(xs,n,x,S.Exact{}) == S.bit(_) : S.Value}
  DB.start(xs,n,x,legal(n,n,xs,{==},clear,le))

def order(+c: Cmp, small: {Cmp.is_ge(c) == False{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: Empty.absurd({False{} == True{} : Bool},Tk.yes(S.bit(False{}),%small : {S.bit(_) == S.bit(True{}) : S.Value} {==}))
    case GT{}: Empty.absurd({False{} == True{} : Bool},Tk.yes(S.bit(False{}),%small : {S.bit(_) == S.bit(True{}) : S.Value} {==}))

def below(+n: Nat, +a: Bool, clear: {a == False{} : Bool}, small: {Cmp.is_ge(Z.order(a,False{},n,32n)) == False{} : Bool}) ->
  {Nat.is_lt(n,32n) == True{} : Bool}:
  match a:
    case True{}: Empty.absurd({Nat.is_lt(n,32n) == True{} : Bool},Tk.yes(S.bit(False{}),%clear : {S.bit(_) == S.bit(True{}) : S.Value} {==}))
    case False{}: order(Nat.cmp(n,32n),small)

# A count below 32 can always be incremented.
def increment(+n: Nat, clear: {Z.high(63n,n) == False{} : Bool}, small: {A.full(n) == False{} : Bool}) ->
  {S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)) == S.word(1n+n) : S.Value}:
  Pr.plus_one(63n,n,BM.widen_step(5n,63n,n,H.less(n,32n,below(n,Z.high(63n,n),clear,small)),Unit{}))
