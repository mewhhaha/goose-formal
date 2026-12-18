import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Residue.bend as R
import ./Token.bend as Tk
import ./RowBound.bend as H
import ./RowReverse.bend as Rev
import ./SignedGroups.bend as SG
import ./BucketIndex.bend as Bi
import ./DownSweep.bend as DS

def live(+i: Nat, clear: {Z.high(63n,i) == False{} : Bool}) ->
  {Cmp.is_ge(Z.compare(i,0n)) == True{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+ +j:
      %Equal.sym(Bool,Z.high(63n,1n+j),False{},clear) :
        {Cmp.is_ge(Z.order(_,False{},1n+j,0n)) == True{} : Bool} {==}

def stop(+k: Nat,+xs: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat, sign: {Z.high(63n,i) == True{} : Bool}) ->
  {DS.scan(1n+k,xs,x,i,S.Exact{}) == S.bit(False{}) : S.Value}:
  +v = S.word(i)
  +d = DS.step(v,S.Exact{})
  +read = DS.load(S.table(xs),v)
  +tail = S.seq(d,DS.run(k,S.table(xs),S.word(x),d,S.Exact{}))
  +body = S.choose(S.binary(S.Eq{},S.Exact{},read,S.word(x)),S.bit(True{}),tail)
  %Equal.sym(Bool,Z.high(63n,i),True{},sign) :
    {S.choose(S.bit(Cmp.is_ge(Z.order(_,False{},i,0n))),body,S.bit(False{})) == S.bit(False{}) : S.Value}
  {==}

def read(+xs: List<&2,List<&2,Nat>>,+i: Nat,inside: Z.Below(i,S.rows(xs))) ->
  {DS.load(S.table(xs),S.word(i)) == S.word(DS.field(xs,i)) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},R.smaller(i,S.rows(xs),inside)) :
    {S.within(_,S.word(DS.field(xs,i))) == S.word(DS.field(xs,i)) : S.Value}
  {==}

def choose(+b: Bool,+rest: Bool) ->
  {S.choose(S.bit(b),S.bit(True{}),S.bit(rest)) == S.bit(Bool.or(b,rest)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def tail(k: Nat,xs: List<&2,List<&2,Nat>>,x: Nat,+d: S.Value) -> S.Value:
  S.seq(d,DS.run(1n+k,S.table(xs),S.word(x),d,S.Exact{}))

def one(+k: Nat,+xs: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,
        clear: {Z.high(63n,i) == False{} : Bool}, inside: Z.Below(i,S.rows(xs)),
        ih: {tail(k,xs,x,DS.step(S.word(i),S.Exact{})) == S.bit(DS.any(i,xs,x)) : S.Value}) ->
  {DS.scan(2n+k,xs,x,i,S.Exact{}) == S.bit(DS.any(1n+i,xs,x)) : S.Value}:
  +v = DS.load(S.table(xs),S.word(i))
  +more = tail(k,xs,x,DS.step(S.word(i),S.Exact{}))
  +test = S.binary(S.Eq{},S.Exact{},v,S.word(x))
  +res = S.bit(DS.any(1n+i,xs,x))
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(i,0n)),True{},live(i,clear)) :
    {S.choose(S.bit(_),S.choose(test,S.bit(True{}),more),S.bit(False{})) == res : S.Value}
  %Equal.sym(S.Value,v,S.word(DS.field(xs,i)),read(xs,i,inside)) :
    {S.choose(S.binary(S.Eq{},S.Exact{},_,S.word(x)),S.bit(True{}),more) == res : S.Value}
  %Equal.sym(S.Value,more,S.bit(DS.any(i,xs,x)),ih) :
    {S.choose(S.bit(Nat.is_eq(DS.field(xs,i),x)),S.bit(True{}),_) == res : S.Value}
  choose(Nat.is_eq(DS.field(xs,i),x),DS.any(i,xs,x))

# A decrement at zero produces -1. It exits on the following
# guard, consuming the last unit of fuel without reading a row.
def subtract(+i: Nat, ok: {S.safe(S.Minus{},63n,i,1n) == True{} : Bool}) ->
  {DS.step(S.word(i),S.Exact{}) == S.word(DS.previous(i)) : S.Value}:
  %Equal.sym(Bool,S.safe(S.Minus{},63n,i,1n),True{},ok) :
    {S.checked(_,DS.previous(i)) == S.word(DS.previous(i)) : S.Value}
  {==}

def wrapped(+w: Nat,+i: Nat,eq: {i == 0n : Nat}) ->
  {Z.high(w,S.difference(1n+w,i,1n)) == True{} : Bool}:
  %Equal.sym(Nat,i,0n,eq) : {Z.high(w,S.difference(1n+w,_,1n)) == True{} : Bool}
  SG.highest(w)

def closed(+k: Nat,+xs: List<&2,List<&2,Nat>>,+x: Nat,+v: S.Value,+i: Nat,
           eq: {v == S.word(i) : S.Value}, sign: {Z.high(63n,i) == True{} : Bool}) ->
  {tail(k,xs,x,v) == S.bit(False{}) : S.Value}:
  %Equal.sym(S.Value,v,S.word(i),eq) : {tail(k,xs,x,_) == S.bit(False{}) : S.Value}
  stop(k,xs,x,i,sign)

def zero(+k: Nat,+xs: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+eq: {i == 0n : Nat}) ->
  {tail(k,xs,x,DS.step(S.word(i),S.Exact{})) == S.bit(False{}) : S.Value}:
  ok : {S.safe(S.Minus{},63n,i,1n) == True{} : Bool} =
    %Equal.sym(Nat,i,0n,eq) : {S.safe(S.Minus{},63n,_,1n) == True{} : Bool} {==}
  closed(k,xs,x,DS.step(S.word(i),S.Exact{}),DS.previous(i),subtract(i,ok),wrapped(63n,i,eq))

def first(+k: Nat,+xs: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,+eq: {i == 0n : Nat},
          clear: {Z.high(63n,i) == False{} : Bool}, inside: Z.Below(i,S.rows(xs))) ->
  {DS.scan(2n+k,xs,x,i,S.Exact{}) == S.bit(DS.any(1n+i,xs,x)) : S.Value}:
  +d = DS.step(S.word(i),S.Exact{})
  one(k,xs,x,i,clear,inside,
    %Equal.sym(Nat,i,0n,eq) : {tail(k,xs,x,d) == S.bit(DS.any(_,xs,x)) : S.Value} zero(k,xs,x,i,eq))

def prior(+i: Nat,+j: Nat,
          eq: {S.calculate_at(63n,S.Minus{},False{},S.Exact{},S.word(i),S.word(1n)) == S.word(j) : S.Value}) ->
  {DS.step(S.word(i),S.Exact{}) == S.word(j) : S.Value}:
  eq

def checked(+fuel: Nat,+i: Nat,+xs: List<&2,List<&2,Nat>>,+x: Nat,
            +clear: {Z.high(63n,i) == False{} : Bool}, inside: Z.Below(i,S.rows(xs)), room: Z.Below(i,fuel)) ->
  {DS.scan(1n+fuel,xs,x,i,S.Exact{}) == S.bit(DS.any(1n+i,xs,x)) : S.Value}:
  match fuel i:
    case 0n 0n:
      match room:
    case 0n 1n+t:
      match room:
    case 1n+ +k 0n:
      first(k,xs,x,0n,{==},clear,inside)
    case 1n+ +k 1n+ +j:
      +fits = R.smaller(1n+j,S.rows(xs),inside)
      older = B.lower(j,S.rows(xs),H.less(1n+j,S.rows(xs),fits))
      ih = checked(k,j,xs,x,Rev.clear(j,clear),older,room)
      +d = DS.step(S.word(1n+j),S.Exact{})
      one(k,xs,x,1n+j,clear,H.less(1n+j,S.rows(xs),fits),
        %Equal.sym(S.Value,d,S.word(j),prior(1n+j,j,Rev.previous(61n,j,S.Exact{},clear))) :
          {tail(k,xs,x,_) == S.bit(DS.any(1n+j,xs,x)) : S.Value} ih)

def inside(+xs: List<&2,List<&2,Nat>>,+v: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},v,S.word(0n)),S.bit(True{}),
    S.binary(S.Lt{},S.Exact{},v,S.word(S.rows(xs))))

def allowed(xs: List<&2,List<&2,Nat>>,+n: Nat) -> S.Value:
  S.choose(S.bit(S.safe(S.Minus{},63n,n,1n)),inside(xs,DS.step(S.word(n),S.Exact{})),S.bit(False{}))

def select(s: Bool,+xs: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,
           sign: {Z.high(63n,i) == s : Bool},
           room: {S.choose(S.bit(s),S.bit(True{}),S.bit(Nat.is_lt(i,S.rows(xs)))) == S.bit(True{}) : S.Value}) ->
  {DS.scan(1n+S.rows(xs),xs,x,i,S.Exact{}) == S.bit(Bool.pick(Bool,s,False{},DS.any(1n+i,xs,x))) : S.Value}:
  match s:
    case True{}: stop(S.rows(xs),xs,x,i,sign)
    case False{}:
      +b = Nat.is_lt(i,S.rows(xs))
      +fits = Tk.enabled(True{},b,Tk.yes(S.bit(b),room))
      checked(S.rows(xs),i,xs,x,sign,H.less(i,S.rows(xs),fits),H.less(i,S.rows(xs),fits))

def result(+xs: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,room: {inside(xs,S.word(i)) == S.bit(True{}) : S.Value}) ->
  {DS.scan(1n+S.rows(xs),xs,x,i,S.Exact{}) == S.bit(DS.result(xs,x,i)) : S.Value}:
  +s = Z.high(63n,i)
  +neg = SG.sign_test(s,i)
  %Equal.sym(Bool,DS.negative(i),s,neg) :
    {DS.scan(1n+S.rows(xs),xs,x,i,S.Exact{}) == S.bit(Bool.pick(Bool,_,False{},DS.any(1n+i,xs,x))) : S.Value}
  select(s,xs,x,i,{==},%neg :
    {S.choose(S.bit(_),S.bit(True{}),S.bit(Nat.is_lt(i,S.rows(xs)))) == S.bit(True{}) : S.Value} room)

def start(+xs: List<&2,List<&2,Nat>>,+n: Nat,+x: Nat,+ok: {allowed(xs,n) == S.bit(True{}) : S.Value}) ->
  {DS.start(xs,n,x,S.Exact{}) == S.bit(DS.result(xs,x,DS.previous(n))) : S.Value}:
  +safe = S.safe(S.Minus{},63n,n,1n)
  +i = DS.previous(n)
  +d = DS.step(S.word(n),S.Exact{})
  +eq = subtract(n,Tk.enabled(True{},safe,Tk.yes(S.bit(safe),H.left(safe,inside(xs,d),ok))))
  room = H.right(safe,inside(xs,d),ok)
  %Equal.sym(S.Value,d,S.word(i),eq) :
    {S.seq(_,DS.run(1n+S.rows(xs),S.table(xs),S.word(x),d,S.Exact{})) == S.bit(DS.result(xs,x,i)) : S.Value}
  %Equal.sym(S.Value,d,S.word(i),eq) :
    {DS.run(1n+S.rows(xs),S.table(xs),S.word(x),_,S.Exact{}) == S.bit(DS.result(xs,x,i)) : S.Value}
  result(xs,x,i,%eq : {inside(xs,_) == S.bit(True{}) : S.Value} room)

def empty(+xs: List<&2,List<&2,Nat>>,+x: Nat,+i: Nat,sign: {Z.high(63n,i) == True{} : Bool}) ->
  {DS.result(xs,x,i) == False{} : Bool}:
  %Equal.sym(Bool,DS.negative(i),Z.high(63n,i),SG.sign_test(Z.high(63n,i),i)) :
    {Bool.pick(Bool,_,False{},DS.any(1n+i,xs,x)) == False{} : Bool}
  %Equal.sym(Bool,Z.high(63n,i),True{},sign) :
    {Bool.pick(Bool,_,False{},DS.any(1n+i,xs,x)) == False{} : Bool} {==}

def below_zero(+w: Nat,+v: Nat,eq: {v == S.difference(1n+w,0n,1n) : Nat}) ->
  {Z.high(w,v) == True{} : Bool}:
  %Equal.sym(Nat,v,S.difference(1n+w,0n,1n),eq) : {Z.high(w,_) == True{} : Bool}
  SG.highest(w)

def active(+n: Nat,+xs: List<&2,List<&2,Nat>>,+x: Nat,+v: Nat,
           eq: {v == S.difference(64n,n,1n) : Nat},clear: {Z.high(63n,n) == False{} : Bool}) ->
  {DS.result(xs,x,v) == DS.any(n,xs,x) : Bool}:
  match n:
    case 0n:
      empty(xs,x,v,below_zero(63n,v,eq))
    case 1n+ +i:
      same = Equal.trans(Nat,v,S.difference(64n,i,0n),i,eq,Bi.same(64n,i))
      %Equal.sym(Nat,v,i,same) :
        {DS.result(xs,x,_) == DS.any(1n+i,xs,x) : Bool}
      %Equal.sym(Bool,DS.negative(i),Z.high(63n,i),SG.sign_test(Z.high(63n,i),i)) :
        {Bool.pick(Bool,_,False{},DS.any(1n+i,xs,x)) == DS.any(1n+i,xs,x) : Bool}
      %Equal.sym(Bool,Z.high(63n,i),False{},Rev.clear(i,clear)) :
        {Bool.pick(Bool,_,False{},DS.any(1n+i,xs,x)) == DS.any(1n+i,xs,x) : Bool} {==}
