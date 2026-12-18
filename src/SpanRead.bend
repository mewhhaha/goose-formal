import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Positive.bend as P
import ./Residue.bend as R
import ./Complement.bend as Cc
import ./Threshold.bend as Th
import ./SizeTotal.bend as U
import ./Window.bend as Win
import ./Sequence.bend as Q
import ./RowBound.bend as H
import ./SpanInput.bend as F

# A successful byte load fetches the indexed element. If the
# index lies outside the view, the default in cell is never used.
def fetch(xs: List<&2,Nat>, i: Nat, ok: Z.Below(i,S.count(xs))) ->
  {S.fetch(xs,i) == S.word(S.cell(xs,i)) : S.Value}:
  match xs i:
    case Nil{} 0n:
      match ok:
    case Nil{} 1n+n:
      match ok:
    case h <> t 0n: {==}
    case h <> t 1n+j: fetch(t,j,ok)

def valid(+xs: List<&2,Nat>, +i: Nat, +ok: {Nat.is_lt(i,S.count(xs)) == True{} : Bool}) ->
  {S.apply(~S.index,S.view(xs),S.word(i)) == S.word(S.cell(xs,i)) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(i,S.count(xs)),True{},ok) :
    {S.within(_,S.fetch(xs,i)) == S.word(S.cell(xs,i)) : S.Value}
  fetch(xs,i,H.less(i,S.count(xs),ok))

def offset(+at: Nat, +i: Nat, small: Z.Below(Nat.add(at,i),Z.weight(63n))) ->
  {S.calculate(S.Plus{},False{},S.Exact{},S.word(at),S.word(i)) == S.word(Nat.add(at,i)) : S.Value}:
  P.exact(63n,at,i,Cc.twice(Nat.add(at,i),Z.weight(63n),small))

def admitted(task: F.Task) -> Bool:
  match task:
    case F.Specs{a,b}: Nat.is_eq(S.rows(a),S.rows(b))
    case F.Pattern{buf,at,pat}:
      +end = Nat.add(at,S.count(pat))
      Bool.and(Bool.not(Z.high(63n,end)),Nat.is_le(end,S.count(buf)))

def col(+xs: List<&2,List<&2,Nat>>, +i: Nat, ok: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {F.col(S.table(xs),S.word(i)) == S.word(F.field(xs,i)) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},ok) : {S.within(_,S.word(F.field(xs,i))) == S.word(F.field(xs,i)) : S.Value}
  {==}

def word(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat,
         +inbounds: {Nat.is_lt(i,S.rows(a)) == True{} : Bool}, eq: {S.rows(a) == S.rows(b) : Nat}) ->
  {F.load(F.words(a,b),S.word(i),S.Exact{}) ==
   S.bit(Bool.not(F.equal(F.Specs{a,b},i))) : S.Value}:
  +i1 = F.col(S.table(a),S.word(i))
  +i2 = F.col(S.table(b),S.word(i))
  +res = S.bit(Bool.not(F.equal(F.Specs{a,b},i)))
  second : {Nat.is_lt(i,S.rows(b)) == True{} : Bool} =
    %eq : {Nat.is_lt(i,_) == True{} : Bool} inbounds
  %Equal.sym(S.Value,i1,S.word(F.field(a,i)),col(a,i,inbounds)) :
    {S.binary(S.Ne{},S.Exact{},_,i2) == res : S.Value}
  %Equal.sym(S.Value,i2,S.word(F.field(b,i)),col(b,i,second)) :
    {S.binary(S.Ne{},S.Exact{},S.word(F.field(a,i)),_) == res : S.Value}
  {==}

def within(+at: Nat, +i: Nat, +n: Nat, +size: Nat,
           inside: {Nat.is_lt(i,n) == True{} : Bool}, room: {Nat.is_le(Nat.add(at,n),size) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(at,i),size) == True{} : Bool}:
  +j = Nat.add(at,i)
  +end = Nat.add(at,n)
  R.smaller(j,size,Win.slice_bound(j,end,size,A.offset_below(at,i,n,H.less(i,n,inside)),
    H.active(Nat.is_le(end,size),room)))

def pair(+a: List<&2,Nat>, +b: List<&2,Nat>, +i: Nat, +j: Nat, +v: S.Value,
         left: {Nat.is_lt(i,S.count(a)) == True{} : Bool}, right: {Nat.is_lt(j,S.count(b)) == True{} : Bool},
         index: {v == S.word(i) : S.Value}) ->
  {S.binary(S.Ne{},S.Exact{},S.apply(~S.index,S.view(a),v),S.apply(~S.index,S.view(b),S.word(j))) ==
   S.bit(Nat.is_ne(S.cell(a,i),S.cell(b,j))) : S.Value}:
  +x = S.cell(a,i)
  +y = S.cell(b,j)
  +test = S.bit(Nat.is_ne(x,y))
  +rhs = S.apply(~S.index,S.view(b),S.word(j))
  %Equal.sym(S.Value,v,S.word(i),index) :
    {S.binary(S.Ne{},S.Exact{},S.apply(~S.index,S.view(a),_),rhs) == test : S.Value}
  %Equal.sym(S.Value,S.apply(~S.index,S.view(a),S.word(i)),S.word(x),valid(a,i,left)) :
    {S.binary(S.Ne{},S.Exact{},_,rhs) == test : S.Value}
  %Equal.sym(S.Value,rhs,S.word(y),valid(b,j,right)) :
    {S.binary(S.Ne{},S.Exact{},S.word(x),_) == test : S.Value}
  {==}

def shorter(+k: Nat, +at: Nat, +i: Nat, +n: Nat, inside: {Nat.is_lt(i,n) == True{} : Bool},
            clear: {Bool.not(Z.high(k,Nat.add(at,n))) == True{} : Bool}) ->
  Z.Below(Nat.add(at,i),Z.weight(k)):
  +j = Nat.add(at,i)
  +end = Nat.add(at,n)
  bound = P.below(k,end,%Equal.sym(Bool,Bool.not(Z.high(k,end)),True{},clear) :
    {S.bit(_) == S.bit(True{}) : S.Value} {==})
  Th.grow(j,end,Z.weight(k),A.offset_below(at,i,n,H.less(i,n,inside)),A.weaken(end,Z.weight(k),bound))

def exact(+task: F.Task, +i: Nat, +ok: {admitted(task) == True{} : Bool},
          +inside: {Nat.is_lt(i,F.size(task)) == True{} : Bool}) ->
  {F.load(F.input(task),S.word(i),S.Exact{}) == S.bit(Bool.not(F.equal(task,i))) : S.Value}:
  match task:
    case F.Specs{+a,+b}:
      word(a,b,i,inside,Q.identical(S.rows(a),S.rows(b),H.active(Nat.is_eq(S.rows(a),S.rows(b)),ok)))
    case F.Pattern{+a,+at,+b}:
      +n = S.count(b)
      +end = Nat.add(at,n)
      +j = Nat.add(at,i)
      +small = Bool.not(Z.high(63n,end))
      +room = Nat.is_le(end,S.count(a))
      fit = shorter(63n,at,i,n,inside,U.left(small,room,ok))
      pair(a,b,j,i,S.calculate(S.Plus{},False{},S.Exact{},S.word(at),S.word(i)),
        within(at,i,n,S.count(a),inside,U.right(small,room,ok)),inside,offset(at,i,fit))
