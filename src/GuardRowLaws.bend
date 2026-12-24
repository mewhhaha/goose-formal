import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as B
import ./RowBound.bend as H
import ./RowRange.bend as D
import ./Residue.bend as Res
import ./Token.bend as Tk
import ./PrefixSearch.bend as P
import ./RowSlot.bend as R
import ./SlotAppend.bend as A
import ./SlotLaws.bend as N
import ./SlotSafety.bend as F
import ./GuardRow.bend as Q

# The entry condition: once the tests before the search have passed, the
# count fits the table.
def entry(g: Q.Guard, +n: Nat, +len: Nat) -> S.Value:
  S.choose(S.bit(Q.absent(g,n)),S.bit(True{}),F.room(n,len))

def positive(high: Bool, +v: S.Value, no: {high == False{} : Bool}, ok: {v == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(Bool.not(high)),v,S.bit(False{})) == S.bit(True{}) : S.Value}:
  match high:
    case False{}: ok
    case True{}: Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},Tk.yes(S.bit(False{}),%no : {S.bit(_) == S.bit(True{}) : S.Value} {==}))

def admitted(+xs: List<&2,List<&2,Nat>>, +n: Nat, fits: F.Fits(n,S.rows(xs))) -> D.admitted(n,xs):
  (clear,rest) = fits
  (top,le) = rest
  H.legal(n,xs,positive(Z.high(63n,n),S.bit(Nat.is_le(n,S.rows(xs))),clear,
    %Equal.sym(Bool,Cmp.is_le(Nat.cmp(n,S.rows(xs))),True{},le) : {S.bit(_) == S.bit(True{}) : S.Value} {==}))

def counted(+t: List<&2,List<&2,Nat>>, +n: Nat,
            next: {S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)) == S.word(1n+n) : S.Value}) ->
  {Q.count(Q.record(S.table(t),n),S.Exact{}) == Q.record(S.table(t),1n+n) : S.Value}:
  +r = Q.record(S.table(t),n)
  %Equal.sym(S.Value,S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)),S.word(1n+n),next) :
    {S.update(_,r,13n) == Q.record(S.table(t),1n+n) : S.Value}
  {==}

def landed(+b: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +cs: List<&2,Nat>, +here: {Nat.is_lt(n,S.rows(xs)) == b : Bool},
           next: {S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)) == S.word(1n+n) : S.Value}) ->
  {Q.edited(S.update(Q.store(b,R.revised(cs,S.table(xs),n,0n),S.table(R.appended(xs,cs))),Q.record(S.table(xs),n),0n),S.Exact{}) ==
   Q.record(S.table(R.placed(b,xs,n,cs)),1n+n) : S.Value}:
  match b:
    case True{}:
      +ys = R.put(cs,xs,n,0n)
      %Equal.sym(S.Value,R.revised(cs,S.table(xs),n,0n),S.table(ys),R.written(cs,xs,n,0n,here)) :
        {Q.edited(S.update(_,Q.record(S.table(xs),n),0n),S.Exact{}) == Q.record(S.table(ys),1n+n) : S.Value}
      counted(ys,n,next)
    case False{}: counted(R.appended(xs,cs),n,next)

def second(a: Bool, +b: Bool, no: {Bool.or(a,b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}: Empty.absurd({b == False{} : Bool},Tk.yes(S.bit(False{}),%no : {S.bit(_) == S.bit(True{}) : S.Value} {==}))
    case False{}: no

def outcome(skip: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +g: Q.Guard) -> S.Value:
  +skip = skip
  Q.record(S.table(Bool.pick(List<&2,List<&2,Nat>>,skip,xs,R.placed(Nat.is_lt(n,S.rows(xs)),xs,n,Q.cells(g)))),Bool.pick(Nat,skip,n,1n+n))

def searched(+seen: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +g: Q.Guard, +full: {A.full(n) == False{} : Bool}, fits: F.Fits(n,S.rows(xs))) ->
  {S.choose(S.bit(seen),Q.record(S.table(xs),n),Q.written(xs,n,Q.cells(g),S.Exact{})) == outcome(seen,xs,n,g) : S.Value}:
  match seen:
    case True{}: {==}
    case False{}:
      (clear,rest) = fits
      (top,le) = rest
      +clear = clear
      +len = S.rows(xs)
      %Equal.sym(Bool,A.spare(n,len),Nat.is_lt(n,len),N.unsigned(n,len,clear,top)) :
        {Q.edited(S.update(Q.store(_,R.revised(Q.cells(g),S.table(xs),n,0n),S.table(R.appended(xs,Q.cells(g)))),Q.record(S.table(xs),n),0n),S.Exact{}) ==
         outcome(False{},xs,n,g) : S.Value}
      landed(Nat.is_lt(n,len),xs,n,Q.cells(g),{==},F.increment(n,clear,full))

def allowed(+absent: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +g: Q.Guard, full: {absent == False{} : Bool} -> {A.full(n) == False{} : Bool},
            ok: {S.choose(S.bit(absent),S.bit(True{}),F.room(n,S.rows(xs))) == S.bit(True{}) : S.Value}) ->
  {Q.guarded(absent,P.start(Q.rule(),xs,n,Q.key(g),S.Exact{}),Q.record(S.table(xs),n),Q.written(xs,n,Q.cells(g),S.Exact{})) ==
   outcome(Bool.or(absent,Q.known(xs,n,g)),xs,n,g) : S.Value}:
  match absent:
    case True{}: {==}
    case False{}:
      +fine = ok
      +seen = Q.known(xs,n,g)
      %Equal.sym(S.Value,P.start(Q.rule(),xs,n,Q.key(g),S.Exact{}),S.bit(seen),
          P.total(Q.rule(),xs,n,Q.key(g),admitted(xs,n,F.fits(n,S.rows(xs),fine)))) :
        {S.choose(_,Q.record(S.table(xs),n),Q.written(xs,n,Q.cells(g),S.Exact{})) == outcome(seen,xs,n,g) : S.Value}
      searched(seen,xs,n,g,full({==}),F.fits(n,S.rows(xs),fine))

def result(+xs: List<&2,List<&2,Nat>>, +n: Nat, +g: Q.Guard, ok: {entry(g,n,S.rows(xs)) == S.bit(True{}) : S.Value}) ->
  {Q.result(xs,n,g,S.Exact{}) == Q.record(S.table(Q.after(xs,n,g)),Q.size(xs,n,g)) : S.Value}:
  allowed(Q.absent(g,n),xs,n,g,no => second(Q.unnamed(g),A.full(n),no),ok)

# The stored row matches the guard that was stored.
def same(+k: Nat, +f: Nat, +a: Nat, +s: Nat) ->
  {Bool.and(Nat.is_eq(k,k),Bool.and(Nat.is_eq(f,f),Bool.and(Nat.is_eq(a,a),Nat.is_eq(s,s)))) == True{} : Bool}:
  %Equal.sym(Bool,Nat.is_eq(k,k),True{},N.equal(k)) : {Bool.and(_,Bool.and(Nat.is_eq(f,f),Bool.and(Nat.is_eq(a,a),Nat.is_eq(s,s)))) == True{} : Bool}
  %Equal.sym(Bool,Nat.is_eq(f,f),True{},N.equal(f)) : {Bool.and(_,Bool.and(Nat.is_eq(a,a),Nat.is_eq(s,s))) == True{} : Bool}
  %Equal.sym(Bool,Nat.is_eq(a,a),True{},N.equal(a)) : {Bool.and(_,Nat.is_eq(s,s)) == True{} : Bool}
  N.equal(s)

def filled(+g: Q.Guard, row: List<&2,Nat>) -> {P.hit(Q.rule(),Q.key(g),R.filled(Q.cells(g),row,0n)) == True{} : Bool}:
  match g row:
    case Q.Guard{+k,+f,r,+a,+s,i} Nil{}: same(k,f,a,s)
    case Q.Guard{+k,+f,r,+a,+s,i} c0 <> Nil{}: same(k,f,a,s)
    case Q.Guard{+k,+f,r,+a,+s,i} c0 <> c1 <> Nil{}: same(k,f,a,s)
    case Q.Guard{+k,+f,r,+a,+s,i} c0 <> c1 <> c2 <> Nil{}: same(k,f,a,s)
    case Q.Guard{+k,+f,r,+a,+s,i} c0 <> c1 <> c2 <> c3 <> Nil{}: same(k,f,a,s)
    case Q.Guard{+k,+f,r,+a,+s,i} c0 <> c1 <> c2 <> c3 <> c4 <> t: same(k,f,a,s)

def fresh(+g: Q.Guard) -> {P.hit(Q.rule(),Q.key(g),Q.cells(g)) == True{} : Bool}:
  match g:
    case Q.Guard{+k,+f,r,+a,+s,i}: same(k,f,a,s)

def matches(b: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +g: Q.Guard, +here: {Nat.is_lt(n,S.rows(xs)) == b : Bool},
            le: {Cmp.is_le(Nat.cmp(n,S.rows(xs))) == True{} : Bool}) ->
  {P.hit(Q.rule(),Q.key(g),S.row_at(R.placed(b,xs,n,Q.cells(g)),n)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(List<&2,Nat>,S.row_at(R.put(Q.cells(g),xs,n,0n),n),R.filled(Q.cells(g),S.row_at(xs,n),0n),R.reused(Q.cells(g),xs,n,0n,here)) :
        {P.hit(Q.rule(),Q.key(g),_) == True{} : Bool}
      filled(g,S.row_at(xs,n))
    case False{}:
      %Equal.sym(Nat,n,S.rows(xs),N.level(n,S.rows(xs),here,le)) : {P.hit(Q.rule(),Q.key(g),S.row_at(R.appended(xs,Q.cells(g)),_)) == True{} : Bool}
      %Equal.sym(List<&2,Nat>,S.row_at(R.appended(xs,Q.cells(g)),S.rows(xs)),Q.cells(g),R.fresh(xs,Q.cells(g))) :
        {P.hit(Q.rule(),Q.key(g),_) == True{} : Bool}
      fresh(g)

def inside(b: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +cs: List<&2,Nat>, +here: {Nat.is_lt(n,S.rows(xs)) == b : Bool},
           le: {Cmp.is_le(Nat.cmp(n,S.rows(xs))) == True{} : Bool}) -> Z.Below(n,S.rows(R.placed(b,xs,n,cs))):
  match b:
    case True{}: %Equal.sym(Nat,S.rows(R.put(cs,xs,n,0n)),S.rows(xs),R.spread(cs,xs,n,0n)) : Z.Below(n,_) H.less(n,S.rows(xs),here)
    case False{}:
      %Equal.sym(Nat,S.rows(R.appended(xs,cs)),1n+S.rows(xs),R.longer(xs,cs)) : Z.Below(n,_)
      %Equal.sym(Nat,n,S.rows(xs),N.level(n,S.rows(xs),here,le)) : Z.Below(_,1n+S.rows(xs))
      Res.self(S.rows(xs))

def succ(n: Nat) -> {Nat.is_lt(n,1n+n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: succ(k)

def zero(+n: Nat) -> {Nat.add(n,0n) == n : Nat}:
  B.right_zero(n)

def held(+seen: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +g: Q.Guard, here: {Q.known(xs,n,g) == seen : Bool},
         +le: {Cmp.is_le(Nat.cmp(n,S.rows(xs))) == True{} : Bool}) ->
  {Q.known(Bool.pick(List<&2,List<&2,Nat>>,seen,xs,R.placed(Nat.is_lt(n,S.rows(xs)),xs,n,Q.cells(g))),Bool.pick(Nat,seen,n,1n+n),g) == True{} : Bool}:
  match seen:
    case True{}: here
    case False{}:
      +b = Nat.is_lt(n,S.rows(xs))
      +ys = R.placed(b,xs,n,Q.cells(g))
      P.present(Q.rule(),S.rows(ys),n,0n,1n+n,ys,Q.key(g),inside(b,xs,n,Q.cells(g),{==},le),
        %Equal.sym(Nat,Nat.add(n,0n),n,zero(n)) : {Nat.is_lt(_,1n+n) == True{} : Bool} succ(n),
        %Equal.sym(Nat,Nat.add(n,0n),n,zero(n)) : {P.hit(Q.rule(),Q.key(g),S.row_at(ys,_)) == True{} : Bool} matches(b,xs,n,g,{==},le))

def recorded(+xs: List<&2,List<&2,Nat>>, +n: Nat, +g: Q.Guard, +named: {Q.absent(g,n) == False{} : Bool},
             ok: {entry(g,n,S.rows(xs)) == S.bit(True{}) : S.Value}) ->
  {Q.known(Q.after(xs,n,g),Q.size(xs,n,g),g) == True{} : Bool}:
  +len = S.rows(xs)
  +seen = Q.known(xs,n,g)
  room : {F.room(n,len) == S.bit(True{}) : S.Value} =
    %named : {S.choose(S.bit(_),S.bit(True{}),F.room(n,len)) == S.bit(True{}) : S.Value} ok
  %Equal.sym(Bool,Q.absent(g,n),False{},named) :
    {Q.known(Bool.pick(List<&2,List<&2,Nat>>,Bool.or(_,seen),xs,R.placed(Nat.is_lt(n,len),xs,n,Q.cells(g))),Bool.pick(Nat,Bool.or(_,seen),n,1n+n),g) == True{} : Bool}
  held(seen,xs,n,g,{==},N.order(n,len,F.fits(n,len,room)))

def kept(b: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +cs: List<&2,Nat>, +i: Nat, +below: {Nat.is_lt(i,n) == True{} : Bool},
         le: {Cmp.is_le(Nat.cmp(n,S.rows(xs))) == True{} : Bool}) ->
  {S.row_at(R.placed(b,xs,n,cs),i) == S.row_at(xs,i) : List<&2,Nat>}:
  match b:
    case True{}: R.other(cs,xs,n,0n,i,below)
    case False{}: R.older(xs,cs,i,N.carry(i,n,S.rows(xs),H.less(i,n,below),le))

def unchanged(+absent: Bool, +seen: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +cs: List<&2,Nat>, +i: Nat, +below: {Nat.is_lt(i,n) == True{} : Bool},
              ok: {S.choose(S.bit(absent),S.bit(True{}),F.room(n,S.rows(xs))) == S.bit(True{}) : S.Value}) ->
  {S.row_at(Bool.pick(List<&2,List<&2,Nat>>,Bool.or(absent,seen),xs,R.placed(Nat.is_lt(n,S.rows(xs)),xs,n,cs)),i) == S.row_at(xs,i) : List<&2,Nat>}:
  match absent seen:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: kept(Nat.is_lt(n,S.rows(xs)),xs,n,cs,i,below,N.order(n,S.rows(xs),F.fits(n,S.rows(xs),ok)))
