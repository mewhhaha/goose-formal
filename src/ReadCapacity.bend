import Base
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Enlarge.bend as E
import ./Model.bend as M
import ./NodeExtraSteps.bend as P
import ./Positive.bend as Pos
import ./RehashBounds.bend as U
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./TypeSyncResult.bend as R
import ./TypeSyncSize.bend as T

def Rows() -> Data: List<&2,List<&2,Nat>>

def record(xs: Rows(), heads: Rows()) -> S.Value:
  S.put(17n,S.table(xs),S.put(37n,S.table(heads),S.blank()))

def loop(k: Nat, +r: S.Value, x: Nat) -> S.Value:
  M.loop0_0(k,r,r,S.word(x))

def Sized(v: S.Value) -> Type:
  &w:Nat -> {v == S.word(1n+w) : S.Value} & U.Small(1n+w)

# In this lowering the source comparison 2 * count <= n tests a
# checked sum of the two equal operands.
def twice(+x: Nat, fits: U.Small(x)) ->
  {S.calculate(S.Plus{},False{},S.Exact{},S.word(x),S.word(x)) == S.word(Z.twice(x)) : S.Value}:
  +low = E.above(30n,33n,Z.twice(x),T.doubled(32n,x,fits))
  room : Z.Below(Nat.add(x,x),Z.weight(63n)) =
    %Equal.sym(Nat,Nat.add(x,x),Z.twice(x),O.double(x)) : Z.Below(_,Z.weight(63n))
    E.below(63n,Z.twice(x),low)
  %O.double(x) : {S.calculate(S.Plus{},False{},S.Exact{},S.word(x),S.word(x)) == S.word(_) : S.Value}
  Pos.exact(63n,x,x,C.twice(Nat.add(x,x),Z.weight(63n),room))

def legal(+x: Nat, +n: Nat, yes: {Nat.is_le(x,n) == True{} : Bool}, low: U.Few(n)) -> U.Small(x):
  R.shrunk(32n,x,1n+n,U.enter(x,n,yes),P.successor(31n,n,low))

def extra(j: Nat, +x: Nat, +n: Nat, ok: {Nat.is_lt(n,x) == True{} : Bool}) ->
  {Nat.is_lt(n,Nat.add(j,x)) == True{} : Bool}:
  match j:
    case 0n: ok
    case 1n+ +k: R.later(n,Nat.add(k,x),extra(k,x,n,ok))

def done(+w: Nat, +n: Nat, enough: {Nat.is_lt(Nat.add(1n+w,0n),n) == False{} : Bool}) ->
  {Nat.is_le(Z.twice(1n+w),n) == False{} : Bool}:
  +x : Nat = 1n+w
  +past : {Nat.is_lt(n,Z.twice(x)) == True{} : Bool} =
    %O.double(x) : {Nat.is_lt(n,_) == True{} : Bool}
    %A.right_succ(w,x) : {Nat.is_lt(n,_) == True{} : Bool}
    extra(w,1n+x,n,E.beyond(n,x,%A.right_zero(x) : {Nat.is_lt(_,n) == False{} : Bool} enough))
  %Equal.sym(Bool,Nat.is_le(Z.twice(x),n),Bool.not(Nat.is_lt(n,Z.twice(x))),E.reversed(Z.twice(x),n)) : {_ == False{} : Bool}
  %Equal.sym(Bool,Nat.is_lt(n,Z.twice(x)),True{},past) : {Bool.not(_) == False{} : Bool}
  {==}

def more(k: Nat, +r: S.Value, x: Nat) -> S.Value:
  S.bind(S.binary(S.ShiftLeft{64n},S.Exact{},S.word(x),S.word(1n)), +v => M.loop0_0(k,r,r,v))

def turn(+k: Nat, +r: S.Value, +x: Nat, +n: Nat, rows: {S.length(S.member(r,17n)) == S.word(n) : S.Value},
         +fits: U.Small(x), low: U.Few(n)) ->
  {loop(1n+k,r,x) == S.choose(S.bit(Nat.is_le(Z.twice(x),n)),more(k,r,x),S.word(x)) : S.Value}:
  +t = Z.twice(x)
  +value = more(k,r,x)
  +goal = S.choose(S.bit(Nat.is_le(t,n)),value,S.word(x))
  %Equal.sym(S.Value,S.calculate(S.Plus{},False{},S.Exact{},S.word(x),S.word(x)),S.word(t),twice(x,fits)) :
    {S.choose(S.binary(S.SignedLe{},S.Exact{},_,S.length(S.member(r,17n))),value,S.word(x)) == goal : S.Value}
  %Equal.sym(S.Value,S.length(S.member(r,17n)),S.word(n),rows) :
    {S.choose(S.binary(S.SignedLe{},S.Exact{},S.word(t),_),value,S.word(x)) == goal : S.Value}
  %Equal.sym(Cmp,Z.compare(t,n),Nat.cmp(t,n),T.unsigned(t,n,E.above(30n,33n,t,T.doubled(32n,x,fits)),E.above(32n,31n,n,low))) :
    {S.choose(S.bit(Cmp.is_le(_)),value,S.word(x)) == goal : S.Value}
  {==}

def pick(+w: Nat, +v: S.Value, test: Bool, width: U.Small(1n+w), yes: {test == True{} : Bool} -> Sized(v)) ->
  Sized(S.choose(S.bit(test),v,S.word(1n+w))):
  match test:
    case True{}: yes({==})
    case False{}: (w,{==},width)

def again(+k: Nat, +r: S.Value, +x: Nat, width: U.Small(Z.twice(x)), next: Sized(loop(k,r,Z.twice(x)))) ->
  Sized(more(k,r,x)):
  %Equal.sym(S.Value,S.binary(S.ShiftLeft{64n},S.Exact{},S.word(x),S.word(1n)),S.word(Z.twice(x)),
    T.shifted(x,E.above(32n,32n,Z.twice(x),width))) : Sized(S.bind(_, +v => M.loop0_0(k,r,r,v)))
  next

def at0(+r: S.Value, +w: Nat, +n: Nat, +rows: {S.length(S.member(r,17n)) == S.word(n) : S.Value},
          +fits: U.Small(1n+w), +low: U.Few(n), +enough: {Nat.is_lt(Nat.add(1n+w,0n),n) == False{} : Bool}) ->
  Sized(loop(1n,r,1n+w)):
  +x : Nat = 1n+w
  %Equal.sym(S.Value,loop(1n,r,x),S.choose(S.bit(Nat.is_le(Z.twice(x),n)),more(0n,r,x),S.word(x)),
    turn(0n,r,x,n,rows,fits,low)) : Sized(_)
  %Equal.sym(Bool,Nat.is_le(Z.twice(x),n),False{},done(w,n,enough)) : Sized(S.choose(S.bit(_),more(0n,r,x),S.word(x)))
  (w,{==},fits)

def align(+k: Nat, +r: S.Value, +w: Nat, next: Sized(loop(k,r,2n+Z.twice(w)))) ->
  Sized(loop(k,r,Z.twice(1n+w))):
  next

def at1(+j: Nat, +r: S.Value, +w: Nat, +n: Nat, +rows: {S.length(S.member(r,17n)) == S.word(n) : S.Value},
          +fits: U.Small(1n+w), +low: U.Few(n), +enough: {Nat.is_lt(Nat.add(1n+w,1n+j),n) == False{} : Bool},
          next: U.Small(2n+Z.twice(w)) -> Sized(loop(1n+j,r,2n+Z.twice(w)))) ->
  Sized(loop(2n+j,r,1n+w)):
  +x : Nat = 1n+w
  +t = Z.twice(x)
  %Equal.sym(S.Value,loop(2n+j,r,x),S.choose(S.bit(Nat.is_le(t,n)),more(1n+j,r,x),S.word(x)),
    turn(1n+j,r,x,n,rows,fits,low)) : Sized(_)
  pick(w,more(1n+j,r,x),Nat.is_le(t,n),fits,smaller =>
    +width = legal(t,n,smaller,low)
    again(1n+j,r,x,width,
      align(1n+j,r,w,next(width))))

def sized(k: Nat, +r: S.Value, +w: Nat, +n: Nat, +rows: {S.length(S.member(r,17n)) == S.word(n) : S.Value},
          +fits: U.Small(1n+w), +low: U.Few(n), +enough: {Nat.is_lt(Nat.add(1n+w,k),n) == False{} : Bool}) ->
  Sized(loop(1n+k,r,1n+w)):
  match k:
    case 0n: at0(r,w,n,rows,fits,low,enough)
    case 1n+ +j:
      at1(j,r,w,n,rows,fits,low,enough,width =>
        sized(j,r,1n+Z.twice(w),n,rows,width,low,T.visit(w,j,n,enough)))

def start(+xs: Rows(), +heads: Rows(), low: U.Few(S.rows(xs))) ->
  Sized(loop(1n+S.rows(xs),record(xs,heads),1024n)):
  +n = S.rows(xs)
  sized(n,record(xs,heads),1023n,n,{==},{==},low,T.beyond(1024n,n,n,U.equal(n)))
