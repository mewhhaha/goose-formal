import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Residue.bend as R
import ./Positive.bend as P
import ./Threshold.bend as H
import ./SignedOrder.bend as O
import ./LinkedGuard.bend as K
import ./ProbeTable.bend as T
import ./Cursor32.bend as D
import ./SignedMath.bend as M
import ./IntervalSpec.bend as L

def absurd(-P: Type, bad: Empty) -> P:
  match bad:

def impossible(-P: Type, bad: {False{} == True{} : Bool}) -> P:
  absurd(P,(%Equal.sym(Bool,False{},True{},bad) : A.Truth(_) Unit{}))

# A search answers when no step fails.
def Answers(+r: L.Reply) -> Type:
  (&v:S.Atom -> {L.value(r) == S.Good{v} : S.Value})

def missing() -> Answers(L.Missing{}):
  (S.Limit{True{},0n},{==})

def at(+i: Nat) -> Answers(L.At{i}):
  (S.Word{i},{==})

def needed(+ok: Bool, +r: L.Reply, yes: {ok == True{} : Bool}, go: Answers(r)) -> Answers(L.need(ok,r)):
  %Equal.sym(Bool,ok,True{},yes) : Answers(L.need(_,r))
  go

def hit(b: Bool, +j: Nat, +r: L.Reply, go: Answers(r)) -> Answers(Bool.pick(L.Reply,b,L.At{j},r)):
  match b:
    case True{}: at(j)
    case False{}: go

def either(b: Bool, +r: L.Reply, +q: L.Reply, x: Answers(r), y: Answers(q)) -> Answers(Bool.pick(L.Reply,b,r,q)):
  match b:
    case True{}: x
    case False{}: y

def before(b: Bool, +r: L.Reply, go: Answers(r)) -> Answers(Bool.pick(L.Reply,b,r,L.Missing{})):
  match b:
    case True{}: go
    case False{}: missing()

# Numbers below 2^62 leave room for every sum here.
def under(x: Nat, d: Nat, +w: Nat, fit: Z.Below(Nat.add(x,d),w)) -> Z.Below(x,w):
  match d:
    case 0n: %A.right_zero(x) : Z.Below(_,w) fit
    case 1n+ +e:
      +x = x
      under(x,e,w,B.lower(Nat.add(x,e),w,%A.right_succ(x,e) : Z.Below(_,w) fit))

def bare(+k: Nat, +x: Nat, fit: Z.Below(x,Z.weight(k))) -> {Z.high(1n+k,x) == False{} : Bool}:
  T.sign(1n+k,x,P.extend(k,x,fit))

def roomy(+k: Nat, +x: Nat, +y: Nat, fit: Z.Below(Nat.add(x,y),Z.weight(k))) -> {S.safe(S.Plus{},1n+k,x,y) == True{} : Bool}:
  P.safe(1n+k,x,y,P.extend(k,Nat.add(x,y),fit))

def added(+k: Nat, +x: Nat, +y: Nat, fit: Z.Below(Nat.add(x,y),Z.weight(k))) -> {S.sum(2n+k,x,y) == Nat.add(x,y) : Nat}:
  P.residue(2n+k,x,y,P.extend(1n+k,Nat.add(x,y),P.extend(k,Nat.add(x,y),fit)))

def whole(d: Nat, w: Nat) -> {S.difference(w,d,0n) == d : Nat}:
  match d:
    case 0n: {==}
    case 1n+e: {==}

def free(+k: Nat, +x: Nat, +y: Nat, a: {Z.high(k,x) == False{} : Bool}, b: {Z.high(k,y) == False{} : Bool}) -> {S.nonzero(S.Minus{},k,x,y) == True{} : Bool}:
  +t = S.test(S.Minus{},k,S.rank(k,x),S.rank(k,y))
  %Equal.sym(Bool,Z.high(k,x),False{},a) : {Bool.or(Bool.not(Bool.or(_,Z.high(k,y))),t) == True{} : Bool}
  %Equal.sym(Bool,Z.high(k,y),False{},b) : {Bool.or(Bool.not(_),t) == True{} : Bool}
  {==}

def guarded(+k: Nat, x: Nat, y: Nat, a: {Z.high(k,x) == False{} : Bool}, b: {Z.high(k,y) == False{} : Bool}) -> {S.safe(S.Minus{},k,x,y) == True{} : Bool}:
  match x y:
    case _ 0n: {==}
    case 0n 1n+ +j: free(k,0n,1n+j,a,b)
    case 1n+ +i 1n+ +j: free(k,1n+i,1n+j,a,b)

# A difference of numbers without the sign bit is never out of range.
def rest(x: Nat, +d: Nat, +w: Nat) -> {S.difference(w,Nat.add(x,d),x) == d : Nat}:
  match x:
    case 0n: whole(d,w)
    case 1n+ +y: rest(y,d,w)

def apart(p: S.Policy, +x: Nat, +y: Nat, a: {Z.high(63n,x) == False{} : Bool}, b: {Z.high(63n,y) == False{} : Bool}) ->
  {L.fits(p,S.Minus{},x,y) == True{} : Bool}:
  match p:
    case S.Exact{}: guarded(63n,x,y,a,b)
    case S.Modulo{m}: {==}

def half(+x: Nat, a: {Z.high(63n,x) == False{} : Bool}) -> {S.signed_shift(x,1n) == B.half(x) : Nat}:
  %Equal.sym(Bool,Z.high(63n,x),False{},a) : {B.fill(_,63n,1n,B.high(1n,x)) == B.half(x) : Nat}
  {==}

# Half of the rows above the middle one are left, and half below it.
def parts(s: Nat) -> {Nat.add(B.half(1n+s),B.half(s)) == s : Nat}:
  match s:
    case 0n: {==}
    case 1n: {==}
    case 2n+ +t:
      %Equal.sym(Nat,Nat.add(B.half(1n+t),1n+B.half(t)),1n+Nat.add(B.half(1n+t),B.half(t)),A.right_succ(B.half(1n+t),B.half(t))) :
        {1n+_ == 2n+t : Nat}
      %Equal.sym(Nat,Nat.add(B.half(1n+t),B.half(t)),t,parts(t)) : {2n+_ == 2n+t : Nat}
      {==}

def less(+x: Nat, +d: Nat, a: {Z.high(63n,x) == False{} : Bool}, b: {Z.high(63n,Nat.add(x,d)) == False{} : Bool}) ->
  {L.less(x,Nat.add(x,d)) == Nat.is_lt(x,Nat.add(x,d)) : Bool}:
  +y = Nat.add(x,d)
  %Equal.sym(Bool,Z.high(63n,x),False{},a) : {Cmp.is_lt(Z.order(_,Z.high(63n,y),x,y)) == Nat.is_lt(x,y) : Bool}
  %Equal.sym(Bool,Z.high(63n,y),False{},b) : {Cmp.is_lt(Z.order(False{},_,x,y)) == Nat.is_lt(x,y) : Bool}
  {==}

def empty(+x: Nat, +y: Nat, eq: {y == Nat.add(x,0n) : Nat}) -> {Nat.is_lt(x,y) == False{} : Bool}:
  %Equal.sym(Nat,y,x,Equal.trans(Nat,y,Nat.add(x,0n),x,eq,A.right_zero(x))) : {Nat.is_lt(x,_) == False{} : Bool}
  R.same(x)

def nothing(d: Nat, room: Z.Below(d,0n)) -> Empty:
  match d:
    case 0n: room
    case 1n+e: room

def one(+x: Nat) -> {Nat.add(x,1n) == 1n+x : Nat}:
  %Equal.sym(Nat,Nat.add(x,1n),1n+Nat.add(x,0n),A.right_succ(x,0n)) : {_ == 1n+x : Nat}
  %Equal.sym(Nat,Nat.add(x,0n),x,A.right_zero(x)) : {1n+_ == 1n+x : Nat}
  {==}

def inside(+x: Nat, +n: Nat, fit: Z.Below(x,n)) -> {Nat.is_lt(x,n) == True{} : Bool}:
  %Equal.sym(Cmp,Nat.cmp(x,n),LT{},O.less(x,n,fit)) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def strict(x: Nat, n: Nat, lt: {Nat.is_lt(x,n) == True{} : Bool}) -> Z.Below(x,n):
  match x n:
    case 0n 0n: impossible(Z.Below(0n,0n),lt)
    case 0n 1n+j: Unit{}
    case 1n+ +i 0n: impossible(Z.Below(1n+i,0n),lt)
    case 1n+ +i 1n+ +j: strict(i,j,lt)

def group(x: Nat, +y: Nat, +z: Nat) -> {Nat.add(Nat.add(x,y),z) == Nat.add(x,Nat.add(y,z)) : Nat}:
  match x:
    case 0n: {==}
    case 1n+ +a:
      %group(a,y,z) : {1n+Nat.add(Nat.add(a,y),z) == 1n+_ : Nat}
      {==}

def cast(+x: Nat, +y: Nat, +w: Nat, eq: {x == y : Nat}, fit: Z.Below(x,w)) -> Z.Below(y,w):
  %eq : Z.Below(_,w)
  fit

# No row is left once the two ends meet.
def met(+x: Nat, +y: Nat, eq: {y == Nat.add(x,0n) : Nat}, a: {Z.high(63n,x) == False{} : Bool}) -> {L.less(x,y) == False{} : Bool}:
  %Equal.sym(Nat,y,x,Equal.trans(Nat,y,Nat.add(x,0n),x,eq,A.right_zero(x))) : {L.less(x,_) == False{} : Bool}
  %Equal.sym(Bool,Z.high(63n,x),False{},a) : {Cmp.is_lt(Z.order(_,_,x,x)) == False{} : Bool}
  R.same(x)

def slide(+f: Nat, +i: Nat, +e: Nat) -> {Nat.add(Nat.add(f,i),1n+e) == Nat.add(Nat.add(f,1n+i),e) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(f,i),1n+e),1n+Nat.add(Nat.add(f,i),e),A.right_succ(Nat.add(f,i),e)) :
    {_ == Nat.add(Nat.add(f,1n+i),e) : Nat}
  %Equal.sym(Nat,Nat.add(f,1n+i),1n+Nat.add(f,i),A.right_succ(f,i)) :
    {1n+Nat.add(Nat.add(f,i),e) == Nat.add(_,e) : Nat}
  {==}

# The same facts with the width kept behind a name.
def positive(+w: Nat, wide: {62n == w : Nat}, +x: Nat, fit: Z.Below(x,Z.weight(w))) -> {Z.high(63n,x) == False{} : Bool}:
  %Equal.sym(Nat,62n,w,wide) : {Z.high(1n+_,x) == False{} : Bool}
  bare(w,x,fit)

def sum(+w: Nat, wide: {62n == w : Nat}, +x: Nat, +y: Nat, fit: Z.Below(Nat.add(x,y),Z.weight(w))) -> {L.plus(x,y) == Nat.add(x,y) : Nat}:
  %Equal.sym(Nat,62n,w,wide) : {S.sum(2n+_,x,y) == Nat.add(x,y) : Nat}
  added(w,x,y,fit)

def sum_fits(+w: Nat, wide: {62n == w : Nat}, p: S.Policy, +x: Nat, +y: Nat, fit: Z.Below(Nat.add(x,y),Z.weight(w))) -> {L.fits(p,S.Plus{},x,y) == True{} : Bool}:
  match p:
    case S.Exact{}:
      %Equal.sym(Nat,62n,w,wide) : {S.safe(S.Plus{},1n+_,x,y) == True{} : Bool}
      roomy(w,x,y,fit)
    case S.Modulo{m}: {==}

def next_row(+w: Nat, wide: {62n == w : Nat}, +i: Nat, fit: Z.Below(1n+i,Z.weight(w))) -> {L.plus(i,1n) == 1n+i : Nat}:
  Equal.trans(Nat,L.plus(i,1n),Nat.add(i,1n),1n+i,
    sum(w,wide,i,1n,cast(1n+i,Nat.add(i,1n),Z.weight(w),Equal.sym(Nat,Nat.add(i,1n),1n+i,one(i)),fit)),one(i))

def next_fits(+w: Nat, wide: {62n == w : Nat}, +p: S.Policy, +i: Nat, fit: Z.Below(1n+i,Z.weight(w))) -> {L.fits(p,S.Plus{},i,1n) == True{} : Bool}:
  sum_fits(w,wide,p,i,1n,cast(1n+i,Nat.add(i,1n),Z.weight(w),Equal.sym(Nat,Nat.add(i,1n),1n+i,one(i)),fit))

def moved(+x: Nat, +y: Nat, +w: Nat, eq: {x == y : Nat}, fit: {Nat.is_lt(x,w) == True{} : Bool}) -> {Nat.is_lt(y,w) == True{} : Bool}:
  %eq : {Nat.is_lt(_,w) == True{} : Bool}
  fit

# With d rows left, every read, sum and step is within bounds.
def scan(n: Nat, +w: Nat, +wide: {62n == w : Nat}, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +f: Nat, +c: Nat, +i: Nat, d: Nat,
         +eq: {c == Nat.add(i,d) : Nat}, room: Z.Below(d,n), +small: {Nat.is_lt(c,Z.weight(w)) == True{} : Bool},
         +end: {Nat.is_lt(Nat.add(Nat.add(f,i),d),Z.weight(w)) == True{} : Bool}, +rows: {Nat.is_lt(Nat.add(Nat.add(f,i),d),1n+S.rows(xs)) == True{} : Bool}) ->
  Answers(L.scan(n,p,xs,x,f,c,i)):
  match n d:
    case 0n _: Empty.absurd(Answers(L.scan(0n,p,xs,x,f,c,i)),nothing(d,room))
    case 1n+ +k 0n:
      +j = L.plus(f,i)
      +go = L.need(L.fits(p,S.Plus{},f,i),L.need(Nat.is_lt(j,S.rows(xs)),Bool.pick(L.Reply,Nat.is_eq(L.key(xs,j),x),L.At{j},
        L.need(L.fits(p,S.Plus{},i,1n),L.scan(k,p,xs,x,f,c,L.plus(i,1n))))))
      %Equal.sym(Bool,L.less(i,c),False{},met(i,c,eq,positive(w,wide,i,cast(c,i,Z.weight(w),Equal.trans(Nat,c,Nat.add(i,0n),i,eq,A.right_zero(i)),strict(c,Z.weight(w),small))))) :
        Answers(Bool.pick(L.Reply,_,go,L.Missing{}))
      missing()
    case 1n+ +k 1n+ +e:
      +j = Nat.add(f,i)
      +fj = inside(j,Z.weight(w),under(j,1n+e,Z.weight(w),strict(Nat.add(j,1n+e),Z.weight(w),end)))
      +si = inside(1n+i,Z.weight(w),under(1n+i,e,Z.weight(w),cast(c,1n+Nat.add(i,e),Z.weight(w),Equal.trans(Nat,c,Nat.add(i,1n+e),1n+Nat.add(i,e),eq,A.right_succ(i,e)),strict(c,Z.weight(w),small))))
      low = under(j,e,S.rows(xs),cast(Nat.add(j,1n+e),1n+Nat.add(j,e),1n+S.rows(xs),A.right_succ(j,e),strict(Nat.add(j,1n+e),1n+S.rows(xs),rows)))
      %Equal.sym(Nat,L.plus(f,i),j,sum(w,wide,f,i,strict(j,Z.weight(w),fj))) :
        Answers(Bool.pick(L.Reply,L.less(i,c),L.need(L.fits(p,S.Plus{},f,i),L.need(Nat.is_lt(_,S.rows(xs)),
          Bool.pick(L.Reply,Nat.is_eq(L.key(xs,_),x),L.At{_},L.need(L.fits(p,S.Plus{},i,1n),L.scan(k,p,xs,x,f,c,L.plus(i,1n)))))),L.Missing{}))
      %Equal.sym(Nat,L.plus(i,1n),1n+i,next_row(w,wide,i,strict(1n+i,Z.weight(w),si))) :
        Answers(Bool.pick(L.Reply,L.less(i,c),L.need(L.fits(p,S.Plus{},f,i),L.need(Nat.is_lt(j,S.rows(xs)),
          Bool.pick(L.Reply,Nat.is_eq(L.key(xs,j),x),L.At{j},L.need(L.fits(p,S.Plus{},i,1n),L.scan(k,p,xs,x,f,c,_))))),L.Missing{}))
      +next = L.scan(k,p,xs,x,f,c,1n+i)
      +after = L.need(L.fits(p,S.Plus{},i,1n),next)
      +found = Bool.pick(L.Reply,Nat.is_eq(L.key(xs,j),x),L.At{j},after)
      +read = L.need(Nat.is_lt(j,S.rows(xs)),found)
      before(L.less(i,c),L.need(L.fits(p,S.Plus{},f,i),read),
        needed(L.fits(p,S.Plus{},f,i),read,sum_fits(w,wide,p,f,i,strict(j,Z.weight(w),fj)),
        needed(Nat.is_lt(j,S.rows(xs)),found,inside(j,S.rows(xs),low),
        hit(Nat.is_eq(L.key(xs,j),x),j,after,
        needed(L.fits(p,S.Plus{},i,1n),next,next_fits(w,wide,p,i,strict(1n+i,Z.weight(w),si)),
        scan(k,w,wide,p,xs,x,f,c,1n+i,e,
          Equal.trans(Nat,c,Nat.add(i,1n+e),1n+Nat.add(i,e),eq,A.right_succ(i,e)),room,small,
          moved(Nat.add(j,1n+e),Nat.add(Nat.add(f,1n+i),e),Z.weight(w),slide(f,i,e),end),
          moved(Nat.add(j,1n+e),Nat.add(Nat.add(f,1n+i),e),1n+S.rows(xs),slide(f,i,e),rows)))))))

def gap(+low: Nat, +high: Nat, +s: Nat, eq: {high == Nat.add(low,s) : Nat}) -> {L.minus(high,low) == s : Nat}:
  %Equal.sym(Nat,high,Nat.add(low,s),eq) : {L.minus(_,low) == s : Nat}
  rest(low,s,64n)

def shifted(+w: Nat, wide: {62n == w : Nat}, +low: Nat, +high: Nat, +s: Nat, eq: {high == Nat.add(low,s) : Nat},
            fit: Z.Below(s,Z.weight(w))) -> {S.signed_shift(L.minus(high,low),1n) == B.half(s) : Nat}:
  %Equal.sym(Nat,L.minus(high,low),s,gap(low,high,s,eq)) : {S.signed_shift(_,1n) == B.half(s) : Nat}
  half(s,positive(w,wide,s,fit))

def centre(+low: Nat, +high: Nat, +h: Nat, shift: {S.signed_shift(L.minus(high,low),1n) == h : Nat},
           sum: {L.plus(low,h) == Nat.add(low,h) : Nat}) -> {L.middle(low,high) == Nat.add(low,h) : Nat}:
  %Equal.sym(Nat,S.signed_shift(L.minus(high,low),1n),h,shift) : {L.plus(low,_) == Nat.add(low,h) : Nat}
  sum

# The upper end is one past the middle row plus what is above it.
def split(+low: Nat, +t: Nat) ->
  {Nat.add(low,1n+t) == 1n+Nat.add(Nat.add(low,B.half(1n+t)),B.half(t)) : Nat}:
  %Equal.sym(Nat,Nat.add(low,1n+t),1n+Nat.add(low,t),A.right_succ(low,t)) :
    {_ == 1n+Nat.add(Nat.add(low,B.half(1n+t)),B.half(t)) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(low,B.half(1n+t)),B.half(t)),Nat.add(low,Nat.add(B.half(1n+t),B.half(t))),
    group(low,B.half(1n+t),B.half(t))) : {1n+Nat.add(low,t) == 1n+_ : Nat}
  %Equal.sym(Nat,Nat.add(B.half(1n+t),B.half(t)),t,parts(t)) : {1n+Nat.add(low,t) == 1n+Nat.add(low,_) : Nat}
  {==}

# Half of a range fits in one bit less.
def halved(k: Nat, t: Nat, room: Z.Below(1n+t,Z.weight(1n+k))) -> Z.Below(B.half(1n+t),Z.weight(k)):
  B.halves(1n+t,Z.weight(k),room)

def lesser(k: Nat, +t: Nat, room: Z.Below(1n+t,Z.weight(1n+k))) -> Z.Below(B.half(t),Z.weight(k)):
  +k = k
  B.halves(t,Z.weight(k),B.lower(t,Z.weight(1n+k),room))

# Each round leaves at most half of the rows, so one round for each bit
# of their number is enough.
def halve(n: Nat, +w: Nat, +wide: {62n == w : Nat}, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +low: Nat, +high: Nat, s: Nat,
          +eq: {high == Nat.add(low,s) : Nat}, +room: {Nat.is_lt(s,Z.weight(n)) == True{} : Bool},
          +end: {Nat.is_lt(high,Z.weight(w)) == True{} : Bool}, +rows: {Nat.is_lt(high,1n+S.rows(xs)) == True{} : Bool}) ->
  Answers(L.halve(1n+n,p,xs,x,low,high)):
  match n s:
    case +n 0n:
      +j = L.middle(low,high)
      +go = L.need(L.fits(p,S.Minus{},high,low),L.need(L.fits(p,S.Plus{},low,S.signed_shift(L.minus(high,low),1n)),
        L.need(Nat.is_lt(j,S.rows(xs)),Bool.pick(L.Reply,Nat.is_eq(L.key(xs,j),x),L.At{j},Bool.pick(L.Reply,L.less(L.key(xs,j),x),
          L.need(L.fits(p,S.Plus{},j,1n),L.halve(n,p,xs,x,L.plus(j,1n),high)),L.halve(n,p,xs,x,low,j))))))
      %Equal.sym(Bool,L.less(low,high),False{},met(low,high,eq,positive(w,wide,low,
        cast(high,low,Z.weight(w),Equal.trans(Nat,high,Nat.add(low,0n),low,eq,A.right_zero(low)),strict(high,Z.weight(w),end))))) :
        Answers(Bool.pick(L.Reply,_,go,L.Missing{}))
      missing()
    case 0n 1n+ +t: Empty.absurd(Answers(L.halve(1n,p,xs,x,low,high)),nothing(t,strict(1n+t,1n,room)))
    case 1n+ +m 1n+ +t:
      +h = B.half(1n+t)
      +g = B.half(t)
      +j = Nat.add(low,h)
      +top = Equal.trans(Nat,high,Nat.add(low,1n+t),1n+Nat.add(j,g),eq,split(low,t))
      +above = moved(high,1n+Nat.add(j,g),Z.weight(w),top,end)
      +next = inside(1n+j,Z.weight(w),under(1n+j,g,Z.weight(w),strict(1n+Nat.add(j,g),Z.weight(w),above)))
      +here = inside(j,Z.weight(w),B.lower(j,Z.weight(w),strict(1n+j,Z.weight(w),next)))
      +read = inside(j,S.rows(xs),under(j,g,S.rows(xs),strict(1n+Nat.add(j,g),1n+S.rows(xs),moved(high,1n+Nat.add(j,g),1n+S.rows(xs),top,rows))))
      +size : Nat = 1n+t
      fit = under(size,low,Z.weight(w),cast(high,Nat.add(size,low),Z.weight(w),Equal.trans(Nat,high,Nat.add(low,size),Nat.add(size,low),eq,A.swap(low,size)),strict(high,Z.weight(w),end)))
      +shift = shifted(w,wide,low,high,size,eq,fit)
      +mid = centre(low,high,h,shift,sum(w,wide,low,h,strict(j,Z.weight(w),here)))
      %Equal.sym(Nat,L.middle(low,high),j,mid) :
        Answers(L.halved(L.less(low,high),L.fits(p,S.Minus{},high,low),L.fits(p,S.Plus{},low,S.signed_shift(L.minus(high,low),1n)),Nat.is_lt(_,S.rows(xs)),
          Nat.is_eq(L.key(xs,_),x),L.less(L.key(xs,_),x),L.fits(p,S.Plus{},_,1n),_,
          L.halve(1n+m,p,xs,x,L.plus(_,1n),high),L.halve(1n+m,p,xs,x,low,_)))
      %Equal.sym(Nat,S.signed_shift(L.minus(high,low),1n),h,shift) :
        Answers(L.halved(L.less(low,high),L.fits(p,S.Minus{},high,low),L.fits(p,S.Plus{},low,_),Nat.is_lt(j,S.rows(xs)),
          Nat.is_eq(L.key(xs,j),x),L.less(L.key(xs,j),x),L.fits(p,S.Plus{},j,1n),j,
          L.halve(1n+m,p,xs,x,L.plus(j,1n),high),L.halve(1n+m,p,xs,x,low,j)))
      %Equal.sym(Nat,L.plus(j,1n),1n+j,next_row(w,wide,j,strict(1n+j,Z.weight(w),next))) :
        Answers(L.halved(L.less(low,high),L.fits(p,S.Minus{},high,low),L.fits(p,S.Plus{},low,h),Nat.is_lt(j,S.rows(xs)),
          Nat.is_eq(L.key(xs,j),x),L.less(L.key(xs,j),x),L.fits(p,S.Plus{},j,1n),j,
          L.halve(1n+m,p,xs,x,_,high),L.halve(1n+m,p,xs,x,low,j)))
      +upper = L.halve(1n+m,p,xs,x,1n+j,high)
      +lower = L.halve(1n+m,p,xs,x,low,j)
      +more = L.need(L.fits(p,S.Plus{},j,1n),upper)
      +side = Bool.pick(L.Reply,L.less(L.key(xs,j),x),more,lower)
      +found = Bool.pick(L.Reply,Nat.is_eq(L.key(xs,j),x),L.At{j},side)
      +looked = L.need(Nat.is_lt(j,S.rows(xs)),found)
      +summed = L.need(L.fits(p,S.Plus{},low,h),looked)
      before(L.less(low,high),L.need(L.fits(p,S.Minus{},high,low),summed),
        needed(L.fits(p,S.Minus{},high,low),summed,apart(p,high,low,positive(w,wide,high,strict(high,Z.weight(w),end)),
          positive(w,wide,low,under(low,h,Z.weight(w),strict(j,Z.weight(w),here)))),
        needed(L.fits(p,S.Plus{},low,h),looked,sum_fits(w,wide,p,low,h,strict(j,Z.weight(w),here)),
        needed(Nat.is_lt(j,S.rows(xs)),found,read,
        hit(Nat.is_eq(L.key(xs,j),x),j,side,
        either(L.less(L.key(xs,j),x),more,lower,
          needed(L.fits(p,S.Plus{},j,1n),upper,next_fits(w,wide,p,j,strict(1n+j,Z.weight(w),next)),
            halve(m,w,wide,p,xs,x,1n+j,high,g,top,inside(g,Z.weight(m),lesser(m,t,strict(1n+t,Z.weight(1n+m),room))),end,rows)),
          halve(m,w,wide,p,xs,x,low,j,h,{==},inside(h,Z.weight(m),halved(m,t,strict(1n+t,Z.weight(1n+m),room))),here,
            inside(j,1n+S.rows(xs),B.lower(j,1n+S.rows(xs),strict(1n+j,1n+S.rows(xs),read))))))))))

# What the entry condition says: the set is a row of its table, and an
# occupied set names rows of the table of alternatives.
def span(+xs: List<&2,List<&2,Nat>>, +a: Nat, +c: Nat) -> Bool:
  Bool.or(Nat.is_eq(D.wide(c),0n),Bool.and(Bool.and(Bool.not(Cmp.is_lt(Z.compare32(a,0n))),Bool.not(Cmp.is_lt(Z.compare32(c,0n)))),
    Nat.is_le(Nat.add(D.wide(a),D.wide(c)),S.rows(xs))))

def entry(+sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +set: Nat) -> Bool:
  Bool.and(Nat.is_lt(set,S.rows(sets)),span(xs,S.cell(S.row_at(sets,set),0n),S.cell(S.row_at(sets,set),1n)))

def left(a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: impossible({False{} == True{} : Bool},ok)

def right(a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: impossible({b == True{} : Bool},ok)

def unsigned(+top: Bool, +d: Nat, ok: {Bool.not(Cmp.is_lt(Z.order(top,False{},d,0n))) == True{} : Bool}) -> {top == False{} : Bool}:
  match top:
    case False{}: {==}
    case True{}: impossible({True{} == False{} : Bool},ok)

def bounded(+k: Nat, +x: Nat, small: {Z.high(k,x) == False{} : Bool}) -> Z.Below(x,Z.weight(k)):
  %small : O.Half(_,Z.weight(k),x)
  O.sign(k,x)

# A nonnegative i32 is its own i64 value.
def itself(+x: Nat, sign: {Z.high(31n,x) == False{} : Bool}) -> {D.wide(x) == x : Nat}:
  %Equal.sym(Bool,Z.high(31n,x),False{},sign) : {B.fill(_,32n,32n,x) == x : Nat}
  {==}

def twice(x: Nat) -> {Nat.add(x,x) == Z.twice(x) : Nat}:
  match x:
    case 0n: {==}
    case 1n+ +y:
      %Equal.sym(Nat,Nat.add(y,1n+y),1n+Nat.add(y,y),A.right_succ(y,y)) : {1n+_ == 2n+Z.twice(y) : Nat}
      %twice(y) : {2n+Nat.add(y,y) == 2n+_ : Nat}
      {==}

def doubled(k: Nat) -> {Nat.add(Z.weight(k),Z.weight(k)) == Z.weight(1n+k) : Nat}:
  twice(Z.weight(k))

def pair_sum(+k: Nat, +x: Nat, +y: Nat, a: Z.Below(x,Z.weight(k)), b: Z.Below(y,Z.weight(k))) -> Z.Below(Nat.add(x,y),Z.weight(1n+k)):
  %doubled(k) : Z.Below(Nat.add(x,y),_)
  H.grow(Nat.add(x,y),Nat.add(x,Z.weight(k)),Nat.add(Z.weight(k),Z.weight(k)),A.offset_below(x,y,Z.weight(k),b),
    A.weaken(Nat.add(x,Z.weight(k)),Nat.add(Z.weight(k),Z.weight(k)),
      cast(Nat.add(Z.weight(k),x),Nat.add(x,Z.weight(k)),Nat.add(Z.weight(k),Z.weight(k)),A.swap(Z.weight(k),x),A.offset_below(Z.weight(k),x,Z.weight(k),a))))

def shorter(+h: Nat, +n: Nat, +x: Nat, fit: Z.Below(x,Z.weight(h)), less: Z.Below(h,n)) -> Z.Below(x,Z.weight(n)):
  H.grow(x,Z.weight(h),Z.weight(n),fit,A.weaken(Z.weight(h),Z.weight(n),T.small(h,n,less)))

def atmost(+x: Nat, +n: Nat, le: {Nat.is_le(x,n) == True{} : Bool}) -> {Nat.is_lt(x,1n+n) == True{} : Bool}:
  %Equal.sym(Bool,Nat.is_lt(x,1n+n),Nat.is_le(x,n),Z.closed(x,n)) : {_ == True{} : Bool}
  le

def few_rows(+c: Nat, low: {Z.high(63n,c) == False{} : Bool}, few: {L.less(c,8n) == True{} : Bool}) -> {Nat.is_lt(c,8n) == True{} : Bool}:
  %low : {Cmp.is_lt(Z.order(_,False{},c,8n)) == True{} : Bool}
  few

# Fewer than eight rows are read in order, and more by halving.
def begun(b: Bool, +n: Nat, +w: Nat, +wide: {62n == w : Nat}, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +f: Nat, +c: Nat,
          same: {L.less(c,8n) == b : Bool}, few: Z.Below(8n,2n+n), low: {Z.high(63n,c) == False{} : Bool},
          room: {Nat.is_lt(c,Z.weight(n)) == True{} : Bool}, +small: {Nat.is_lt(c,Z.weight(w)) == True{} : Bool},
          +end: {Nat.is_lt(Nat.add(f,c),Z.weight(w)) == True{} : Bool}, +rows: {Nat.is_lt(Nat.add(f,c),1n+S.rows(xs)) == True{} : Bool}) ->
  Answers(Bool.pick(L.Reply,b,L.scan(1n+n,p,xs,x,f,c,0n),
    L.need(L.fits(p,S.Plus{},f,c),L.halve(1n+n,p,xs,x,f,L.plus(f,c))))):
  match b:
    case True{}:
      +zero = Equal.sym(Nat,Nat.add(f,0n),f,A.right_zero(f))
      scan(1n+n,w,wide,p,xs,x,f,c,0n,c,{==},H.grow(c,8n,1n+n,strict(c,8n,few_rows(c,low,same)),few),small,
        (%zero : {Nat.is_lt(Nat.add(_,c),Z.weight(w)) == True{} : Bool} end),
        (%zero : {Nat.is_lt(Nat.add(_,c),1n+S.rows(xs)) == True{} : Bool} rows))
    case False{}:
      %Equal.sym(Nat,L.plus(f,c),Nat.add(f,c),sum(w,wide,f,c,strict(Nat.add(f,c),Z.weight(w),end))) :
        Answers(L.need(L.fits(p,S.Plus{},f,c),L.halve(1n+n,p,xs,x,f,_)))
      needed(L.fits(p,S.Plus{},f,c),L.halve(1n+n,p,xs,x,f,Nat.add(f,c)),sum_fits(w,wide,p,f,c,strict(Nat.add(f,c),Z.weight(w),end)),
        halve(n,w,wide,p,xs,x,f,Nat.add(f,c),c,{==},room,end,rows))

# An occupied set, whose first row and count are nonnegative.
def occupied(+h: Nat, +n: Nat, +w: Nat, +wide: {62n == w : Nat}, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +f: Nat, +c: Nat,
             first: {Nat.is_lt(f,Z.weight(h)) == True{} : Bool}, +count: {Nat.is_lt(c,Z.weight(h)) == True{} : Bool},
             few: Z.Below(8n,2n+n), deep: Z.Below(h,n), under: Z.Below(h,w), over: Z.Below(1n+h,w),
             rows: {Nat.is_le(Nat.add(f,c),S.rows(xs)) == True{} : Bool}) ->
  Answers(Bool.pick(L.Reply,L.less(c,8n),L.scan(1n+n,p,xs,x,f,c,0n),
    L.need(L.fits(p,S.Plus{},f,c),L.halve(1n+n,p,xs,x,f,L.plus(f,c))))):
  +small = inside(c,Z.weight(w),shorter(h,w,c,strict(c,Z.weight(h),count),under))
  begun(L.less(c,8n),n,w,wide,p,xs,x,f,c,{==},few,positive(w,wide,c,strict(c,Z.weight(w),small)),
    inside(c,Z.weight(n),shorter(h,n,c,strict(c,Z.weight(h),count),deep)),small,
    inside(Nat.add(f,c),Z.weight(w),shorter(1n+h,w,Nat.add(f,c),pair_sum(h,f,c,strict(f,Z.weight(h),first),strict(c,Z.weight(h),count)),over)),
    atmost(Nat.add(f,c),S.rows(xs),rows))

# The fields of the set decide which of the two loops runs.
def held(b: Bool, +n: Nat, +same: {1n+n == 65n : Nat}, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +x: Nat, +a: Nat, +c: Nat,
         ok: {Bool.or(b,Bool.and(Bool.and(Bool.not(Cmp.is_lt(Z.compare32(a,0n))),Bool.not(Cmp.is_lt(Z.compare32(c,0n)))),
           Nat.is_le(Nat.add(D.wide(a),D.wide(c)),S.rows(xs)))) == True{} : Bool}) ->
  Answers(Bool.pick(L.Reply,b,L.Missing{},Bool.pick(L.Reply,L.less(D.wide(c),8n),L.scan(1n+n,p,xs,x,D.wide(a),D.wide(c),0n),
    L.need(L.fits(p,S.Plus{},D.wide(a),D.wide(c)),L.halve(1n+n,p,xs,x,D.wide(a),L.plus(D.wide(a),D.wide(c))))))):
  match b:
    case True{}: missing()
    case False{}:
      +na = Bool.not(Cmp.is_lt(Z.compare32(a,0n)))
      +nc = Bool.not(Cmp.is_lt(Z.compare32(c,0n)))
      +fit = Nat.is_le(Nat.add(D.wide(a),D.wide(c)),S.rows(xs))
      +all : {Bool.and(Bool.and(na,nc),fit) == True{} : Bool} = ok
      +signs = left(Bool.and(na,nc),fit,all)
      +sa = unsigned(Z.high(31n,a),a,left(na,nc,signs))
      +sc = unsigned(Z.high(31n,c),c,right(na,nc,signs))
      +rows = right(Bool.and(na,nc),fit,all)
      +ea = Equal.sym(Nat,D.wide(a),a,itself(a,sa))
      +ec = Equal.sym(Nat,D.wide(c),c,itself(c,sc))
      occupied(31n,n,62n,{==},p,xs,x,D.wide(a),D.wide(c),
        (%ea : {Nat.is_lt(_,Z.weight(31n)) == True{} : Bool} inside(a,Z.weight(31n),bounded(31n,a,sa))),
        (%ec : {Nat.is_lt(_,Z.weight(31n)) == True{} : Bool} inside(c,Z.weight(31n),bounded(31n,c,sc))),
        (%Equal.sym(Nat,1n+n,65n,same) : Z.Below(8n,1n+_) Unit{}),(%Equal.sym(Nat,1n+n,65n,same) : Z.Below(32n,_) Unit{}),Unit{},Unit{},rows)

def answered(+n: Nat, +same: {1n+n == 65n : Nat}, +p: S.Policy, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +set: Nat, +x: Nat,
             +ok: {entry(sets,xs,set) == True{} : Bool}) -> Answers(L.find(1n+n,p,sets,xs,set,x)):
  +a = S.cell(S.row_at(sets,set),0n)
  +c = S.cell(S.row_at(sets,set),1n)
  needed(Nat.is_lt(set,S.rows(sets)),L.chosen(1n+n,p,xs,x,D.wide(a),D.wide(c)),left(Nat.is_lt(set,S.rows(sets)),span(xs,a,c),ok),
    held(Nat.is_eq(D.wide(c),0n),n,same,p,xs,x,a,c,right(Nat.is_lt(set,S.rows(sets)),span(xs,a,c),ok)))

def paced(k: Nat, +n: Nat) -> {S.paced(k,n) == n : Nat}:
  match k:
    case 0n: {==}
    case 1n+j: paced(j,n)

def rounds(+n: Nat, +same: {1n+n == 65n : Nat}, +p: S.Policy, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +set: Nat, +x: Nat,
           +ok: {entry(sets,xs,S.bits64(set)) == True{} : Bool}) -> Answers(L.result(p,sets,xs,set,x)):
  %Equal.trans(Nat,1n+n,65n,S.paced(S.rows(xs),65n),same,Equal.sym(Nat,S.paced(S.rows(xs),65n),65n,paced(S.rows(xs),65n))) :
    Answers(L.find(_,p,sets,xs,S.bits64(set),S.bits64(x)))
  answered(n,same,p,sets,xs,S.bits64(set),S.bits64(x),ok)

def total(+p: S.Policy, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +set: Nat, +x: Nat,
          +ok: {entry(sets,xs,S.bits64(set)) == True{} : Bool}) -> Answers(L.result(p,sets,xs,set,x)):
  rounds(64n,{==},p,sets,xs,set,x,ok)

def bit(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{b}}: b
    case _: False{}

def truth(+b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: impossible({False{} == True{} : Bool},%ok : {False{} == bit(_) : Bool} {==})
