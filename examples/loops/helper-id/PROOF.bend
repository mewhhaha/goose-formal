import Base
import ./LoopAgreement.bend as Agreement
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Append.bend as Append
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires
import ./Residue.bend as R
import ./Bounds.bend as A
import ./Countdown.bend as Count
import ./DecimalRun.bend as D
import ./DecimalStep.bend as N
import ./DecimalScan.bend as Scan
import ./DecimalText.bend as Text
import ./FloatFold.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as M

# Each step starts below 2^59. Ten times the old value plus
# one digit is less than sixteen times the previous bound.
def sixteen(n: Nat) -> Nat:
  Z.twice(Z.twice(Z.twice(Z.twice(n))))

def more(k: Nat, +x: Nat, +b: Nat, p: Z.Below(x,b)) -> Z.Below(x,Nat.add(k,b)):
  match k:
    case 0n: p
    case 1n+ +j: A.weaken(x,Nat.add(j,b),more(j,x,b,p))

def grow(n: Nat, b: Nat, +d: Nat, p: Z.Below(n,b), digit: Z.Below(d,10n)) ->
  Z.Below(N.next(n,d),sixteen(b)):
  match n b:
    case +i 0n:
      Empty.absurd(Z.Below(N.next(i,d),sixteen(0n)),p)
    case 0n 1n+j:
      A.room(d,10n,6n+sixteen(j),digit)
    case 1n+ +i 1n+ +j:
      more(6n,N.next(i,d),sixteen(j),grow(i,j,d,p,digit))

def unroll(b: Bool, k: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool},
        %Equal.sym(Bool,False{},True{},k) : A.Truth(_)
        Unit{})

def low_limit(+n: Nat, +limit: Nat, fits: {Z.fits(59n,limit) == True{} : Bool},
              order: N.Clear(63n,limit) & D.Under(n,limit)) -> Z.Below(n,Z.weight(59n)):
  (neg,lt) = order
  +clear: {Bool.not(Z.high(59n,limit)) == True{} : Bool} =
    %neg : {Bool.or(_,Bool.not(Z.high(59n,limit))) == True{} : Bool}
    fits
  F.strict(n,limit,Z.weight(59n),A.weaken(n,limit,D.low(n,limit,lt)),
    N.small(59n,limit,unroll(Z.high(59n,limit),clear)))

def under(+n: Nat, +limit: Nat, a: N.Clear(63n,n), less: {Cmp.is_lt(Z.compare(n,limit)) == True{} : Bool},
          fits: {Z.fits(59n,limit) == True{} : Bool}) -> Z.Below(n,Z.weight(59n)):
  low_limit(n,limit,fits,D.bounded(Z.high(63n,limit),n,limit,
    %a : {Cmp.is_lt(Z.order(_,Z.high(63n,limit),n,limit)) == True{} : Bool}
    less))

def digit_room(+w: Nat, +n: Nat, +d: Nat, p: Z.Below(n,Z.weight(w)), digit: Z.Below(d,10n)) ->
  N.Clear(4n+w,N.next(n,d)):
  N.flag(4n+w,N.next(n,d),grow(n,Z.weight(w),d,p,digit))

def safe(+n: Nat, +limit: Nat, +d: Nat, a: N.Clear(63n,n), less: {Cmp.is_lt(Z.compare(n,limit)) == True{} : Bool},
         fits: {Z.fits(59n,limit) == True{} : Bool}, digit: Z.Below(d,10n)) -> N.Clear(63n,N.next(n,d)):
  digit_room(59n,n,d,under(n,limit,a,less,fits),digit)

def Answer(+v: S.Value) -> Type:
  &a:S.Atom -> {v == S.Good{a} : S.Value}

def Flag(+v: S.Value) -> Type:
  &b:Bool -> {v == S.bit(b) : S.Value}

def obvious(+b: Bool) -> Flag(S.bit(b)):
  (b,{==})

def either(+a: Bool, +b: S.Value) -> S.Value:
  S.choose(S.bit(a),S.bit(True{}),b)

def select(k: Bool, +b: S.Value, r: Flag(b)) -> Flag(either(k,b)):
  match k:
    case True{}: (True{},{==})
    case False{}: r

def joined(+a: S.Value, +b: S.Value, l: Flag(a), r: Flag(b)) ->
  Flag(S.binary(S.Or{},S.Exact{},a,b)):
  (+k,proof) = l
  %Equal.sym(S.Value,a,S.bit(k),proof) : Flag(S.binary(S.Or{},S.Exact{},_,b))
  select(k,b,r)

def between(+x: Nat, +lo: Nat, +hi: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Ge{},S.Exact{},S.word(x),S.word(lo)),S.binary(S.Le{},S.Exact{},S.word(x),S.word(hi)))

def compare(+x: Nat, +lo: Nat, +hi: Nat) -> Flag(between(x,lo,hi)):
  (Bool.and(Nat.is_ge(x,lo),Nat.is_le(x,hi)),D.conjunction(Nat.is_ge(x,lo),Nat.is_le(x,hi)))

def mark(+x: Nat) -> S.Value:
  S.bit(Nat.is_eq(x,95n))

def digits(+x: Nat) -> S.Value:
  S.binary(S.Or{},S.Exact{},mark(x),between(x,48n,57n))

def lower(+x: Nat) -> S.Value:
  S.binary(S.Or{},S.Exact{},digits(x),between(x,97n,122n))

def letter(+x: Nat) -> Flag(M.fn700916(S.word(x))):
  joined(lower(x),between(x,65n,90n),
    joined(digits(x),between(x,97n,122n),
      joined(mark(x),between(x,48n,57n),obvious(Nat.is_eq(x,95n)),compare(x,48n,57n)),compare(x,97n,122n)),compare(x,65n,90n))

def yes_or_no(+n: Nat, test: Bool) ->
  Answer(S.choose(S.bit(test),S.boundary(True{},0n),S.word(n))):
  match test:
    case True{}: (S.Limit{True{},0n},{==})
    case False{}: (S.Word{n},{==})

def reply(+n: Nat, +test: S.Value, h: Flag(test)) ->
  Answer(S.choose(test,S.boundary(True{},0n),S.word(n))):
  (+b,k) = h
  %Equal.sym(S.Value,test,S.bit(b),k) : Answer(S.choose(_,S.boundary(True{},0n),S.word(n)))
  yes_or_no(n,b)

def lookup(+data: List<&2,Nat>, +i: Nat, +inside: D.Under(i,S.count(data))) ->
  {Scan.byte(S.view(data),S.word(i)) == S.word(Count.element(data,i)) : S.Value}:
  +x = S.word(Count.element(data,i))
  +here = Nat.is_lt(i,S.count(data))
  %Count.fetched(data,i) : {S.within(here,_) == x : S.Value}
  +out = S.within(here,x)
  %Equal.sym(Bool,here,True{},inside) : {S.within(_,out) == x : S.Value}
  %Equal.sym(Bool,here,True{},inside) : {S.within(_,x) == x : S.Value}
  {==}

def final_test(+n: Nat, +limit: Nat, +inside: Bool, +b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_ge(Z.compare(n,limit))),
    S.binary(S.And{},S.Exact{},S.bit(inside),M.fn700916(b)))

def final(+n: Nat, +limit: Nat, +inside: Bool, +b: S.Value) -> S.Value:
  S.choose(final_test(n,limit,inside,b),S.boundary(True{},0n),S.word(n))

def outside(+n: Nat, +limit: Nat, +b: S.Value) -> Answer(final(n,limit,False{},b)):
  +cmp = Cmp.is_ge(Z.compare(n,limit))
  reply(n,final_test(n,limit,False{},b),joined(S.bit(cmp),S.bit(False{}),obvious(cmp),obvious(False{})))

def stopped(+n: Nat, +limit: Nat, +x: Nat) -> Answer(final(n,limit,True{},S.word(x))):
  +cmp = Cmp.is_ge(Z.compare(n,limit))
  reply(n,final_test(n,limit,True{},S.word(x)),joined(S.bit(cmp),M.fn700916(S.word(x)),obvious(cmp),letter(x)))

def Loop(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +to: Nat, +limit: Nat, +n: Nat, +i: Nat) -> Type:
  Answer(M.loop0_0(k,S.view(xs),S.word(start),S.word(to),S.word(limit),S.word(n),S.word(i)))

def Later(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +to: Nat, +limit: Nat, +i: Nat) -> Type:
  @+v:Nat -> @ok:N.Clear(63n,v) -> Loop(k,xs,start,to,limit,v,1n+i)

def step(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +to: Nat, +limit: Nat, +v: S.Value, +at: S.Value) -> S.Value:
  S.bind(at,+j => M.loop0_0(k,S.view(xs),S.word(start),S.word(to),S.word(limit),v,j))

def added(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +to: Nat, +limit: Nat, +v: S.Value, +at: S.Value) -> S.Value:
  S.bind(v,+n => step(k,xs,start,to,limit,n,at))

def move(+i: Nat) -> S.Value:
  Scan.moved(S.Exact{},S.word(i))

def value(+n: Nat, +b: S.Value) -> S.Value:
  N.accumulate(S.word(n),S.widen_unsigned(S.binary(S.WrapSub{8n},S.Exact{},b,S.word(48n))))

def update(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +to: Nat, +limit: Nat, +n: Nat, +i: Nat, +b: S.Value, +change: Bool) -> S.Value:
  S.choose(S.bit(change),added(k,xs,start,to,limit,value(n,b),move(i)),step(k,xs,start,to,limit,S.word(n),move(i)))

def decimal(+n: Nat, +x: Nat, +d: Nat, low: Z.Below(48n,1n+x), same: {Nat.sub(x,48n) == d : Nat},
            a: N.Clear(63n,n), b: N.Clear(63n,N.next(n,d))) ->
  {value(n,S.word(x)) == S.word(N.next(n,d)) : S.Value}:
  +raw = S.widen_unsigned(S.word(S.difference(8n,x,48n)))
  %Equal.sym(S.Value,raw,S.word(Nat.sub(x,48n)),D.value(x,low)) :
    {N.accumulate(S.word(n),_) == S.word(N.next(n,d)) : S.Value}
  %Equal.sym(Nat,Nat.sub(x,48n),d,same) :
    {N.accumulate(S.word(n),S.word(_)) == S.word(N.next(n,d)) : S.Value}
  N.updated(n,d,a,b)

def digits_step(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +to: Nat, +limit: Nat, +n: Nat, +i: Nat, +x: Nat,
                change: Bool, same: {Cmp.is_lt(Z.compare(n,limit)) == change : Bool}, range: D.Offset(48n,x),
                moved: D.Moved(i), +a: N.Clear(63n,n), fits: {Z.fits(59n,limit) == True{} : Bool},
                go: Later(k,xs,start,to,limit,i)) ->
  Answer(update(k,xs,start,to,limit,n,i,S.word(x),change)):
  match change:
    case True{}:
      (digit,low) = range
      +d = Nat.sub(x,48n)
      +b = safe(n,limit,d,a,same,fits,digit)
      +next = N.next(n,d)
      %Equal.sym(S.Value,value(n,S.word(x)),S.word(next),decimal(n,x,d,low,{==},a,b)) :
        Answer(added(k,xs,start,to,limit,_,move(i)))
      %Equal.sym(S.Value,move(i),S.word(1n+i),moved) :
        Answer(step(k,xs,start,to,limit,S.word(next),_))
      go(next,b)
    case False{}:
      %Equal.sym(S.Value,move(i),S.word(1n+i),moved) :
        Answer(step(k,xs,start,to,limit,S.word(n),_))
      go(n,a)

def choose_next(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +to: Nat, +limit: Nat, +n: Nat, +i: Nat, +b: S.Value,
                +inside: Bool, +test: S.Value) -> S.Value:
  S.choose(test,update(k,xs,start,to,limit,n,i,b,Cmp.is_lt(Z.compare(n,limit))),final(n,limit,inside,b))

def turn(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +to: Nat, +limit: Nat, +n: Nat, +i: Nat, +b: S.Value, +inside: Bool) -> S.Value:
  choose_next(k,xs,start,to,limit,n,i,b,inside,D.verdict(inside,b))

def scan(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +to: Nat, +limit: Nat, +n: Nat, +i: Nat, +x: Nat,
         is_digit: Bool, link: {Text.digit(x) == is_digit : Bool}, moved: D.Moved(i),
         a: N.Clear(63n,n), fits: {Z.fits(59n,limit) == True{} : Bool}, go: Later(k,xs,start,to,limit,i)) ->
  Answer(choose_next(k,xs,start,to,limit,n,i,S.word(x),True{},S.bit(is_digit))):
  match is_digit:
    case True{}:
      digits_step(k,xs,start,to,limit,n,i,x,Cmp.is_lt(Z.compare(n,limit)),{==},
        D.ranged(x,D.split(Nat.is_ge(x,48n),Nat.is_le(x,57n),link)),moved,a,fits,go)
    case False{}:
      stopped(n,limit,x)

def here(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +to: Nat, +limit: Nat, +n: Nat, +i: Nat,
         read: D.Under(i,S.count(xs)), moved: D.Moved(i), a: N.Clear(63n,n),
         fits: {Z.fits(59n,limit) == True{} : Bool}, go: Later(k,xs,start,to,limit,i)) ->
  Answer(turn(k,xs,start,to,limit,n,i,Scan.byte(S.view(xs),S.word(i)),True{})):
  +x = Count.element(xs,i)
  %Equal.sym(S.Value,Scan.byte(S.view(xs),S.word(i)),S.word(x),lookup(xs,i,read)) :
    Answer(turn(k,xs,start,to,limit,n,i,_,True{}))
  %Equal.sym(S.Value,D.verdict(True{},S.word(x)),S.bit(Text.digit(x)),D.tested(x)) :
    Answer(choose_next(k,xs,start,to,limit,n,i,S.word(x),True{},_))
  scan(k,xs,start,to,limit,n,i,x,Text.digit(x),{==},moved,a,fits,go)

def ordered(+i: Nat, +to: Nat, +left: N.Clear(63n,i), +right: N.Clear(63n,to),
            less: {Cmp.is_lt(Z.compare(i,to)) == True{} : Bool}) -> Z.Below(i,to):
  D.low(i,to,
    %left : {Cmp.is_lt(Z.order(_,False{},i,to)) == True{} : Bool}
    %right : {Cmp.is_lt(Z.order(Z.high(63n,i),_,i,to)) == True{} : Bool}
    less)

def consider(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +to: Nat, +limit: Nat, +n: Nat, +i: Nat,
             inside: Bool, +same: {Cmp.is_lt(Z.compare(i,to)) == inside : Bool},
             +left: N.Clear(63n,i), +right: N.Clear(63n,to), end: Z.Below(to,1n+S.count(xs)),
             a: N.Clear(63n,n), fits: {Z.fits(59n,limit) == True{} : Bool},
             next: @ok:Z.Below(i,to) -> @pos:N.Clear(63n,1n+i) -> Later(k,xs,start,to,limit,i)) ->
  Answer(turn(k,xs,start,to,limit,n,i,Scan.byte(S.view(xs),S.word(i)),inside)):
  match inside:
    case True{}:
      here(k,xs,start,to,limit,n,i,R.smaller(i,S.count(xs),F.through(i,to,S.count(xs),ordered(i,to,left,right,same),end)),
        D.advance(i,to,ordered(i,to,left,right,same),N.small(63n,to,right)),a,fits,
        next(ordered(i,to,left,right,same),D.clear_next(i,to,ordered(i,to,left,right,same),N.small(63n,to,right))))
    case False{}:
      outside(n,limit,Scan.byte(S.view(xs),S.word(i)))

# The remaining visits and the current position together stay above
# the exclusive end. The final iteration can always inspect its guard.
def conflict(i: Nat, to: Nat, lower: Z.Below(i,1n+to), upper: Z.Below(to,i)) -> Empty:
  match i to:
    case 0n 0n: upper
    case 0n 1n+r: upper
    case 1n+0n 0n: lower
    case 1n+1n+j 0n: lower
    case 1n+j 1n+r: conflict(j,r,lower,upper)

def fuel(+k: Nat, +i: Nat, +to: Nat, p: Z.Below(to,Nat.add(1n+k,i))) -> Z.Below(to,Nat.add(k,1n+i)):
  %Equal.sym(Nat,Nat.add(k,1n+i),1n+Nat.add(k,i),A.right_succ(k,i)) : Z.Below(to,_)
  p

def iterate(k: Nat, +xs: List<&2,Nat>, +start: Nat, +to: Nat, +limit: Nat, +n: Nat, +i: Nat,
            +left: N.Clear(63n,i), +right: N.Clear(63n,to), +end: D.Under(to,1n+S.count(xs)),
            a: N.Clear(63n,n), +fits: {Z.fits(59n,limit) == True{} : Bool},
            lower: Z.Below(i,1n+to), upper: Z.Below(to,Nat.add(k,i))) ->
  Loop(k,xs,start,to,limit,n,i):
  match k:
    case 0n:
      Empty.absurd(Loop(0n,xs,start,to,limit,n,i),conflict(i,to,lower,upper))
    case 1n+ +j:
      consider(j,xs,start,to,limit,n,i,Cmp.is_lt(Z.compare(i,to)),{==},left,right,D.low(to,1n+S.count(xs),end),a,fits,
        ok => pos => +v => small => iterate(j,xs,start,to,limit,v,1n+i,pos,right,end,small,fits,ok,fuel(j,i,to,upper)))

# Empty ranges short-circuit both reads. A nonempty range starts
# inside the slice and reserves one last visit after the final digit.
def first(+xs: List<&2,Nat>, +at: Nat, +to: Nat, +limit: Nat, +stale: Bool, +b: S.Value) -> S.Value:
  S.choose(S.binary(S.Or{},S.Exact{},
    S.binary(S.Or{},S.Exact{},S.bit(stale),S.binary(S.Lt{},S.Exact{},b,S.word(48n))),
    S.binary(S.Gt{},S.Exact{},b,S.word(57n))),S.boundary(True{},0n),
    M.loop0_0(1n+S.count(xs),S.view(xs),S.word(at),S.word(to),S.word(limit),S.word(0n),S.word(at)))

def either_flag(+a: Bool, +b: Bool) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b))

def initial(+yes: S.Value, low: Bool, high: Bool, ok: Answer(yes)) ->
  Answer(S.choose(either_flag(low,high),S.boundary(True{},0n),yes)):
  match low high:
    case True{} _: (S.Limit{True{},0n},{==})
    case False{} True{}: (S.Limit{True{},0n},{==})
    case False{} False{}: ok

def begun(+xs: List<&2,Nat>, +at: Nat, +to: Nat, +limit: Nat,
          +left: N.Clear(63n,at), right: N.Clear(63n,to), +end: D.Under(to,1n+S.count(xs)),
          +less: D.Under(at,to), fits: {Z.fits(59n,limit) == True{} : Bool}) ->
  Answer(first(xs,at,to,limit,False{},Scan.byte(S.view(xs),S.word(at)))):
  +x = Count.element(xs,at)
  +size = S.count(xs)
  +read = R.smaller(at,size,F.through(at,to,size,D.low(at,to,less),D.low(to,1n+size,end)))
  %Equal.sym(S.Value,Scan.byte(S.view(xs),S.word(at)),S.word(x),lookup(xs,at,read)) :
    Answer(first(xs,at,to,limit,False{},_))
  +yes = M.loop0_0(1n+size,S.view(xs),S.word(at),S.word(to),S.word(limit),S.word(0n),S.word(at))
  initial(yes,Nat.is_lt(x,48n),Nat.is_gt(x,57n),
    iterate(1n+size,xs,at,to,limit,0n,at,left,right,end,{==},fits,
      A.weaken(at,to,D.low(at,to,less)),A.room(to,1n+size,at,D.low(to,1n+size,end))))

def allowed(+positive: Bool, +within: Bool, +fits: Bool) -> S.Value:
  S.choose(S.bit(positive),S.choose(S.bit(within),S.bit(fits),S.bit(False{})),S.bit(False{}))

def bounds(+positive: Bool, +within: Bool, +fits: Bool, ok: {allowed(positive,within,fits) == S.bit(True{}) : S.Value}) ->
  {positive == True{} : Bool} & {within == True{} : Bool} & {fits == True{} : Bool}:
  match positive within:
    case True{} True{}: ({==},{==},Append.truth(fits,ok))
    case True{} False{}:
      Empty.absurd({True{} == True{} : Bool} & {False{} == True{} : Bool} & {fits == True{} : Bool},
        %Equal.sym(Bool,False{},True{},Append.truth(False{},ok)) : A.Truth(_)
        Unit{})
    case False{} +v:
      Empty.absurd({False{} == True{} : Bool} & {v == True{} : Bool} & {fits == True{} : Bool},
        %Equal.sym(Bool,False{},True{},Append.truth(False{},ok)) : A.Truth(_)
        Unit{})

def start(+xs: List<&2,Nat>, +at: Nat, +to: Nat, +limit: Nat, +left: N.Clear(63n,at),
          order: N.Clear(63n,to) & D.Under(at,to), end: {Nat.is_le(to,S.count(xs)) == True{} : Bool},
          fits: {Z.fits(59n,limit) == True{} : Bool}) ->
  Answer(first(xs,at,to,limit,False{},Scan.byte(S.view(xs),S.word(at)))):
  (right,less) = order
  begun(xs,at,to,limit,left,right,
    %Equal.sym(Bool,Nat.is_lt(to,1n+S.count(xs)),Nat.is_le(to,S.count(xs)),Z.closed(to,S.count(xs))) : {_ == True{} : Bool}
    end,less,fits)

def ready(+xs: List<&2,Nat>, +at: Nat, +to: Nat, +limit: Nat, active: {Cmp.is_ge(Z.compare(at,to)) == False{} : Bool},
          evidence: {Cmp.is_ge(Z.compare(at,0n)) == True{} : Bool} & {Nat.is_le(to,S.count(xs)) == True{} : Bool} &
            {Z.fits(59n,limit) == True{} : Bool}) ->
  Answer(first(xs,at,to,limit,False{},Scan.byte(S.view(xs),S.word(at)))):
  (positive,end,fits) = evidence
  +left = Count.sign(at,positive)
  start(xs,at,to,limit,left,D.bounded(Z.high(63n,to),at,to,
    %left : {Cmp.is_lt(Z.order(_,Z.high(63n,to),at,to)) == True{} : Bool}
    %Z.reverse(Z.compare(at,to)) : {_ == True{} : Bool}
    %Equal.sym(Bool,Cmp.is_ge(Z.compare(at,to)),False{},active) : {Bool.not(_) == True{} : Bool}
    {==}),end,fits)

def defined(+xs: List<&2,Nat>, +at: Nat, +to: Nat, +limit: Nat, stale: Bool,
            same: {Cmp.is_ge(Z.compare(at,to)) == stale : Bool},
            ok: {S.choose(S.bit(stale),S.bit(True{}),allowed(Cmp.is_ge(Z.compare(at,0n)),Nat.is_le(to,S.count(xs)),
                  Z.fits(59n,limit))) == S.bit(True{}) : S.Value}) ->
  Answer(first(xs,at,to,limit,stale,Scan.byte(S.view(xs),S.word(at)))):
  match stale:
    case True{}: (S.Limit{True{},0n},{==})
    case False{}:
      ready(xs,at,to,limit,same,bounds(Cmp.is_ge(Z.compare(at,0n)),Nat.is_le(to,S.count(xs)),Z.fits(59n,limit),ok))

def proved(+xs: List<&2,Nat>, +at: Nat, +to: Nat, +limit: Nat,
           ok: {G.eval(Requires.entry(),C.inputs(xs,at,to,limit),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  Answer(M.run(xs,at,to,limit)):
  +a = S.bits64(at)
  +b = S.bits64(to)
  defined(xs,a,b,S.bits64(limit),Cmp.is_ge(Z.compare(a,b)),{==},ok)

def translation(+xs: List<&2,Nat>, +at: Nat, +to: Nat, +limit: Nat) ->
  {M.run(xs,at,to,limit) == G.eval(C.tree(),C.inputs(xs,at,to,limit),S.Exact{}) : S.Value}:
  Agreement.translation(xs,at,to,limit)

def L.defined(xs,at,to,limit,ok):
  proved(xs,at,to,limit,ok)

def Safety.total(xs,at,to,limit,ok):
  L.defined(xs,at,to,limit,ok)

def Safety.satisfiable():
  ([],(0n,(0n,(0n,{==}))))
