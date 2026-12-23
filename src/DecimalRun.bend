import Base
import ./Bounds.bend as A
import ./ByteCursor.bend as B
import ./Complement.bend as C
import ./DecimalScan.bend as D
import ./DecimalStep.bend as N
import ./DecimalText.bend as T
import ./Product.bend as M
import ./Residue.bend as R
import ./FloatFold.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z

def Taken(xs: List<&2,Nat>) -> Type:
  match xs:
    case Nil{}: Empty
    case x <> t: Unit

def Under(+v: Nat, +n: Nat) -> Data:
  {Nat.is_lt(v,n) == True{} : Bool}

def low(+v: Nat, +n: Nat, less: Under(v,n)) -> Z.Below(v,n):
  R.below(v,n,
    %Equal.sym(Bool,Nat.is_lt(v,n),True{},less) : A.Truth(_)
    Unit{})

# A read at a position inside the text returns the head of the suffix.
def Look(+xs: List<&2,Nat>, +v: Nat, +x: Nat, +rest: List<&2,Nat>) -> Type:
  Under(v,S.count(xs)) &
    {S.within(Nat.is_lt(v,S.count(xs)),S.fetch(xs,v)) == S.word(x) : S.Value} &
    {T.drop(1n+v,xs) == rest : List<&2,Nat>}

def look(+xs: List<&2,Nat>, +v: Nat, +x: Nat, +rest: List<&2,Nat>, at: {T.drop(v,xs) == x <> rest : List<&2,Nat>}) ->
  Look(xs,v,x,rest):
  match xs v:
    case +data 0n:
      %Equal.sym(List<&2,Nat>,data,x <> rest,at) : Look(_,0n,x,rest)
      ({==},{==},{==})
    case Nil{} 1n+ +i:
      Empty.absurd(Look(Nil{},1n+i,x,rest),
        %Equal.sym(List<&2,Nat>,Nil{},x <> rest,at) : Taken(_)
        Unit{})
    case h <> +t 1n+ +i:
      look(t,i,x,rest,at)

def finished(+xs: List<&2,Nat>, +v: Nat, at: {T.drop(v,xs) == Nil{} : List<&2,Nat>}) ->
  {Nat.is_lt(v,S.count(xs)) == False{} : Bool}:
  match xs v:
    case Nil{} 0n: {==}
    case Nil{} 1n+i: {==}
    case h <> t 0n:
      Empty.absurd({Nat.is_lt(0n,1n+S.count(t)) == False{} : Bool},
        %at : Taken(_)
        Unit{})
    case h <> +t 1n+ +i: finished(t,i,at)

# A digit byte minus 48 is a number below ten.
def Offset(+k: Nat, +x: Nat) -> Type:
  Z.Below(Nat.sub(x,k),10n) & Z.Below(k,1n+x)

def offset(+k: Nat, +x: Nat, low: {Nat.is_ge(x,k) == True{} : Bool}, high: {Nat.is_le(x,Nat.add(k,9n)) == True{} : Bool}) ->
  Offset(k,x):
  match k x:
    case 0n +v:
      %Equal.sym(Nat,Nat.sub(v,0n),v,M.same(v)) : Z.Below(_,10n) & Unit
      (R.below(v,10n,
        %Equal.sym(Bool,Nat.is_lt(v,10n),Nat.is_le(v,9n),Z.closed(v,9n)) : A.Truth(_)
        %Equal.sym(Bool,Nat.is_le(v,9n),True{},high) : A.Truth(_)
        Unit{}),Unit{})
    case 1n+i 0n:
      Empty.absurd(Offset(1n+i,0n),
        %Equal.sym(Bool,False{},True{},low) : A.Truth(_)
        Unit{})
    case 1n+ +i 1n+ +j:
      offset(i,j,low,high)

def unsigned(d: Nat, fit: Z.Below(d,10n)) -> N.Clear(63n,d):
  match d:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n+j:
      match j fit:
        case 0n _: match fit:
        case 1n+i _: match fit:

def value(+x: Nat, fit: Z.Below(48n,1n+x)) ->
  {S.widen_unsigned(S.word(S.difference(8n,x,48n))) == S.word(Nat.sub(x,48n)) : S.Value}:
  %Equal.sym(Nat,S.difference(8n,x,48n),Nat.sub(x,48n),N.reduced(8n,x,48n,fit)) :
    {S.widen_unsigned(S.word(_)) == S.word(Nat.sub(x,48n)) : S.Value}
  {==}

# The loop test, once the bound and the byte are known.
def verdict(+inside: Bool, +b: S.Value) -> S.Value:
  +p : S.Policy = S.Exact{}
  S.binary(S.And{},p,S.binary(S.And{},p,S.bit(inside),S.binary(S.Ge{},p,b,S.word(48n))),
    S.binary(S.Le{},p,b,S.word(57n)))

def conjunction(+a: Bool, +b: Bool) ->
  {S.choose(S.bit(a),S.bit(b),S.bit(False{})) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def tested(+x: Nat) -> {verdict(True{},S.word(x)) == S.bit(T.digit(x)) : S.Value}:
  conjunction(Nat.is_ge(x,48n),Nat.is_le(x,57n))

# All parts of one trip around the loop, each already evaluated.
def shape(k: Nat, +xs: S.Value, +start: S.Value, +v: S.Value, n: S.Value,
          t: S.Value, d: S.Value, o: S.Value, +g: S.Value, +m: S.Value) -> S.Value:
  S.choose(t,
    S.seq(d,S.choose(o,D.out(S.word(0n),False{},v),S.seq(g,S.seq(m,D.trip(k,S.Exact{},xs,start,m,g))))),
    D.finish(S.Exact{},start,v,n))

def turn(+k: Nat, +xs: S.Value, +start: S.Value, +v: S.Value, +n: S.Value, +t: S.Value, +d: S.Value) -> S.Value:
  shape(k,xs,start,v,n,t,d,D.over(S.Exact{},n,d),D.grown(S.Exact{},n,d),D.moved(S.Exact{},v))

def settled(+n: Nat, +v: Nat, some: Bool) ->
  {S.choose(S.bit(Bool.not(some)),D.out(S.word(0n),False{},S.word(v)),D.out(S.word(n),True{},S.word(v))) ==
    S.Good{T.answer(n,some,v)} : S.Value}:
  match some:
    case True{}: {==}
    case False{}: {==}

# Leaving the loop, with no digit or after at least one.
def ending(+start: Nat, +v: Nat, +n: Nat, +some: Bool, same: {Nat.is_eq(v,start) == Bool.not(some) : Bool}) ->
  {D.finish(S.Exact{},S.word(start),S.word(v),S.word(n)) == S.Good{T.answer(n,some,v)} : S.Value}:
  +yes = D.out(S.word(0n),False{},S.word(v))
  +no = D.out(S.word(n),True{},S.word(v))
  %Equal.sym(Bool,Nat.is_eq(v,start),Bool.not(some),same) :
    {S.choose(S.bit(_),yes,no) == S.Good{T.answer(n,some,v)} : S.Value}
  settled(n,v,some)

def stopped(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +v: Nat, +n: Nat,
            closed: {D.test(S.Exact{},S.view(xs),S.word(v)) == S.bit(False{}) : S.Value}) ->
  {D.trip(1n+k,S.Exact{},S.view(xs),S.word(start),S.word(v),S.word(n)) ==
    D.finish(S.Exact{},S.word(start),S.word(v),S.word(n)) : S.Value}:
  +d = D.digit(S.Exact{},S.view(xs),S.word(v))
  %Equal.sym(S.Value,D.test(S.Exact{},S.view(xs),S.word(v)),S.bit(False{}),closed) :
    {turn(k,S.view(xs),S.word(start),S.word(v),S.word(n),_,d) ==
      D.finish(S.Exact{},S.word(start),S.word(v),S.word(n)) : S.Value}
  {==}

# One accepted byte. Only the range check is left undecided.
def taken(+k: Nat, +xs: S.Value, +start: S.Value, +v: Nat, +n: Nat, +d: Nat, over: Bool) -> S.Value:
  S.choose(S.bit(over),S.Good{T.answer(0n,False{},v)},
    D.trip(k,S.Exact{},xs,start,S.word(1n+v),S.word(N.next(n,d))))

def Moved(+v: Nat) -> Type:
  {D.moved(S.Exact{},S.word(v)) == S.word(1n+v) : S.Value}

def advance(+v: Nat, +n: Nat, inside: Z.Below(v,n), fit: Z.Below(n,Z.weight(63n))) -> Moved(v):
  %A.swap(v,1n) : {D.moved(S.Exact{},S.word(v)) == S.word(_) : S.Value}
  B.next(63n,v,n,inside,fit)

def after(k: Nat, +xs: S.Value, +start: S.Value, +g: S.Value, +m: S.Value) -> S.Value:
  S.seq(g,S.seq(m,D.trip(k,S.Exact{},xs,start,m,g)))

def decided(+k: Nat, +xs: S.Value, +start: S.Value, +v: Nat, +n: Nat, +d: Nat, h: Bool,
            link: {Z.high(63n,N.next(n,d)) == h : Bool}, clear: N.Clear(63n,n), moved: Moved(v)) ->
  {S.choose(S.bit(h),D.out(S.word(0n),False{},S.word(v)),
      after(k,xs,start,D.grown(S.Exact{},S.word(n),S.word(d)),D.moved(S.Exact{},S.word(v)))) ==
    taken(k,xs,start,v,n,d,h) : S.Value}:
  match h:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(S.Value,D.grown(S.Exact{},S.word(n),S.word(d)),S.word(N.next(n,d)),N.updated(n,d,clear,link)) :
        {after(k,xs,start,_,D.moved(S.Exact{},S.word(v))) == taken(k,xs,start,v,n,d,False{}) : S.Value}
      %Equal.sym(S.Value,D.moved(S.Exact{},S.word(v)),S.word(1n+v),moved) :
        {after(k,xs,start,S.word(N.next(n,d)),_) == taken(k,xs,start,v,n,d,False{}) : S.Value}
      {==}

def advanced(+k: Nat, +xs: List<&2,Nat>, +start: S.Value, +v: Nat, +n: Nat, +d: Nat,
             test: {D.test(S.Exact{},S.view(xs),S.word(v)) == S.bit(True{}) : S.Value},
             digit: {D.digit(S.Exact{},S.view(xs),S.word(v)) == S.word(d) : S.Value},
             +small: N.Clear(63n,d), +clear: N.Clear(63n,n), moved: Moved(v)) ->
  {D.trip(1n+k,S.Exact{},S.view(xs),start,S.word(v),S.word(n)) ==
    taken(k,S.view(xs),start,v,n,d,Z.high(63n,N.next(n,d))) : S.Value}:
  +p : S.Policy = S.Exact{}
  +view = S.view(xs)
  +h = Z.high(63n,N.next(n,d))
  +stop = D.out(S.word(0n),False{},S.word(v))
  +move = D.moved(p,S.word(v))
  %Equal.sym(S.Value,D.test(p,view,S.word(v)),S.bit(True{}),test) :
    {turn(k,view,start,S.word(v),S.word(n),_,D.digit(p,view,S.word(v))) == taken(k,view,start,v,n,d,h) : S.Value}
  %Equal.sym(S.Value,D.digit(p,view,S.word(v)),S.word(d),digit) :
    {turn(k,view,start,S.word(v),S.word(n),S.bit(True{}),_) == taken(k,view,start,v,n,d,h) : S.Value}
  %Equal.sym(S.Value,D.over(p,S.word(n),S.word(d)),S.bit(h),N.guard(n,d,clear,(small,small,small))) :
    {S.choose(_,stop,after(k,view,start,D.grown(p,S.word(n),S.word(d)),move)) == taken(k,view,start,v,n,d,h) : S.Value}
  decided(k,view,start,v,n,d,h,{==},clear,moved)

def Inside(+xs: List<&2,Nat>, +v: Nat) -> Data:
  {Cmp.is_lt(Z.compare(v,S.count(xs))) == True{} : Bool}

def ordered(+xs: List<&2,Nat>, +v: Nat, +less: Under(v,S.count(xs)), +fit: N.Clear(63n,S.count(xs))) -> Inside(xs,v):
  +n = S.count(xs)
  %Equal.sym(Bool,Z.high(63n,n),False{},fit) : {Cmp.is_lt(Z.order(Z.high(63n,v),_,v,n)) == True{} : Bool}
  %Equal.sym(Bool,Z.high(63n,v),False{},N.flag(63n,v,F.strict(v,n,Z.weight(63n),A.weaken(v,n,low(v,n,less)),N.small(63n,n,fit)))) :
    {Cmp.is_lt(Z.order(_,False{},v,n)) == True{} : Bool}
  less

# Past the end the signed comparison fails, whichever sign the length has.
def beyond(+high: Bool, +v: Nat, +n: Nat, no: {Nat.is_lt(v,n) == False{} : Bool}) ->
  {Cmp.is_lt(Z.order(False{},high,v,n)) == False{} : Bool}:
  match high:
    case True{}: {==}
    case False{}: no

def impossible(+i: Nat, order: {Nat.is_lt(i,0n) == True{} : Bool}) -> Empty:
  match i:
    case 0n:
      %Equal.sym(Bool,False{},True{},order) : A.Truth(_)
      Unit{}
    case 1n+j:
      %Equal.sym(Bool,False{},True{},order) : A.Truth(_)
      Unit{}

def later(+start: Nat, +v: Nat, order: {Nat.is_lt(start,1n+v) == True{} : Bool}) ->
  {Nat.is_eq(1n+v,start) == False{} : Bool} & {Nat.is_lt(start,2n+v) == True{} : Bool}:
  match start v:
    case 0n i: ({==},{==})
    case 1n+i 0n:
      Empty.absurd({Nat.is_eq(0n,i) == False{} : Bool} & {Nat.is_lt(1n+i,2n) == True{} : Bool},
        impossible(i,order))
    case 1n+ +i 1n+ +j: later(i,j,order)

def tested_byte(+xs: List<&2,Nat>, +v: Nat, +x: Nat, +inside: Inside(xs,v), +read: {D.byte(S.view(xs),S.word(v)) == S.word(x) : S.Value}) ->
  {D.test(S.Exact{},S.view(xs),S.word(v)) == S.bit(T.digit(x)) : S.Value}:
  %tested(x) : {D.test(S.Exact{},S.view(xs),S.word(v)) == _ : S.Value}
  %read : {D.test(S.Exact{},S.view(xs),S.word(v)) == verdict(True{},_) : S.Value}
  %inside : {D.test(S.Exact{},S.view(xs),S.word(v)) == verdict(_,D.byte(S.view(xs),S.word(v))) : S.Value}
  {==}

def valued(+xs: List<&2,Nat>, +v: Nat, +x: Nat, read: {D.byte(S.view(xs),S.word(v)) == S.word(x) : S.Value},
           low: Z.Below(48n,1n+x)) ->
  {D.digit(S.Exact{},S.view(xs),S.word(v)) == S.word(Nat.sub(x,48n)) : S.Value}:
  %value(x,low) : {D.digit(S.Exact{},S.view(xs),S.word(v)) == _ : S.Value}
  %read : {D.digit(S.Exact{},S.view(xs),S.word(v)) ==
      S.widen_unsigned(S.binary(S.WrapSub{8n},S.Exact{},_,S.word(48n))) : S.Value}
  {==}

def Outcome(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +v: Nat, +n: Nat, a: S.Atom) -> Type:
  {D.trip(k,S.Exact{},S.view(xs),S.word(start),S.word(v),S.word(n)) == S.Good{a} : S.Value}

def chosen(+rest: List<&2,Nat>, +x: Nat, +n: Nat, +v: Nat, +some: Bool, digit: Bool, high: Bool) -> S.Atom:
  Bool.pick(S.Atom,digit,
    Bool.pick(S.Atom,high,T.answer(0n,False{},v),T.number(rest,T.append(n,x),1n+v,True{})),T.answer(n,some,v))

# After an accepted byte the rest of the text decides the outcome.
def follow(+k: Nat, +xs: List<&2,Nat>, +rest: List<&2,Nat>, +start: Nat, +v: Nat, +x: Nat, +n: Nat, +some: Bool, high: Bool,
           link: {Z.high(63n,T.append(n,x)) == high : Bool},
           more: @clear: N.Clear(63n,T.append(n,x)) -> Outcome(k,xs,start,1n+v,T.append(n,x),T.number(rest,T.append(n,x),1n+v,True{}))) ->
  {taken(k,S.view(xs),S.word(start),v,n,Nat.sub(x,48n),high) == S.Good{chosen(rest,x,n,v,some,True{},high)} : S.Value}:
  match high:
    case True{}: {==}
    case False{}: more(link)

def split(+a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool} & {b == True{} : Bool}:
  match a:
    case True{}: ({==},ok)
    case False{}:
      Empty.absurd({False{} == True{} : Bool} & {b == True{} : Bool},
        %Equal.sym(Bool,False{},True{},ok) : A.Truth(_)
        Unit{})

def ranged(+x: Nat, bounds: {Nat.is_ge(x,48n) == True{} : Bool} & {Nat.is_le(x,57n) == True{} : Bool}) -> Offset(48n,x):
  (low,high) = bounds
  offset(48n,x,low,high)

def accepted(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +v: Nat, +x: Nat, +n: Nat, range: Offset(48n,x),
             test: {D.test(S.Exact{},S.view(xs),S.word(v)) == S.bit(True{}) : S.Value},
             read: {D.byte(S.view(xs),S.word(v)) == S.word(x) : S.Value},
             clear: N.Clear(63n,n), moved: Moved(v)) ->
  {D.trip(1n+k,S.Exact{},S.view(xs),S.word(start),S.word(v),S.word(n)) ==
    taken(k,S.view(xs),S.word(start),v,n,Nat.sub(x,48n),Z.high(63n,T.append(n,x))) : S.Value}:
  (small,low) = range
  advanced(k,xs,S.word(start),v,n,Nat.sub(x,48n),test,valued(xs,v,x,read,low),unsigned(Nat.sub(x,48n),small),clear,moved)

def visit(+k: Nat, +xs: List<&2,Nat>, +rest: List<&2,Nat>, +start: Nat, +v: Nat, +x: Nat, +n: Nat, +some: Bool, +digit: Bool,
          +link: {T.digit(x) == digit : Bool}, test: {D.test(S.Exact{},S.view(xs),S.word(v)) == S.bit(digit) : S.Value},
          read: {D.byte(S.view(xs),S.word(v)) == S.word(x) : S.Value},
          clear: N.Clear(63n,n), moved: Moved(v), same: {Nat.is_eq(v,start) == Bool.not(some) : Bool},
          more: @clear: N.Clear(63n,T.append(n,x)) -> Outcome(k,xs,start,1n+v,T.append(n,x),T.number(rest,T.append(n,x),1n+v,True{}))) ->
  Outcome(1n+k,xs,start,v,n,chosen(rest,x,n,v,some,digit,Z.high(63n,T.append(n,x)))):
  match digit:
    case True{}:
      %Equal.sym(S.Value,D.trip(1n+k,S.Exact{},S.view(xs),S.word(start),S.word(v),S.word(n)),
          taken(k,S.view(xs),S.word(start),v,n,Nat.sub(x,48n),Z.high(63n,T.append(n,x))),
          accepted(k,xs,start,v,x,n,ranged(x,split(Nat.is_ge(x,48n),Nat.is_le(x,57n),link)),test,read,clear,moved)) :
        {_ == S.Good{chosen(rest,x,n,v,some,True{},Z.high(63n,T.append(n,x)))} : S.Value}
      follow(k,xs,rest,start,v,x,n,some,Z.high(63n,T.append(n,x)),{==},more)
    case False{}:
      %Equal.sym(S.Value,D.trip(1n+k,S.Exact{},S.view(xs),S.word(start),S.word(v),S.word(n)),
          D.finish(S.Exact{},S.word(start),S.word(v),S.word(n)),stopped(k,xs,start,v,n,test)) :
        {_ == S.Good{T.answer(n,some,v)} : S.Value}
      ending(start,v,n,some,same)

def clear_next(+v: Nat, +n: Nat, inside: Z.Below(v,n), fit: Z.Below(n,Z.weight(63n))) -> N.Clear(63n,1n+v):
  N.flag(63n,1n+v,F.strict(1n+v,n,Z.weight(63n),inside,fit))

def Seen(+xs: List<&2,Nat>, +v: Nat, +x: Nat, +rest: List<&2,Nat>) -> Type:
  Inside(xs,v) & {D.byte(S.view(xs),S.word(v)) == S.word(x) : S.Value} & Moved(v) & N.Clear(63n,1n+v) &
    {T.drop(1n+v,xs) == rest : List<&2,Nat>}

def seen(+xs: List<&2,Nat>, +v: Nat, +x: Nat, +rest: List<&2,Nat>, +fit: N.Clear(63n,S.count(xs)),
         a: Look(xs,v,x,rest)) -> Seen(xs,v,x,rest):
  (+less,read,drop) = a
  +n = S.count(xs)
  (ordered(xs,v,less,fit),read,advance(v,n,low(v,n,less),N.small(63n,n,fit)),
    clear_next(v,n,low(v,n,less),N.small(63n,n,fit)),drop)

def closed(+xs: List<&2,Nat>, +v: Nat, pos: N.Clear(63n,v), shut: {Cmp.is_lt(Z.order(False{},Z.high(63n,S.count(xs)),v,S.count(xs))) == False{} : Bool}) ->
  {D.test(S.Exact{},S.view(xs),S.word(v)) == S.bit(False{}) : S.Value}:
  +b = D.byte(S.view(xs),S.word(v))
  %Equal.sym(Bool,Z.high(63n,v),False{},pos) :
    {verdict(Cmp.is_lt(Z.order(_,Z.high(63n,S.count(xs)),v,S.count(xs))),b) == S.bit(False{}) : S.Value}
  %Equal.sym(Bool,Cmp.is_lt(Z.order(False{},Z.high(63n,S.count(xs)),v,S.count(xs))),False{},shut) :
    {verdict(_,b) == S.bit(False{}) : S.Value}
  {==}

def At(+xs: List<&2,Nat>, +v: Nat, +rest: List<&2,Nat>) -> Data:
  {T.drop(v,xs) == rest : List<&2,Nat>}

def Later(+start: Nat, +v: Nat) -> Type:
  {Nat.is_eq(1n+v,start) == False{} : Bool} & {Nat.is_lt(start,2n+v) == True{} : Bool}

def enter(+k: Nat, +xs: List<&2,Nat>, +rest: List<&2,Nat>, +start: Nat, +v: Nat, +x: Nat, +n: Nat, +some: Bool,
          s: Seen(xs,v,x,rest), l: Later(start,v), clear: N.Clear(63n,n),
          same: {Nat.is_eq(v,start) == Bool.not(some) : Bool},
          more: @drop: At(xs,1n+v,rest) -> @up: N.Clear(63n,1n+v) -> @l: Later(start,v) ->
            @clear: N.Clear(63n,T.append(n,x)) -> Outcome(k,xs,start,1n+v,T.append(n,x),T.number(rest,T.append(n,x),1n+v,True{}))) ->
  Outcome(1n+k,xs,start,v,n,T.number(x <> rest,n,v,some)):
  (inside,+read,moved,up,drop) = s
  visit(k,xs,rest,start,v,x,n,some,T.digit(x),{==},tested_byte(xs,v,x,inside,read),read,clear,moved,same,more(drop,up,l))

def again(+rest: List<&2,Nat>, +extra: Nat, +xs: List<&2,Nat>, +start: Nat, +v: Nat, +m: Nat, l: Later(start,v),
          go: @new: {Nat.is_eq(1n+v,start) == False{} : Bool} -> @below: {Nat.is_lt(start,2n+v) == True{} : Bool} ->
            Outcome(1n+Nat.add(S.count(rest),extra),xs,start,1n+v,m,T.number(rest,m,1n+v,True{}))) ->
  Outcome(1n+Nat.add(S.count(rest),extra),xs,start,1n+v,m,T.number(rest,m,1n+v,True{})):
  (new,below) = l
  go(new,below)

# The fuel is one more than the unread length, plus any surplus.
def run(+rest: List<&2,Nat>, +extra: Nat, +xs: List<&2,Nat>, +start: Nat, +v: Nat, +n: Nat, +some: Bool,
        +at: At(xs,v,rest), +fit: N.Clear(63n,S.count(xs)), +pos: N.Clear(63n,v), +clear: N.Clear(63n,n),
        same: {Nat.is_eq(v,start) == Bool.not(some) : Bool}, +order: {Nat.is_lt(start,1n+v) == True{} : Bool}) ->
  Outcome(1n+Nat.add(S.count(rest),extra),xs,start,v,n,T.number(rest,n,v,some)):
  match rest:
    case Nil{}:
      +shut = beyond(Z.high(63n,S.count(xs)),v,S.count(xs),finished(xs,v,at))
      %Equal.sym(S.Value,D.trip(1n+extra,S.Exact{},S.view(xs),S.word(start),S.word(v),S.word(n)),
          D.finish(S.Exact{},S.word(start),S.word(v),S.word(n)),
          stopped(extra,xs,start,v,n,closed(xs,v,pos,shut))) :
        {_ == S.Good{T.answer(n,some,v)} : S.Value}
      ending(start,v,n,some,same)
    case +x <> +t:
      enter(1n+Nat.add(S.count(t),extra),xs,t,start,v,x,n,some,seen(xs,v,x,t,fit,look(xs,v,x,t,at)),later(start,v,order),
        clear,same,
        drop => up => l => ok => again(t,extra,xs,start,v,T.append(n,x),l,
          new => below => run(t,extra,xs,start,1n+v,T.append(n,x),True{},drop,fit,up,ok,new,below)))

def remains(+xs: List<&2,Nat>, +v: Nat, less: Under(v,S.count(xs))) ->
  {Nat.add(S.count(T.drop(v,xs)),v) == S.count(xs) : Nat}:
  match xs v:
    case +data 0n:
      A.right_zero(S.count(data))
    case Nil{} 1n+i:
      Empty.absurd({Nat.add(0n,1n+i) == 0n : Nat},
        %Equal.sym(Bool,False{},True{},less) : A.Truth(_)
        Unit{})
    case h <> +t 1n+ +i:
      %Equal.sym(Nat,Nat.add(S.count(T.drop(i,t)),1n+i),1n+Nat.add(S.count(T.drop(i,t)),i),A.right_succ(S.count(T.drop(i,t)),i)) :
        {_ == 1n+S.count(t) : Nat}
      %Equal.sym(Nat,Nat.add(S.count(T.drop(i,t)),i),S.count(t),remains(t,i,less)) : {1n+_ == 1n+S.count(t) : Nat}
      {==}

def same_start(v: Nat) -> {Nat.is_eq(v,v) == Bool.not(False{}) : Bool}:
  match v:
    case 0n: {==}
    case 1n+i: same_start(i)

def before(v: Nat) -> {Nat.is_lt(v,1n+v) == True{} : Bool}:
  match v:
    case 0n: {==}
    case 1n+i: before(i)

# A signed bound can hold only if the length has a clear sign bit.
def bounded(+high: Bool, +v: Nat, +n: Nat, yes: {Cmp.is_lt(Z.order(False{},high,v,n)) == True{} : Bool}) ->
  {high == False{} : Bool} & Under(v,n):
  match high:
    case False{}: ({==},yes)
    case True{}:
      Empty.absurd({True{} == False{} : Bool} & Under(v,n),
        %Equal.sym(Bool,False{},True{},yes) : A.Truth(_)
        Unit{})

def first(+xs: List<&2,Nat>, +v: Nat, pos: N.Clear(63n,v),
          b: {Z.high(63n,S.count(xs)) == False{} : Bool} & Under(v,S.count(xs))) ->
  Outcome(1n+S.count(xs),xs,v,v,0n,T.number(T.drop(v,xs),0n,v,False{})):
  (fit,+less) = b
  %remains(xs,v,less) : Outcome(1n+_,xs,v,v,0n,T.number(T.drop(v,xs),0n,v,False{}))
  run(T.drop(v,xs),v,xs,v,v,0n,False{},{==},fit,pos,{==},same_start(v),before(v))

def opened(+xs: List<&2,Nat>, +v: Nat, +inside: Bool, +pos: N.Clear(63n,v),
           link: {Cmp.is_lt(Z.order(False{},Z.high(63n,S.count(xs)),v,S.count(xs))) == inside : Bool}) ->
  Outcome(1n+S.count(xs),xs,v,v,0n,T.number(Bool.pick(List<&2,Nat>,inside,T.drop(v,xs),Nil{}),0n,v,False{})):
  match inside:
    case True{}:
      first(xs,v,pos,bounded(Z.high(63n,S.count(xs)),v,S.count(xs),link))
    case False{}:
      %Equal.sym(S.Value,D.trip(1n+S.count(xs),S.Exact{},S.view(xs),S.word(v),S.word(v),S.word(0n)),
          D.finish(S.Exact{},S.word(v),S.word(v),S.word(0n)),
          stopped(S.count(xs),xs,v,v,0n,closed(xs,v,pos,link))) :
        {_ == S.Good{T.answer(0n,False{},v)} : S.Value}
      ending(v,v,0n,False{},same_start(v))

# The whole reader. The signed bound selects the unread text.
def number(+xs: List<&2,Nat>, +v: Nat, +pos: N.Clear(63n,v)) ->
  Outcome(1n+S.count(xs),xs,v,v,0n,
    T.number(Bool.pick(List<&2,Nat>,Cmp.is_lt(Z.compare(v,S.count(xs))),T.drop(v,xs),Nil{}),0n,v,False{})):
  %Equal.sym(Bool,Z.high(63n,v),False{},pos) :
    Outcome(1n+S.count(xs),xs,v,v,0n,
      T.number(Bool.pick(List<&2,Nat>,Cmp.is_lt(Z.order(_,Z.high(63n,S.count(xs)),v,S.count(xs))),T.drop(v,xs),Nil{}),0n,v,False{}))
  opened(xs,v,Cmp.is_lt(Z.order(False{},Z.high(63n,S.count(xs)),v,S.count(xs))),pos,{==})
