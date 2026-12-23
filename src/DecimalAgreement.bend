import Base
import ./Bounds.bend as A
import ./DecimalMachine.bend as E
import ./DecimalScan.bend as D
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# One trip of the source loop with its test and digit still unknown.
def turn(+k: Nat, +p: S.Policy, +xs: S.Value, +start: S.Value, +v: S.Value, +n: S.Value, t: S.Value, +d: S.Value) -> S.Value:
  +g = D.grown(p,n,d)
  +m = D.moved(p,v)
  S.choose(t,
    S.seq(d,S.choose(D.over(p,n,d),D.out(S.word(0n),False{},v),S.seq(g,S.seq(m,D.trip(k,p,xs,start,m,g))))),
    D.finish(p,start,v,n))

def leave(+b: Bool, +n: Nat, +v: Nat) ->
  {S.choose(S.bit(Bool.not(b)),E.out(n,True{},v),E.out(0n,False{},v)) ==
   S.choose(S.bit(b),D.out(S.word(0n),False{},S.word(v)),D.out(S.word(n),True{},S.word(v))) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def chosen(+safe: Bool, +c: Cmp, +stop: S.Value, +tail: S.Value) ->
  {S.choose(S.bit(safe),S.choose(S.bit(Cmp.is_le(c)),tail,stop),S.Fault{}) ==
   S.choose(S.choose(S.bit(safe),S.bit(Cmp.is_gt(c)),S.Fault{}),stop,tail) : S.Value}:
  match safe c:
    case False{} _: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

def ranked(+safe: Bool, +n: Nat, +q: Nat) ->
  {S.right(S.SignedGt{},S.Exact{},n,S.checked(safe,q)) ==
   S.choose(S.bit(safe),S.bit(Cmp.is_gt(Z.compare(n,q))),S.Fault{}) : S.Value}:
  match safe:
    case True{}: {==}
    case False{}: {==}

def divided(+v: Nat, +n: Nat, +j: Nat, +m: Nat, +tail: S.Value) ->
  {E.division(v,n,E.quota(j),tail) ==
   S.choose(D.over(S.Modulo{m},S.word(n),S.word(j)),D.out(S.word(0n),False{},S.word(v)),tail) : S.Value}:
  +safe = S.div_safe(E.quota(j),10n)
  +q = S.quotient(E.quota(j),10n)
  %Equal.sym(S.Value,S.right(S.SignedGt{},S.Exact{},n,S.checked(safe,q)),
      S.choose(S.bit(safe),S.bit(Cmp.is_gt(Z.compare(n,q))),S.Fault{}),ranked(safe,n,q)) :
    {E.division(v,n,E.quota(j),tail) == S.choose(_,D.out(S.word(0n),False{},S.word(v)),tail) : S.Value}
  chosen(safe,Z.compare(n,q),E.out(0n,False{},v),tail)

# The three loads and the tests between them, on their orderings.
def path(+signed: Cmp, +at: Cmp, +low: Cmp, +top: Cmp, +stop: S.Value, tail: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(signed)),stop,
    S.choose(S.bit(Cmp.is_ge(at)),S.Fault{},S.choose(S.bit(Cmp.is_lt(at)),S.choose(S.bit(Cmp.is_lt(low)),stop,
      S.choose(S.bit(Cmp.is_ge(at)),S.Fault{},S.choose(S.bit(Cmp.is_lt(at)),S.choose(S.bit(Cmp.is_gt(top)),stop,
        S.choose(S.bit(Cmp.is_ge(at)),S.Fault{},S.choose(S.bit(Cmp.is_lt(at)),tail,S.Fault{}))),S.Fault{}))),S.Fault{})))

def test(+m: Nat, signed: Cmp, +b: S.Value) -> S.Value:
  +p : S.Policy = S.Modulo{m}
  S.binary(S.And{},p,S.binary(S.And{},p,S.bit(Cmp.is_lt(signed)),S.binary(S.Ge{},p,b,S.word(48n))),
    S.binary(S.Le{},p,b,S.word(57n)))

def Digit(+b: Nat) -> Type:
  {S.widen_unsigned(S.word(S.difference(8n,b,48n))) == S.word(E.digit(b)) : S.Value}

def ten(+j: Nat, top: {Cmp.is_gt(Nat.cmp(j,9n)) == False{} : Bool}) -> Digit(Nat.add(48n,j)):
  match j:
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
    case 10n+i:
      Empty.absurd(Digit(Nat.add(48n,10n+i)),
        %top : A.Truth(_)
        Unit{})

def fetched(+xs: List<&2,Nat>, +i: Nat) ->
  {S.within(Nat.is_lt(i,S.count(xs)),S.fetch(xs,i)) == S.within(Nat.is_lt(i,S.count(xs)),S.word(W.byte(xs,i))) : S.Value}:
  match xs i:
    case Nil{} 0n: {==}
    case Nil{} 1n+j: {==}
    case h <> t 0n: {==}
    case h <> t 1n+ +j: fetched(t,j)

def same(x: Nat) -> {Nat.sub(x,0n) == x : Nat}:
  match x:
    case 0n: {==}
    case 1n+i: {==}

# A byte that passed both comparisons is 48 plus a digit.
def rebuilt(+k: Nat, +b: Nat, low: {Cmp.is_lt(Nat.cmp(b,k)) == False{} : Bool}) -> {Nat.add(k,Nat.sub(b,k)) == b : Nat}:
  match k b:
    case 0n v: same(v)
    case 1n+i 0n:
      Empty.absurd({Nat.add(1n+i,Nat.sub(0n,1n+i)) == 0n : Nat},
        %low : A.Truth(_)
        Unit{})
    case 1n+ +i 1n+ +j:
      %Equal.sym(Nat,Nat.add(i,Nat.sub(j,i)),j,rebuilt(i,j,low)) : {1n+_ == 1n+j : Nat}
      {==}

def offset(+k: Nat, +b: Nat, low: {Cmp.is_lt(Nat.cmp(b,k)) == False{} : Bool},
           top: {Cmp.is_gt(Nat.cmp(b,Nat.add(k,9n))) == False{} : Bool}) ->
  {Cmp.is_gt(Nat.cmp(Nat.sub(b,k),9n)) == False{} : Bool}:
  match k b:
    case 0n v:
      +v = v
      %Equal.sym(Nat,Nat.sub(v,0n),v,same(v)) : {Cmp.is_gt(Nat.cmp(_,9n)) == False{} : Bool}
      top
    case 1n+i 0n: {==}
    case 1n+ +i 1n+ +j: offset(i,j,low,top)

def narrowed(+b: Nat, +low: {Cmp.is_lt(Nat.cmp(b,48n)) == False{} : Bool},
             top: {Cmp.is_gt(Nat.cmp(b,57n)) == False{} : Bool}) -> Digit(b):
  %rebuilt(48n,b,low) : Digit(_)
  ten(Nat.sub(b,48n),offset(48n,b,low,top))

def passed(+b: Nat, +low: Cmp, +top: Cmp, a: {Cmp.is_lt(low) == False{} : Bool}, c: {Cmp.is_gt(top) == False{} : Bool},
           f: {Nat.cmp(b,48n) == low : Cmp}, g: {Nat.cmp(b,57n) == top : Cmp}) -> Digit(b):
  narrowed(b,
    %Equal.sym(Cmp,Nat.cmp(b,48n),low,f) : {Cmp.is_lt(_) == False{} : Bool}
    a,
    %Equal.sym(Cmp,Nat.cmp(b,57n),top,g) : {Cmp.is_gt(_) == False{} : Bool}
    c)

# Inside the text both sides read the same byte. Compare the outcomes
# of its two tests, then the arithmetic on an accepted digit.
def verdict(+m: Nat, low: Cmp, top: Cmp) -> S.Value:
  +p : S.Policy = S.Modulo{m}
  S.binary(S.And{},p,S.binary(S.And{},p,S.bit(True{}),S.bit(Cmp.is_ge(low))),S.bit(Cmp.is_le(top)))

def next(+k: Nat, +xs: S.Value, +start: Nat, +v: Nat, +n: Nat, +b: Nat, +m: Nat) -> S.Value:
  D.trip(k,S.Modulo{m},xs,S.word(start),S.word(E.moved(v)),S.word(E.grown(n,E.digit(b))))

def source(+k: Nat, +xs: S.Value, +start: Nat, +v: Nat, +n: Nat, +b: Nat, +m: Nat, t: S.Value) -> S.Value:
  turn(k,S.Modulo{m},xs,S.word(start),S.word(v),S.word(n),t,S.widen_unsigned(S.word(S.difference(8n,b,48n))))

def accepted(+k: Nat, +xs: S.Value, +start: Nat, +v: Nat, +n: Nat, +b: Nat, +m: Nat, digit: Digit(b)) ->
  {E.division(v,n,E.quota(E.digit(b)),next(k,xs,start,v,n,b,m)) == source(k,xs,start,v,n,b,m,S.bit(True{})) : S.Value}:
  +tail = next(k,xs,start,v,n,b,m)
  %Equal.sym(S.Value,S.widen_unsigned(S.word(S.difference(8n,b,48n))),S.word(E.digit(b)),digit) :
    {E.division(v,n,E.quota(E.digit(b)),tail) ==
      turn(k,S.Modulo{m},xs,S.word(start),S.word(v),S.word(n),S.bit(True{}),_) : S.Value}
  divided(v,n,E.digit(b),m,tail)

def Read(+k: Nat, +xs: S.Value, +start: Nat, +v: Nat, +n: Nat, +b: Nat, +m: Nat, +low: Cmp, +top: Cmp) -> Type:
  {path(LT{},LT{},low,top,E.leaving(start,v,n),E.division(v,n,E.quota(E.digit(b)),next(k,xs,start,v,n,b,m))) ==
    source(k,xs,start,v,n,b,m,verdict(m,low,top)) : S.Value}

def tested(+k: Nat, +xs: S.Value, +start: Nat, +v: Nat, +n: Nat, +b: Nat, +m: Nat, +low: Cmp, +top: Cmp,
           f: {Nat.cmp(b,48n) == low : Cmp}, g: {Nat.cmp(b,57n) == top : Cmp}) -> Read(k,xs,start,v,n,b,m,low,top):
  match low top:
    case LT{} _: leave(Nat.is_eq(v,start),n,v)
    case EQ{} GT{}: leave(Nat.is_eq(v,start),n,v)
    case GT{} GT{}: leave(Nat.is_eq(v,start),n,v)
    case EQ{} LT{}: accepted(k,xs,start,v,n,b,m,passed(b,EQ{},LT{},{==},{==},f,g))
    case EQ{} EQ{}: accepted(k,xs,start,v,n,b,m,passed(b,EQ{},EQ{},{==},{==},f,g))
    case GT{} LT{}: accepted(k,xs,start,v,n,b,m,passed(b,GT{},LT{},{==},{==},f,g))
    case GT{} EQ{}: accepted(k,xs,start,v,n,b,m,passed(b,GT{},EQ{},{==},{==},f,g))

def body(+k: Nat, +xs: S.Value, +start: Nat, +v: Nat, +n: Nat, +m: Nat, signed: Cmp, +b: S.Value) -> S.Value:
  +p : S.Policy = S.Modulo{m}
  turn(k,p,xs,S.word(start),S.word(v),S.word(n),test(m,signed,b),S.widen_unsigned(S.binary(S.WrapSub{8n},p,b,S.word(48n))))

def bound(+k: Nat, +xs: S.Value, +start: Nat, +v: Nat, +n: Nat, +b: Nat, +m: Nat, +signed: Cmp, +at: Cmp) ->
  {path(signed,at,Nat.cmp(b,48n),Nat.cmp(b,57n),E.leaving(start,v,n),
      E.division(v,n,E.quota(E.digit(b)),next(k,xs,start,v,n,b,m))) ==
    body(k,xs,start,v,n,m,signed,S.within(Cmp.is_lt(at),S.word(b))) : S.Value}:
  match signed at:
    case EQ{} _: leave(Nat.is_eq(v,start),n,v)
    case GT{} _: leave(Nat.is_eq(v,start),n,v)
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case LT{} LT{}: tested(k,xs,start,v,n,b,m,Nat.cmp(b,48n),Nat.cmp(b,57n),{==},{==})

# One compiled trip is one source trip, for any position and value.
def agree(+k: Nat, +xs: List<&2,Nat>, +start: Nat, +v: Nat, +n: Nat, +m: Nat) ->
  {E.branch(S.count(xs),W.byte(xs,v),start,v,n,next(k,S.view(xs),start,v,n,W.byte(xs,v),m)) ==
    D.trip(1n+k,S.Modulo{m},S.view(xs),S.word(start),S.word(v),S.word(n)) : S.Value}:
  +inside = Nat.is_lt(v,S.count(xs))
  +b = W.byte(xs,v)
  +signed = Z.compare(v,S.count(xs))
  %Equal.sym(S.Value,S.within(inside,S.fetch(xs,v)),S.within(inside,S.word(b)),fetched(xs,v)) :
    {E.branch(S.count(xs),b,start,v,n,next(k,S.view(xs),start,v,n,b,m)) == body(k,S.view(xs),start,v,n,m,signed,_) : S.Value}
  bound(k,S.view(xs),start,v,n,b,m,signed,Nat.cmp(v,S.count(xs)))

# Rebind the locals after each trip. Only the older temporaries differ.
def walk(+k: Nat, +xs: List<&2,Nat>, +ptr: Nat, +record: Nat, +old: Nat, +start: Nat, +v: Nat, +n: Nat, +ls: W.Locals, +m: Nat, +limit: Nat) ->
  {E.attempt(k,xs,ptr,record,old,start,v,n,ls,m,limit) ==
    D.trip(1n+k,S.Modulo{m},S.view(xs),S.word(start),S.word(v),S.word(n)) : S.Value}:
  match k:
    case 0n:
      %agree(0n,xs,start,v,n,m) : {E.attempt(0n,xs,ptr,record,old,start,v,n,ls,m,limit) == _ : S.Value}
      E.stop(xs,ptr,record,old,start,v,n,ls,m,limit)
    case 1n+ +i:
      +b = W.byte(xs,v)
      %agree(1n+i,xs,start,v,n,m) : {E.attempt(1n+i,xs,ptr,record,old,start,v,n,ls,m,limit) == _ : S.Value}
      %walk(i,xs,ptr,record,old,start,E.moved(v),E.grown(n,E.digit(b)),E.advance(xs,ptr,record,old,start,v,n,ls),m,limit) :
        {E.attempt(1n+i,xs,ptr,record,old,start,v,n,ls,m,limit) == E.branch(S.count(xs),b,start,v,n,_) : S.Value}
      E.step(i,xs,ptr,record,old,start,v,n,ls,m,limit)
