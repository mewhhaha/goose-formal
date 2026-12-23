import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./RootNumber.bend as N

# What an accepted key says about the head array that it selects. The
# checked additions and subtractions of the source cannot fail for it.
def shown(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{b}}: b
    case _: False{}

def holds(+b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  %ok : {b == shown(_) : Bool}
    {==}

def refuse(+b: Bool, ok: {S.choose(S.bit(b),S.Fault{},S.bit(False{})) == S.bit(True{}) : S.Value}) -> Empty:
  match b:
    case True{}: E.conflict(%ok : {False{} == shown(_) : Bool} {==})
    case False{}: E.conflict(holds(False{},ok))

def split(+b: Bool, +v: S.Value, ok: {S.choose(S.bit(b),v,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {b == True{} : Bool} & {v == S.bit(True{}) : S.Value}:
  match b:
    case True{}: ({==},ok)
    case False{}: Empty.absurd({False{} == True{} : Bool} & {v == S.bit(True{}) : S.Value},E.conflict(holds(False{},ok)))

def positive(+high: Bool, +n: Nat, ok: {Cmp.is_ge(Z.order(high,False{},n,0n)) == True{} : Bool}) -> {high == False{} : Bool}:
  match high:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},E.conflict(ok))

def next(+key: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},key,S.word(1n))

def limited(+next: S.Value) -> S.Value:
  S.binary(S.Le{},S.Exact{},next,S.boundary(False{},32n))

def pass(+xs: List<&2,List<&2,Nat>>, +key: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(S.rows(xs),0n))),limited(next(key)),S.bit(False{}))

def decoded(+i: Nat) -> S.Value:
  S.calculate(S.Minus{},False{},S.Exact{},S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.word(i)),S.word(1n))

def fit(+r: Nat) -> Bool:
  Nat.is_eq(B.extend(31n,32n,B.low(32n,r)),r)

def entry(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),pass(xs,S.word(i)),pass(ys,decoded(i)))

def either(+a: Bool, +v: S.Value) -> {S.within(Bool.or(a,True{}),v) == v : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def casting(+a: Bool, +b: Bool, +v: S.Value, ok: {b == True{} : Bool}) -> {S.within(Bool.or(a,b),v) == v : S.Value}:
  %Equal.sym(Bool,b,True{},ok) : {S.within(Bool.or(a,_),v) == v : S.Value}
    either(a,v)

def cast(+r: Nat, ok: {fit(r) == True{} : Bool}) -> {S.cast32(S.Exact{},S.word(r)) == S.word(B.low(32n,r)) : S.Value}:
  casting(Bool.not(Z.high(31n,r)),fit(r),S.word(B.low(32n,r)),ok)

def opened(+b: Bool, ok: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},E.conflict(ok))

def small(+safe: Bool, +t: Nat, ok: {limited(S.checked(safe,t)) == S.bit(True{}) : S.Value}) ->
  {safe == True{} : Bool} & {Z.high(32n,t) == False{} : Bool}:
  match safe:
    case True{}: ({==},opened(Z.high(32n,t),holds(Bool.not(Z.high(32n,t)),ok)))
    case False{}: Empty.absurd({False{} == True{} : Bool} & {Z.high(32n,t) == False{} : Bool},refuse(True{},ok))

def safe(+i: Nat) -> Bool:
  S.safe(S.Plus{},63n,i,1n)

def Facts(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> Type:
  {Z.high(63n,S.rows(xs)) == False{} : Bool} & {safe(i) == True{} : Bool} & {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool}

def gathered(+xs: List<&2,List<&2,Nat>>, +i: Nat,
             both: {Cmp.is_ge(Z.compare(S.rows(xs),0n)) == True{} : Bool} & {limited(next(S.word(i))) == S.bit(True{}) : S.Value}) -> Facts(xs,i):
  (long,rest) = both
  (positive(Z.high(63n,S.rows(xs)),S.rows(xs),long),small(safe(i),S.sum(64n,i,1n),rest))

def facts(+xs: List<&2,List<&2,Nat>>, +i: Nat, ok: {pass(xs,S.word(i)) == S.bit(True{}) : S.Value}) -> Facts(xs,i):
  gathered(xs,i,split(Cmp.is_ge(Z.compare(S.rows(xs),0n)),limited(next(S.word(i))),ok))

def step(+a: S.Value) -> S.Value:
  S.calculate(S.Minus{},False{},S.Exact{},a,S.word(1n))

# An accepted key cannot come from an overflowing subtraction.
def second(+sure: Bool, +j: Nat, +long: Bool,
           ok: {S.choose(S.bit(long),limited(next(S.checked(sure,j))),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {S.checked(sure,j) == S.word(j) : S.Value}:
  match sure:
    case True{}: {==}
    case False{}: Empty.absurd({S.Fault{} == S.word(j) : S.Value},refuse(long,ok))

def first(+sure: Bool, +a: Nat, +long: Bool,
          ok: {S.choose(S.bit(long),limited(next(step(S.checked(sure,a)))),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {step(S.checked(sure,a)) == S.word(S.difference(64n,a,1n)) : S.Value}:
  match sure:
    case True{}: second(S.safe(S.Minus{},63n,a,1n),S.difference(64n,a,1n),long,ok)
    case False{}: Empty.absurd({S.Fault{} == S.word(S.difference(64n,a,1n)) : S.Value},refuse(long,ok))

def index(+ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, ok: {pass(ys,decoded(i)) == S.bit(True{}) : S.Value},
          same: {S.difference(64n,0n,i) == 1n+j : Nat}) -> {decoded(i) == S.word(j) : S.Value}:
  +a = S.difference(64n,0n,i)
  Equal.trans(S.Value,decoded(i),S.word(S.difference(64n,a,1n)),S.word(j),
    first(S.safe(S.Minus{},63n,0n,i),a,Cmp.is_ge(Z.compare(S.rows(ys),0n)),ok),
    %Equal.sym(Nat,a,1n+j,same) : {S.word(S.difference(64n,_,1n)) == S.word(j) : S.Value}
    %Equal.sym(Nat,S.difference(64n,1n+j,1n),j,N.decrement(j)) : {S.word(_) == S.word(j) : S.Value}
      {==})

def nonnegative(+i: Nat) -> {Cmp.is_ge(Nat.cmp(i,0n)) == True{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+_: {==}

def sign(+neg: Bool, +i: Nat) -> {Cmp.is_ge(Z.order(neg,False{},i,0n)) == Bool.not(neg) : Bool}:
  match neg:
    case True{}: {==}
    case False{}: nonnegative(i)

def Known(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +neg: Bool) -> Type:
  match neg:
    case True{}: {decoded(i) == S.word(j) : S.Value} & Facts(ys,j)
    case False{}: Facts(xs,i)

def negative(+ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, same: {S.difference(64n,0n,i) == 1n+j : Nat},
             +ok: {pass(ys,decoded(i)) == S.bit(True{}) : S.Value}) ->
  {decoded(i) == S.word(j) : S.Value} & Facts(ys,j):
  +key : {decoded(i) == S.word(j) : S.Value} = index(ys,i,j,ok,same)
  (key,facts(ys,j,%key : {pass(ys,_) == S.bit(True{}) : S.Value} ok))

# The entry condition describes the selected table only.
def selected(+neg: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
             same: {neg == True{} : Bool} -> {S.difference(64n,0n,i) == 1n+j : Nat},
             ok: {S.choose(S.bit(Bool.not(neg)),pass(xs,S.word(i)),pass(ys,decoded(i))) == S.bit(True{}) : S.Value}) ->
  Known(xs,ys,i,j,neg):
  match neg:
    case False{}: facts(xs,i,ok)
    case True{}: negative(ys,i,j,same({==}),ok)

# The word operations stay symbolic in the key until the last step.
def known(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
          same: {Z.high(63n,i) == True{} : Bool} -> {S.difference(64n,0n,i) == 1n+j : Nat},
          ok: {entry(xs,ys,i) == S.bit(True{}) : S.Value}) -> Known(xs,ys,i,j,Z.high(63n,i)):
  +neg = Z.high(63n,i)
  selected(neg,xs,ys,i,j,same,
    %sign(neg,i) : {S.choose(S.bit(_),pass(xs,S.word(i)),pass(ys,decoded(i))) == S.bit(True{}) : S.Value} ok)

def same(a: Nat, b: Nat, ok: {Nat.is_eq(a,b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: Empty.absurd({0n == 1n+j : Nat},E.conflict(ok))
    case 1n+i 0n: Empty.absurd({1n+i == 0n : Nat},E.conflict(ok))
    case 1n+i 1n+j:
      %same(i,j,ok) : {1n+i == 1n+_ : Nat}
        {==}
