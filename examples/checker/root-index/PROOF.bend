import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./RootNumber.bend as N
import ./RootTables.bend as T
import ./LAWS.bend as L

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

def body(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +next: S.Value, +key: S.Value, +v: S.Value) -> S.Value:
  +old = T.record(side,xs,other)
  +owner = S.choose(S.binary(S.SignedLe{},S.Exact{},S.word(S.rows(xs)),key),
    S.update(S.apply(~S.resize,S.table(xs),S.apply(~S.pair,next,S.Good{S.PendingRow{T.minus()}})),old,T.key(side)),old)
  S.seq(owner,S.update(S.apply(~S.revise,S.member(owner,T.key(side)),
    S.apply(~S.pair,key,S.apply(~S.pair,S.word(0n),v))),owner,T.key(side)))

def decoded(+i: Nat) -> S.Value:
  S.calculate(S.Minus{},False{},S.Exact{},S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.word(i)),S.word(1n))

def model(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value) -> S.Value:
  +key = decoded(i)
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),body(True{},xs,ys,next(S.word(i)),S.word(i),v),
    S.seq(key,body(False{},ys,xs,next(key),key,v)))

def fit(+r: Nat) -> Bool:
  Nat.is_eq(B.extend(31n,32n,B.low(32n,r)),r)

def entry(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),pass(xs,S.word(i)),pass(ys,decoded(i)))

def shape(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat) ->
  {M.run(xs,ys,value,root) == model(xs,ys,B.low(64n,value),S.cast32(S.Exact{},S.word64(root))) : S.Value}:
  {==}

def test(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat) ->
  {G.eval(Req.entry(),C.inputs(xs,ys,value,root),S.Exact{}) ==
   S.choose(S.bit(fit(B.low(64n,root))),entry(xs,ys,B.low(64n,value)),S.bit(False{})) : S.Value}:
  {==}

def Admitted(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat) -> Type:
  {fit(B.low(64n,root)) == True{} : Bool} & {entry(xs,ys,B.low(64n,value)) == S.bit(True{}) : S.Value}

def admitted(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, allowed: L.Allowed(xs,ys,value,root)) ->
  Admitted(xs,ys,value,root):
  split(fit(B.low(64n,root)),entry(xs,ys,B.low(64n,value)),
    %test(xs,ys,value,root) : {_ == S.bit(True{}) : S.Value} allowed)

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

def unchecked(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {body(side,xs,other,S.word(S.sum(64n,i,1n)),S.word(i),S.word(v)) == T.source(side,xs,other,i,v) : S.Value}:
  match side:
    case True{}: {==}
    case False{}: {==}

def branch(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
           +sign: {Z.high(63n,i) == False{} : Bool}, facts: Facts(xs,i)) ->
  {body(side,xs,other,next(S.word(i)),S.word(i),S.word(v)) == T.record(side,T.written(T.minus(),xs,i,v),other) : S.Value}:
  (long,rest) = facts
  (sure,low) = rest
  +goal = T.record(side,T.written(T.minus(),xs,i,v),other)
  %Equal.sym(Bool,safe(i),True{},sure) :
    {body(side,xs,other,S.checked(_,S.sum(64n,i,1n)),S.word(i),S.word(v)) == goal : S.Value}
  %Equal.sym(S.Value,body(side,xs,other,S.word(S.sum(64n,i,1n)),S.word(i),S.word(v)),T.source(side,xs,other,i,v),unchecked(side,xs,other,i,v)) :
    {_ == goal : S.Value}
    T.result(side,xs,other,i,v,long,sign,low)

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

def outcome(+neg: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat,
            up: {Z.high(63n,i) == neg : Bool}, lo: {neg == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
            known: Known(xs,ys,i,j,neg)) ->
  {S.choose(S.bit(Bool.not(neg)),body(True{},xs,ys,next(S.word(i)),S.word(i),S.word(v)),
     S.seq(decoded(i),body(False{},ys,xs,next(decoded(i)),decoded(i),S.word(v)))) ==
   Bool.pick(S.Value,neg,T.record(False{},T.written(T.minus(),ys,j,v),xs),T.record(True{},T.written(T.minus(),xs,i,v),ys)) : S.Value}:
  match neg:
    case False{}: branch(True{},xs,ys,i,v,up,known)
    case True{}:
      (key,facts) = known
      %Equal.sym(S.Value,decoded(i),S.word(j),key) :
        {S.seq(_,body(False{},ys,xs,next(_),_,S.word(v))) == T.record(False{},T.written(T.minus(),ys,j,v),xs) : S.Value}
        branch(False{},ys,xs,j,v,lo({==}),facts)

# The word operations stay symbolic in the key until the last step.
def known(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
          same: {Z.high(63n,i) == True{} : Bool} -> {S.difference(64n,0n,i) == 1n+j : Nat},
          ok: {entry(xs,ys,i) == S.bit(True{}) : S.Value}) -> Known(xs,ys,i,j,Z.high(63n,i)):
  +neg = Z.high(63n,i)
  selected(neg,xs,ys,i,j,same,
    %sign(neg,i) : {S.choose(S.bit(_),pass(xs,S.word(i)),pass(ys,decoded(i))) == S.bit(True{}) : S.Value} ok)

def answered(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat,
             lo: {Z.high(63n,i) == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
             known: Known(xs,ys,i,j,Z.high(63n,i))) ->
  {model(xs,ys,i,S.word(v)) == L.stored(xs,ys,i,j,v) : S.Value}:
  +neg = Z.high(63n,i)
  +goal = L.stored(xs,ys,i,j,v)
  %Equal.sym(Bool,Cmp.is_ge(Z.order(neg,False{},i,0n)),Bool.not(neg),sign(neg,i)) :
    {S.choose(S.bit(_),body(True{},xs,ys,next(S.word(i)),S.word(i),S.word(v)),
       S.seq(decoded(i),body(False{},ys,xs,next(decoded(i)),decoded(i),S.word(v)))) == goal : S.Value}
    outcome(neg,xs,ys,i,j,v,{==},lo,known)

# Compose with every word opaque. Comparing two unfolded forms of the
# decoded key would expand 2^64 - 1.
def linked(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +run: S.Value, +narrow: S.Value, +answer: S.Value,
           start: {run == model(xs,ys,i,narrow) : S.Value}, fits: {narrow == S.word(v) : S.Value},
           rest: {model(xs,ys,i,S.word(v)) == answer : S.Value}) -> {run == answer : S.Value}:
  %Equal.sym(S.Value,run,model(xs,ys,i,narrow),start) : {_ == answer : S.Value}
  %Equal.sym(S.Value,narrow,S.word(v),fits) : {model(xs,ys,i,_) == answer : S.Value}
    rest

def stored(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, valid: Admitted(xs,ys,value,root)) ->
  {M.run(xs,ys,value,root) == L.stored(xs,ys,B.low(64n,value),N.index(63n,value),B.low(32n,B.low(64n,root))) : S.Value}:
  (fits,ok) = valid
  linked(xs,ys,B.low(64n,value),B.low(32n,B.low(64n,root)),M.run(xs,ys,value,root),S.cast32(S.Exact{},S.word64(root)),
    L.stored(xs,ys,B.low(64n,value),N.index(63n,value),B.low(32n,B.low(64n,root))),
    shape(xs,ys,value,root),cast(B.low(64n,root),fits),
    answered(xs,ys,B.low(64n,value),N.index(63n,value),B.low(32n,B.low(64n,root)),test => N.second(63n,value,test),
      known(xs,ys,B.low(64n,value),N.index(63n,value),test => N.first(63n,value,test),ok)))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, allowed: L.Allowed(xs,ys,value,root)) ->
  {M.run(xs,ys,value,root) == L.stored(xs,ys,B.low(64n,value),N.index(63n,value),B.low(32n,B.low(64n,root))) : S.Value}:
  stored(xs,ys,value,root,admitted(xs,ys,value,root,allowed))

def seen(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, up: {Z.high(63n,i) == False{} : Bool}, facts: Facts(xs,i)) ->
  {T.lookup(T.written(T.minus(),xs,i,v),i) == S.Word{B.extend(31n,32n,v)} : S.Atom}:
  (long,rest) = facts
  (sure,low) = rest
  T.found(T.minus(),xs,i,v,long,up,low)

def reading(+neg: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat,
            up: {Z.high(63n,i) == neg : Bool}, lo: {neg == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
            known: Known(xs,ys,i,j,neg)) ->
  {Bool.pick(S.Atom,neg,T.lookup(T.written(T.minus(),ys,j,v),j),T.lookup(T.written(T.minus(),xs,i,v),i)) ==
   S.Word{B.extend(31n,32n,v)} : S.Atom}:
  match neg:
    case False{}: seen(xs,i,v,up,known)
    case True{}:
      (key,facts) = known
      seen(ys,j,v,lo({==}),facts)

def same(a: Nat, b: Nat, ok: {Nat.is_eq(a,b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: Empty.absurd({0n == 1n+j : Nat},E.conflict(ok))
    case 1n+i 0n: Empty.absurd({1n+i == 0n : Nat},E.conflict(ok))
    case 1n+i 1n+j:
      %same(i,j,ok) : {1n+i == 1n+_ : Nat}
        {==}

def fetched(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +r: Nat, fits: {fit(r) == True{} : Bool},
            lo: {Z.high(63n,i) == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool}, known: Known(xs,ys,i,j,Z.high(63n,i))) ->
  {L.reread(xs,ys,i,j,B.low(32n,r)) == S.Word{r} : S.Atom}:
  %same(B.extend(31n,32n,B.low(32n,r)),r,fits) : {L.reread(xs,ys,i,j,B.low(32n,r)) == S.Word{_} : S.Atom}
    reading(Z.high(63n,i),xs,ys,i,j,B.low(32n,r),{==},lo,known)

def loaded(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, valid: Admitted(xs,ys,value,root)) ->
  {L.reread(xs,ys,B.low(64n,value),N.index(63n,value),B.low(32n,B.low(64n,root))) == S.Word{B.low(64n,root)} : S.Atom}:
  (fits,ok) = valid
  fetched(xs,ys,B.low(64n,value),N.index(63n,value),B.low(64n,root),fits,test => N.second(63n,value,test),
    known(xs,ys,B.low(64n,value),N.index(63n,value),test => N.first(63n,value,test),ok))

def L.root(xs,ys,value,root,allowed):
  +xs = xs
  +ys = ys
  +value = value
  +root = root
  +allowed = allowed
  (result(xs,ys,value,root,allowed),loaded(xs,ys,value,root,admitted(xs,ys,value,root,allowed)))

def final(+neg: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +as: List<&2,List<&2,Nat>>, +bs: List<&2,List<&2,Nat>>) ->
  (&answer:S.Atom -> {Bool.pick(S.Value,neg,T.record(False{},bs,xs),T.record(True{},as,ys)) == S.Good{answer} : S.Value}):
  match neg:
    case True{}: (S.Field{11n,S.Table{xs},S.Field{12n,S.Table{bs},S.EmptyRecord{}}},{==})
    case False{}: (S.Field{11n,S.Table{as},S.Field{12n,S.Table{ys},S.EmptyRecord{}}},{==})

def successful(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat, +run: S.Value,
               same: {run == L.stored(xs,ys,i,j,v) : S.Value}) -> (&answer:S.Atom -> {run == S.Good{answer} : S.Value}):
  %Equal.sym(S.Value,run,L.stored(xs,ys,i,j,v),same) : (&answer:S.Atom -> {_ == S.Good{answer} : S.Value})
    final(Z.high(63n,i),xs,ys,T.written(T.minus(),xs,i,v),T.written(T.minus(),ys,j,v))

def Safety.total(xs,ys,value,root,allowed):
  +xs = xs
  +ys = ys
  +value = value
  +root = root
  successful(xs,ys,B.low(64n,value),N.index(63n,value),B.low(32n,B.low(64n,root)),M.run(xs,ys,value,root),
    result(xs,ys,value,root,allowed))

# Key 0 enlarges an empty node table and stores root 0.
def Safety.satisfiable():
  ([],[],0n,0n,{==})
