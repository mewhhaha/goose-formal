import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./RootKeys.bend as K
import ./RootNumber.bend as N
import ./RootTables.bend as T
import ./LAWS.bend as L

def body(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +next: S.Value, +key: S.Value, +v: S.Value) -> S.Value:
  +old = T.record(side,xs,other)
  +owner = S.choose(S.binary(S.SignedLe{},S.Exact{},S.word(S.rows(xs)),key),
    S.update(S.apply(~S.resize,S.table(xs),S.apply(~S.pair,next,S.Good{S.PendingRow{T.minus()}})),old,T.key(side)),old)
  S.seq(owner,S.update(S.apply(~S.revise,S.member(owner,T.key(side)),
    S.apply(~S.pair,key,S.apply(~S.pair,S.word(0n),v))),owner,T.key(side)))

def model(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value) -> S.Value:
  +key = K.decoded(i)
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),body(True{},xs,ys,K.next(S.word(i)),S.word(i),v),
    S.seq(key,body(False{},ys,xs,K.next(key),key,v)))

def shape(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat) ->
  {M.run(xs,ys,value,root) == model(xs,ys,B.low(64n,value),S.cast32(S.Exact{},S.word64(root))) : S.Value}:
  {==}

def test(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat) ->
  {G.eval(Req.entry(),C.inputs(xs,ys,value,root),S.Exact{}) ==
   S.choose(S.bit(K.fit(B.low(64n,root))),K.entry(xs,ys,B.low(64n,value)),S.bit(False{})) : S.Value}:
  {==}

def Admitted(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat) -> Type:
  {K.fit(B.low(64n,root)) == True{} : Bool} & {K.entry(xs,ys,B.low(64n,value)) == S.bit(True{}) : S.Value}

def admitted(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, allowed: L.Allowed(xs,ys,value,root)) ->
  Admitted(xs,ys,value,root):
  K.split(K.fit(B.low(64n,root)),K.entry(xs,ys,B.low(64n,value)),
    %test(xs,ys,value,root) : {_ == S.bit(True{}) : S.Value} allowed)

def unchecked(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat) ->
  {body(side,xs,other,S.word(S.sum(64n,i,1n)),S.word(i),S.word(v)) == T.source(side,xs,other,i,v) : S.Value}:
  match side:
    case True{}: {==}
    case False{}: {==}

def branch(+side: Bool, +xs: List<&2,List<&2,Nat>>, +other: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat,
           +sign: {Z.high(63n,i) == False{} : Bool}, facts: K.Facts(xs,i)) ->
  {body(side,xs,other,K.next(S.word(i)),S.word(i),S.word(v)) == T.record(side,T.written(T.minus(),xs,i,v),other) : S.Value}:
  (long,rest) = facts
  (sure,low) = rest
  +goal = T.record(side,T.written(T.minus(),xs,i,v),other)
  %Equal.sym(Bool,K.safe(i),True{},sure) :
    {body(side,xs,other,S.checked(_,S.sum(64n,i,1n)),S.word(i),S.word(v)) == goal : S.Value}
  %Equal.sym(S.Value,body(side,xs,other,S.word(S.sum(64n,i,1n)),S.word(i),S.word(v)),T.source(side,xs,other,i,v),unchecked(side,xs,other,i,v)) :
    {_ == goal : S.Value}
    T.result(side,xs,other,i,v,long,sign,low)

def outcome(+neg: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat,
            up: {Z.high(63n,i) == neg : Bool}, lo: {neg == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
            known: K.Known(xs,ys,i,j,neg)) ->
  {S.choose(S.bit(Bool.not(neg)),body(True{},xs,ys,K.next(S.word(i)),S.word(i),S.word(v)),
     S.seq(K.decoded(i),body(False{},ys,xs,K.next(K.decoded(i)),K.decoded(i),S.word(v)))) ==
   Bool.pick(S.Value,neg,T.record(False{},T.written(T.minus(),ys,j,v),xs),T.record(True{},T.written(T.minus(),xs,i,v),ys)) : S.Value}:
  match neg:
    case False{}: branch(True{},xs,ys,i,v,up,known)
    case True{}:
      (key,facts) = known
      %Equal.sym(S.Value,K.decoded(i),S.word(j),key) :
        {S.seq(_,body(False{},ys,xs,K.next(_),_,S.word(v))) == T.record(False{},T.written(T.minus(),ys,j,v),xs) : S.Value}
        branch(False{},ys,xs,j,v,lo({==}),facts)

def answered(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat,
             lo: {Z.high(63n,i) == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
             known: K.Known(xs,ys,i,j,Z.high(63n,i))) ->
  {model(xs,ys,i,S.word(v)) == L.stored(xs,ys,i,j,v) : S.Value}:
  +neg = Z.high(63n,i)
  +goal = L.stored(xs,ys,i,j,v)
  %Equal.sym(Bool,Cmp.is_ge(Z.order(neg,False{},i,0n)),Bool.not(neg),K.sign(neg,i)) :
    {S.choose(S.bit(_),body(True{},xs,ys,K.next(S.word(i)),S.word(i),S.word(v)),
       S.seq(K.decoded(i),body(False{},ys,xs,K.next(K.decoded(i)),K.decoded(i),S.word(v)))) == goal : S.Value}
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
    shape(xs,ys,value,root),K.cast(B.low(64n,root),fits),
    answered(xs,ys,B.low(64n,value),N.index(63n,value),B.low(32n,B.low(64n,root)),test => N.second(63n,value,test),
      K.known(xs,ys,B.low(64n,value),N.index(63n,value),test => N.first(63n,value,test),ok)))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, allowed: L.Allowed(xs,ys,value,root)) ->
  {M.run(xs,ys,value,root) == L.stored(xs,ys,B.low(64n,value),N.index(63n,value),B.low(32n,B.low(64n,root))) : S.Value}:
  stored(xs,ys,value,root,admitted(xs,ys,value,root,allowed))

def seen(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, up: {Z.high(63n,i) == False{} : Bool}, facts: K.Facts(xs,i)) ->
  {T.lookup(T.written(T.minus(),xs,i,v),i) == S.Word{B.extend(31n,32n,v)} : S.Atom}:
  (long,rest) = facts
  (sure,low) = rest
  T.found(T.minus(),xs,i,v,long,up,low)

def reading(+neg: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +v: Nat,
            up: {Z.high(63n,i) == neg : Bool}, lo: {neg == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool},
            known: K.Known(xs,ys,i,j,neg)) ->
  {Bool.pick(S.Atom,neg,T.lookup(T.written(T.minus(),ys,j,v),j),T.lookup(T.written(T.minus(),xs,i,v),i)) ==
   S.Word{B.extend(31n,32n,v)} : S.Atom}:
  match neg:
    case False{}: seen(xs,i,v,up,known)
    case True{}:
      (key,facts) = known
      seen(ys,j,v,lo({==}),facts)

def fetched(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +r: Nat, fits: {K.fit(r) == True{} : Bool},
            lo: {Z.high(63n,i) == True{} : Bool} -> {Z.high(63n,j) == False{} : Bool}, known: K.Known(xs,ys,i,j,Z.high(63n,i))) ->
  {L.reread(xs,ys,i,j,B.low(32n,r)) == S.Word{r} : S.Atom}:
  %K.same(B.extend(31n,32n,B.low(32n,r)),r,fits) : {L.reread(xs,ys,i,j,B.low(32n,r)) == S.Word{_} : S.Atom}
    reading(Z.high(63n,i),xs,ys,i,j,B.low(32n,r),{==},lo,known)

def loaded(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, valid: Admitted(xs,ys,value,root)) ->
  {L.reread(xs,ys,B.low(64n,value),N.index(63n,value),B.low(32n,B.low(64n,root))) == S.Word{B.low(64n,root)} : S.Atom}:
  (fits,ok) = valid
  fetched(xs,ys,B.low(64n,value),N.index(63n,value),B.low(64n,root),fits,test => N.second(63n,value,test),
    K.known(xs,ys,B.low(64n,value),N.index(63n,value),test => N.first(63n,value,test),ok))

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
