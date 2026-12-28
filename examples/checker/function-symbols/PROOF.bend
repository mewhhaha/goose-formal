import Base
import ./Capture.bend as C
import ./Enlarge.bend as E
import ./Goose.bend as G
import ./LAWS.bend as L
import ./ListLinks.bend as Links
import ./Model.bend as M
import ./Requires.bend as Entry
import ./RootKeys.bend as K
import ./RootTables.bend as T
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def again(value: S.Value) -> S.Value:
  S.chain(value,+v => v)

def ensure(+v: S.Value, key: Nat, resized: S.Value, need: Bool) -> S.Value:
  S.choose(S.bit(need),again(S.update(resized,v,key)),v)

def resize(xs: S.Value, size: S.Value, fill: S.Cell) -> S.Value:
  S.apply(~S.fit,xs,S.apply(~S.pair,size,S.Good{S.PendingRow{[fill]}}))

def request(+v: S.Value, +key: Nat, +old: S.Value, +i: Nat, fill: S.Cell) -> S.Value:
  S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(old),S.word(i)),
    again(S.update(resize(old,K.next(S.word(i)),fill),v,key)),v)

def grow(+v: S.Value, +key: Nat, i: Nat, fill: S.Cell) -> S.Value:
  request(v,key,S.member(v,key),i,fill)

def store(+v: S.Value, +key: Nat, i: Nat, value: Nat) -> S.Value:
  S.update(S.apply(~S.revise,S.member(v,key),
    S.Good{S.Pair{S.Word{i},S.Pair{S.Word{0n},S.Word{value}}}}),v,key)

# Both arrays have their final lengths before either scalar is written.
def publish(v: S.Value, +i: Nat, base: Nat, count: Nat) -> S.Value:
  S.chain(store(v,29n,i,base),+w => again(store(w,30n,i,count)))

def second(v: S.Value, +i: Nat, base: Nat, count: Nat) -> S.Value:
  S.chain(grow(v,30n,i,S.Scalar{0n}),+w => publish(w,i,base,count))

def assign(v: S.Value, +i: Nat, base: Nat, count: Nat) -> S.Value:
  S.chain(grow(v,29n,i,S.Ones{32n}),+w => second(w,i,base,count))

def increment(+n: Nat, safe: {K.safe(n) == True{} : Bool}) ->
  {K.next(S.word(n)) == S.word(S.sum(64n,n,1n)) : S.Value}:
  %Equal.sym(Bool,K.safe(n),True{},safe) : {S.checked(_,S.sum(64n,n,1n)) == S.word(S.sum(64n,n,1n)) : S.Value}
    {==}

# The same lemma covers either field, including the branch that keeps
# the whole old array when the selected index is already present.
def resized(+v: S.Value, +key: Nat, +xs: Rows(), +fill: S.Cell, +i: Nat, here: Bool,
            same: {Nat.is_lt(i,S.rows(xs)) == here : Bool},
            keep: {v == again(S.update(S.table(xs),v,key)) : S.Value},
            low: {Z.high(32n,1n+i) == False{} : Bool}) ->
  {ensure(v,key,S.fit_rows(xs,1n+i,[fill]),Bool.not(here)) ==
   again(S.update(S.table(Bool.pick(Rows(),here,xs,E.filled_rows(fill,xs,1n+i))),v,key)) : S.Value}:
  match here:
    case True{}: keep
    case False{}:
      +new = S.table(E.filled_rows(fill,xs,1n+i))
      %Equal.sym(S.Value,S.fit_rows(xs,1n+i,[fill]),new,E.fit_one(fill,xs,1n+i,low,E.beyond(S.rows(xs),i,same))) :
        {ensure(v,key,_,True{}) == again(S.update(new,v,key)) : S.Value}
      {==}

def enough(+v: S.Value, +key: Nat, +xs: Rows(), +fill: S.Cell, +i: Nat,
           read: {S.member(v,key) == S.table(xs) : S.Value},
           keep: {v == again(S.update(S.table(xs),v,key)) : S.Value},
           +sign: {Z.high(63n,i) == False{} : Bool}, allowed: K.Facts(xs,i)) ->
  {grow(v,key,i,fill) == again(S.update(S.table(T.extended([fill],xs,i)),v,key)) : S.Value}:
  (long,limits) = allowed
  (safe,low) = limits
  +out = again(S.update(S.table(T.extended([fill],xs,i)),v,key))
  +n = S.rows(xs)
  +need = Cmp.is_le(Z.compare(n,i))
  +next = S.sum(64n,i,1n)
  +same = E.successor(63n,i,sign)
  +new = S.fit_rows(xs,1n+i,[fill])
  %Equal.sym(S.Value,S.member(v,key),S.table(xs),read) : {request(v,key,_,i,fill) == out : S.Value}
  %Equal.sym(S.Value,K.next(S.word(i)),S.word(next),increment(i,safe)) :
    {ensure(v,key,resize(S.table(xs),_,fill),need) == out : S.Value}
  %Equal.sym(Nat,next,1n+i,same) : {ensure(v,key,S.fit_rows(xs,_,[fill]),need) == out : S.Value}
  %Equal.sym(Bool,Z.high(63n,n),False{},long) : {ensure(v,key,new,Cmp.is_le(Z.order(_,Z.high(63n,i),n,i))) == out : S.Value}
  %Equal.sym(Bool,Z.high(63n,i),False{},sign) : {ensure(v,key,new,Cmp.is_le(Z.order(False{},_,n,i))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_le(n,i),Bool.not(Nat.is_lt(i,n)),E.reversed(n,i)) : {ensure(v,key,new,_) == out : S.Value}
  resized(v,key,xs,fill,i,Nat.is_lt(i,n),{==},keep,%same : {Z.high(32n,_) == False{} : Bool} low)

def stored(+xs: Rows(), +ys: Rows(), +i: Nat, +base: Nat, +count: Nat,
           left: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}, right: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {publish(S.Good{L.record(xs,ys)},i,base,count) ==
   S.Good{L.record(S.replaced(xs,i,0n,base),S.replaced(ys,i,0n,count))} : S.Value}:
  +a = S.replaced(xs,i,0n,base)
  +b = S.replaced(ys,i,0n,count)
  +old : S.Value = S.Good{L.record(xs,ys)}
  +next : S.Value = S.Good{L.record(a,ys)}
  +out : S.Value = S.Good{L.record(a,b)}
  %Equal.sym(S.Value,S.set_row(xs,i,0n,base),S.table(a),Links.allowed(xs,i,0n,base,left)) :
    {S.chain(S.update(_,old,29n),+w => again(store(w,30n,i,count))) == out : S.Value}
  %Equal.sym(S.Value,S.set_row(ys,i,0n,count),S.table(b),Links.allowed(ys,i,0n,count,right)) :
    {again(S.update(_,next,30n)) == out : S.Value}
  {==}

def changed(+xs: Rows(), +ys: Rows(), +i: Nat, +base: Nat, +count: Nat, +sign: {Z.high(63n,i) == False{} : Bool},
            facts: K.Facts(xs,i) & K.Facts(ys,i)) ->
  {assign(S.Good{L.record(xs,ys)},i,base,count) ==
   S.Good{L.record(T.written(T.minus(),xs,i,base),T.written(E.zero(),ys,i,count))} : S.Value}:
  (left,right) = facts
  +a = T.extended(T.minus(),xs,i)
  +b = T.extended(E.zero(),ys,i)
  +old : S.Value = S.Good{L.record(xs,ys)}
  +one : S.Value = S.Good{L.record(a,ys)}
  +both : S.Value = S.Good{L.record(a,b)}
  +out : S.Value = S.Good{L.record(T.written(T.minus(),xs,i,base),T.written(E.zero(),ys,i,count))}
  %Equal.sym(S.Value,grow(old,29n,i,S.Ones{32n}),one,enough(old,29n,xs,S.Ones{32n},i,{==},{==},sign,left)) :
    {S.chain(_,+w => second(w,i,base,count)) == out : S.Value}
  %Equal.sym(S.Value,grow(one,30n,i,S.Scalar{0n}),both,enough(one,30n,ys,S.Scalar{0n},i,{==},{==},sign,right)) :
    {S.chain(_,+w => publish(w,i,base,count)) == out : S.Value}
  stored(a,b,i,base,count,T.bounded(T.minus(),xs,i),T.bounded(E.zero(),ys,i))

def lengths(+xs: Rows(), ys: Rows(), i: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(S.rows(xs),0n))),K.pass(ys,S.word(i)),S.bit(False{}))

def limits(xs: Rows(), ys: Rows(), +i: Nat) -> S.Value:
  S.choose(S.bit(K.safe(i)),lengths(xs,ys,i),S.bit(False{}))

def two(+xs: Rows(), +ys: Rows(), +i: Nat,
        checks: {Cmp.is_ge(Z.compare(S.rows(xs),0n)) == True{} : Bool} & {K.pass(ys,S.word(i)) == S.bit(True{}) : S.Value}) ->
  K.Facts(xs,i) & K.Facts(ys,i):
  (first,rest) = checks
  +rest = rest
  limits = Pair.snd({Z.high(63n,S.rows(ys)) == False{} : Bool},
    {K.safe(i) == True{} : Bool} & {Z.high(32n,S.sum(64n,i,1n)) == False{} : Bool},K.facts(ys,i,rest))
  ((K.positive(Z.high(63n,S.rows(xs)),S.rows(xs),first),limits),K.facts(ys,i,rest))

def sign(+high: Bool, +n: Nat, same: {Cmp.is_lt(Z.order(high,False{},n,0n)) == False{} : Bool}) ->
  {high == False{} : Bool}:
  match high:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},E.conflict(Equal.sym(Bool,True{},False{},same)))

def select(+xs: Rows(), +ys: Rows(), +i: Nat, +base: Nat, +count: Nat, negative: Bool,
           same: {Cmp.is_lt(Z.compare(i,0n)) == negative : Bool},
           ok: {S.choose(S.bit(negative),S.bit(True{}),limits(xs,ys,i)) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(negative),S.Good{L.record(xs,ys)},assign(S.Good{L.record(xs,ys)},i,base,count)) ==
   S.Good{Bool.pick(S.Atom,negative,L.record(xs,ys),
     L.record(T.written(T.minus(),xs,i,base),T.written(E.zero(),ys,i,count)))} : S.Value}:
  match negative:
    case True{}: {==}
    case False{}:
      +pass = K.pass(ys,S.word(i))
      bounds = Pair.snd({K.safe(i) == True{} : Bool},{lengths(xs,ys,i) == S.bit(True{}) : S.Value},
        K.split(K.safe(i),lengths(xs,ys,i),ok))
      changed(xs,ys,i,base,count,sign(Z.high(63n,i),i,same),
        two(xs,ys,i,K.split(Cmp.is_ge(Z.compare(S.rows(xs),0n)),pass,bounds)))

def L.assigned(xs,ys,node,base,count,ok):
  +i = S.bits64(node)
  select(xs,ys,i,base,count,Cmp.is_lt(Z.compare(i,0n)),{==},ok)

def Safety.total(xs,ys,node,base,count,ok):
  +xs = xs
  +ys = ys
  +node = node
  +base = base
  +count = count
  (L.final(xs,ys,S.bits64(node),base,count),L.assigned(xs,ys,node,base,count,ok))

def Safety.satisfiable():
  ([],([],(0n,(0n,(0n,{==})))))
