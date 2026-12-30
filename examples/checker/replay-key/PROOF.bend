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

def change(+xs: Rows(), +size: Nat) -> S.Value:
  S.update(S.resize_rows(xs,size,T.minus()),S.Good{L.record(xs)},28n)

def grow(+xs: Rows(), +i: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_le(Z.compare(S.rows(xs),i))),
    S.update(S.apply(~S.resize,S.table(xs),S.apply(~S.pair,K.next(S.word(i)),S.Good{S.PendingRow{T.minus()}})),
      S.Good{L.record(xs)},28n),S.Good{L.record(xs)})

def assign(+v: S.Value, +i: Nat, +key: Nat) -> S.Value:
  S.bind(v,+w => S.update(S.apply(~S.revise,S.member(w,28n),
    S.Good{S.Pair{S.Word{i},S.Pair{S.Word{0n},S.Word{key}}}}),w,28n))

def increment(+n: Nat, safe: {K.safe(n) == True{} : Bool}) ->
  {K.next(S.word(n)) == S.word(S.sum(64n,n,1n)) : S.Value}:
  %Equal.sym(Bool,K.safe(n),True{},safe) : {S.checked(_,S.sum(64n,n,1n)) == S.word(S.sum(64n,n,1n)) : S.Value}
    {==}

def picked(+xs: Rows(), +i: Nat, here: Bool,
           same: {Nat.is_lt(i,S.rows(xs)) == here : Bool},
           low: {Z.high(32n,1n+i) == False{} : Bool}) ->
  {S.choose(S.bit(Bool.not(here)),change(xs,1n+i),S.Good{L.record(xs)}) ==
   S.Good{L.record(Bool.pick(Rows(),here,xs,E.filled_rows(S.Ones{32n},xs,1n+i)))} : S.Value}:
  match here:
    case True{}: {==}
    case False{}:
      +n = S.rows(xs)
      +ys = E.filled_rows(S.Ones{32n},xs,1n+i)
      +old : S.Value = S.Good{L.record(xs)}
      %Equal.sym(Bool,Z.high(32n,1n+i),False{},low) :
        {S.update(S.within(Bool.and(Bool.not(_),Nat.is_lt(n,1n+i)),S.table(ys)),old,28n) == S.Good{L.record(ys)} : S.Value}
      %Equal.sym(Bool,Nat.is_lt(n,1n+i),True{},E.beyond(n,i,same)) :
        {S.update(S.within(_,S.table(ys)),old,28n) == S.Good{L.record(ys)} : S.Value}
      {==}

def enough(+xs: Rows(), +i: Nat, +sign: {Z.high(63n,i) == False{} : Bool}, allowed: K.Facts(xs,i)) ->
  {grow(xs,i) == S.Good{L.record(T.extended(T.minus(),xs,i))} : S.Value}:
  (long,limits) = allowed
  (safe,low) = limits
  +old : S.Value = S.Good{L.record(xs)}
  +out : S.Value = S.Good{L.record(T.extended(T.minus(),xs,i))}
  +n = S.rows(xs)
  +need = S.bit(Cmp.is_le(Z.compare(n,i)))
  +next = S.sum(64n,i,1n)
  +same = E.successor(63n,i,sign)
  +new = change(xs,1n+i)
  %Equal.sym(S.Value,K.next(S.word(i)),S.word(next),increment(i,safe)) :
    {S.choose(need,S.update(S.apply(~S.resize,S.table(xs),S.apply(~S.pair,_,S.Good{S.PendingRow{T.minus()}})),old,28n),old) == out : S.Value}
  %Equal.sym(Nat,next,1n+i,same) : {S.choose(need,change(xs,_),old) == out : S.Value}
  %Equal.sym(Bool,Z.high(63n,n),False{},long) :
    {S.choose(S.bit(Cmp.is_le(Z.order(_,Z.high(63n,i),n,i))),new,old) == out : S.Value}
  %Equal.sym(Bool,Z.high(63n,i),False{},sign) :
    {S.choose(S.bit(Cmp.is_le(Z.order(False{},_,n,i))),new,old) == out : S.Value}
  %Equal.sym(Bool,Nat.is_le(n,i),Bool.not(Nat.is_lt(i,n)),E.reversed(n,i)) :
    {S.choose(S.bit(_),new,old) == out : S.Value}
  picked(xs,i,Nat.is_lt(i,n),{==},%same : {Z.high(32n,_) == False{} : Bool} low)

def changed(+xs: Rows(), +i: Nat, +key: Nat, sign: {Z.high(63n,i) == False{} : Bool}, allowed: K.Facts(xs,i)) ->
  {assign(grow(xs,i),i,key) == S.Good{L.record(T.written(T.minus(),xs,i,key))} : S.Value}:
  +ys = T.extended(T.minus(),xs,i)
  +v : S.Value = S.Good{L.record(ys)}
  +out : S.Value = S.Good{L.record(T.written(T.minus(),xs,i,key))}
  %Equal.sym(S.Value,grow(xs,i),v,enough(xs,i,sign,allowed)) : {assign(_,i,key) == out : S.Value}
  %Equal.sym(S.Value,S.set_row(ys,i,0n,key),S.table(S.replaced(ys,i,0n,key)),
    Links.allowed(ys,i,0n,key,T.bounded(T.minus(),xs,i))) : {S.update(_,v,28n) == out : S.Value}
  {==}

def sign(+high: Bool, +n: Nat, same: {Cmp.is_lt(Z.order(high,False{},n,0n)) == False{} : Bool}) ->
  {high == False{} : Bool}:
  match high:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},E.conflict(Equal.sym(Bool,True{},False{},same)))

def select(+xs: Rows(), +i: Nat, +key: Nat, negative: Bool,
           same: {Cmp.is_lt(Z.compare(i,0n)) == negative : Bool},
           ok: {S.choose(S.bit(negative),S.bit(True{}),
                 S.choose(S.bit(K.safe(i)),K.pass(xs,S.word(i)),S.bit(False{}))) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(negative),S.Good{L.record(xs)},assign(grow(xs,i),i,key)) ==
   S.Good{Bool.pick(S.Atom,negative,L.record(xs),L.record(T.written(T.minus(),xs,i,key)))} : S.Value}:
  match negative:
    case True{}: {==}
    case False{}:
      checked = Pair.snd({K.safe(i) == True{} : Bool},{K.pass(xs,S.word(i)) == S.bit(True{}) : S.Value},
        K.split(K.safe(i),K.pass(xs,S.word(i)),ok))
      changed(xs,i,key,sign(Z.high(63n,i),i,same),K.facts(xs,i,checked))

def L.assigned(xs,node,key,ok):
  +i = S.bits64(node)
  select(xs,i,key,Cmp.is_lt(Z.compare(i,0n)),{==},ok)

def Safety.total(xs,node,key,ok):
  +xs = xs
  +node = node
  +key = key
  (L.final(xs,S.bits64(node),key),L.assigned(xs,node,key,ok))

def Safety.satisfiable():
  ([],(2n,(17n,{==})))
