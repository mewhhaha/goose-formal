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
import ./RowPush.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def again(value: S.Value) -> S.Value:
  S.chain(value,+v => v)

def grow(+v: S.Value, +i: Nat) -> S.Value:
  +old = S.member(v,253n)
  S.choose(S.binary(S.SignedLe{},S.Exact{},S.length(old),S.word(i)),
    again(S.update(S.apply(~S.fit,old,S.apply(~S.pair,K.next(S.word(i)),R.cons(S.word(0n),R.empty()))),v,253n)),v)

def store(+v: S.Value, i: Nat) -> S.Value:
  again(S.update(S.apply(~S.revise,S.member(v,253n),
    S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),S.member(v,254n)))),v,253n))

def finish(+v: S.Value, +i: Nat) -> S.Value:
  S.chain(grow(v,i),+w => store(w,i))

def bump(+v: S.Value, i: Nat) -> S.Value:
  S.chain(S.update(K.next(S.member(v,254n)),v,254n),+w => finish(w,i))

def increment(+n: Nat, safe: {K.safe(n) == True{} : Bool}) ->
  {K.next(S.word(n)) == S.word(L.next(n)) : S.Value}:
  %Equal.sym(Bool,K.safe(n),True{},safe) : {S.checked(_,L.next(n)) == S.word(L.next(n)) : S.Value}
  {==}

def ensure(+old: S.Value, grown: S.Value, need: Bool) -> S.Value:
  S.choose(S.bit(need),again(S.update(grown,old,253n)),old)

def resized(+stamps: Rows(), +clock: Nat, +i: Nat, here: Bool,
            same: {Nat.is_lt(i,S.rows(stamps)) == here : Bool},
            low: {Z.high(32n,1n+i) == False{} : Bool}) ->
  {ensure(S.Good{L.record(False{},stamps,clock)},S.fit_rows(stamps,1n+i,E.zero()),Bool.not(here)) ==
   S.Good{L.record(False{},Bool.pick(Rows(),here,stamps,E.zero_rows(stamps,1n+i)),clock)} : S.Value}:
  match here:
    case True{}: {==}
    case False{}:
      +v : S.Value = S.Good{L.record(False{},stamps,clock)}
      +zs = E.zero_rows(stamps,1n+i)
      +out : S.Value = S.Good{L.record(False{},zs,clock)}
      %Equal.sym(S.Value,S.fit_rows(stamps,1n+i,E.zero()),S.table(zs),E.fit_zero(stamps,1n+i,low,E.beyond(S.rows(stamps),i,same))) :
        {ensure(v,_,True{}) == out : S.Value}
      {==}

def enough(+stamps: Rows(), +clock: Nat, +i: Nat, +sign: {Z.high(63n,i) == False{} : Bool}, allowed: K.Facts(stamps,i)) ->
  {grow(S.Good{L.record(False{},stamps,clock)},i) ==
   S.Good{L.record(False{},T.extended(E.zero(),stamps,i),clock)} : S.Value}:
  (long,limits) = allowed
  (safe,low) = limits
  +v : S.Value = S.Good{L.record(False{},stamps,clock)}
  +out : S.Value = S.Good{L.record(False{},T.extended(E.zero(),stamps,i),clock)}
  +n = S.rows(stamps)
  +need = Cmp.is_le(Z.compare(n,i))
  +next = L.next(i)
  +same = E.successor(63n,i,sign)
  +request = S.fit_rows(stamps,1n+i,E.zero())
  %Equal.sym(S.Value,K.next(S.word(i)),S.word(next),increment(i,safe)) :
    {ensure(v,S.apply(~S.fit,S.table(stamps),S.apply(~S.pair,_,R.cons(S.word(0n),R.empty()))),need) == out : S.Value}
  %Equal.sym(Nat,next,1n+i,same) : {ensure(v,S.fit_rows(stamps,_,E.zero()),need) == out : S.Value}
  %Equal.sym(Bool,Z.high(63n,n),False{},long) : {ensure(v,request,Cmp.is_le(Z.order(_,Z.high(63n,i),n,i))) == out : S.Value}
  %Equal.sym(Bool,Z.high(63n,i),False{},sign) : {ensure(v,request,Cmp.is_le(Z.order(False{},_,n,i))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_le(n,i),Bool.not(Nat.is_lt(i,n)),E.reversed(n,i)) : {ensure(v,request,_) == out : S.Value}
  resized(stamps,clock,i,Nat.is_lt(i,n),{==},%same : {Z.high(32n,_) == False{} : Bool} low)

def stored(+xs: Rows(), +clock: Nat, +i: Nat, here: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  {store(S.Good{L.record(False{},xs,clock)},i) ==
   S.Good{L.record(False{},S.replaced(xs,i,0n,clock),clock)} : S.Value}:
  +v : S.Value = S.Good{L.record(False{},xs,clock)}
  +ys = S.replaced(xs,i,0n,clock)
  %Equal.sym(S.Value,S.set_row(xs,i,0n,clock),S.table(ys),Links.allowed(xs,i,0n,clock,here)) :
    {again(S.update(_,v,253n)) == S.Good{L.record(False{},ys,clock)} : S.Value}
  {==}

def changed(+xs: Rows(), +clock: Nat, +i: Nat, sign: {Z.high(63n,i) == False{} : Bool},
            safe: {K.safe(clock) == True{} : Bool}, allowed: K.Facts(xs,i)) ->
  {bump(S.Good{L.record(False{},xs,clock)},i) == S.Good{L.changed(xs,clock,i)} : S.Value}:
  +plus = L.next(clock)
  +ys = T.extended(E.zero(),xs,i)
  +old : S.Value = S.Good{L.record(False{},xs,clock)}
  +new : S.Value = S.Good{L.record(False{},xs,plus)}
  +grown : S.Value = S.Good{L.record(False{},ys,plus)}
  +out : S.Value = S.Good{L.changed(xs,clock,i)}
  %Equal.sym(S.Value,K.next(S.word(clock)),S.word(plus),increment(clock,safe)) :
    {S.chain(S.update(_,old,254n),+w => finish(w,i)) == out : S.Value}
  %Equal.sym(S.Value,grow(new,i),grown,enough(xs,plus,i,sign,allowed)) :
    {S.chain(_,+w => store(w,i)) == out : S.Value}
  stored(ys,plus,i,T.bounded(E.zero(),xs,i))

def limits(xs: Rows(), clock: Nat, +i: Nat) -> S.Value:
  S.choose(S.bit(K.safe(clock)),S.choose(S.bit(K.safe(i)),K.pass(xs,S.word(i)),S.bit(False{})),S.bit(False{}))

def permitted(+xs: Rows(), +clock: Nat, +i: Nat, sign: {Z.high(63n,i) == False{} : Bool},
              parts: {K.safe(clock) == True{} : Bool} &
                {S.choose(S.bit(K.safe(i)),K.pass(xs,S.word(i)),S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {bump(S.Good{L.record(False{},xs,clock)},i) == S.Good{L.changed(xs,clock,i)} : S.Value}:
  (safe,rest) = parts
  +allowed = K.pass(xs,S.word(i))
  bounds = Pair.snd({K.safe(i) == True{} : Bool},{allowed == S.bit(True{}) : S.Value},K.split(K.safe(i),allowed,rest))
  changed(xs,clock,i,sign,safe,K.facts(xs,i,bounds))

# Negative cells and discovery skip the increment, the resize and the store.
def enabled(+xs: Rows(), +clock: Nat, +i: Nat, test: Bool,
            same: {Cmp.is_ge(Z.compare(i,0n)) == test : Bool},
            ok: {S.choose(S.bit(test),limits(xs,clock,i),S.bit(True{})) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(test),bump(S.Good{L.record(False{},xs,clock)},i),S.Good{L.record(False{},xs,clock)}) ==
   S.Good{Bool.pick(S.Atom,test,L.changed(xs,clock,i),L.record(False{},xs,clock))} : S.Value}:
  match test:
    case False{}: {==}
    case True{}:
      +test_cell = S.choose(S.bit(K.safe(i)),K.pass(xs,S.word(i)),S.bit(False{}))
      permitted(xs,clock,i,K.positive(Z.high(63n,i),i,same),K.split(K.safe(clock),test_cell,ok))

def success(discovery: Bool, +xs: Rows(), +clock: Nat, +cell: Nat,
            ok: {G.eval(Entry.entry(),C.inputs(discovery,xs,clock,cell),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {M.run(discovery,xs,clock,cell) == S.Good{L.final(discovery,xs,clock,S.bits64(cell))} : S.Value}:
  match discovery:
    case True{}: {==}
    case False{}:
      +i = S.bits64(cell)
      enabled(xs,clock,i,Cmp.is_ge(Z.compare(i,0n)),{==},ok)

def L.bumped(discovery,xs,clock,cell,ok):
  success(discovery,xs,clock,cell,ok)

def Safety.total(discovery,xs,clock,cell,ok):
  +discovery = discovery
  +xs = xs
  +clock = clock
  +cell = cell
  (L.final(discovery,xs,clock,S.bits64(cell)),L.bumped(discovery,xs,clock,cell,ok))

def Safety.satisfiable():
  (False{},([],(0n,(0n,{==}))))
