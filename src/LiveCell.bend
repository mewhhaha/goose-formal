import Base
import ./Bits.bend as B
import ./ListLinks.bend as L
import ./PairWrites.bend as P
import ./Semantics.bend as S
import ./Token.bend as T

# One record owns a word table, its summary, a table of cells and a clock.
# Column 2 of a cell repeats the bit that the word table keeps for it.
def rest(cs: List<&2,List<&2,Nat>>, clock: Nat) -> S.Atom:
  S.Field{2n,S.Table{cs},S.Field{3n,S.Word{clock},S.EmptyRecord{}}}

def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, cs: List<&2,List<&2,Nat>>, clock: Nat) -> S.Atom:
  P.owner(xs,ys,rest(cs,clock))

def byte(live: Bool) -> Nat:
  Bool.pick(Nat,live,1n,0n)

def flag(cs: List<&2,List<&2,Nat>>, k: Nat) -> Nat:
  S.cell(S.row_at(cs,k),2n)

def marked(+cs: List<&2,List<&2,Nat>>, +k: Nat, live: Bool) -> List<&2,List<&2,Nat>>:
  S.replaced(cs,k,2n,byte(live))

# Both branches start from the record that already holds the new flag.
def writing(live: Bool, +r: S.Value, +i: Nat, +j: Nat, +x: Nat, +y: Nat) -> S.Value:
  S.choose(S.bit(live),
    S.chain(S.update(P.edit(P.Mark{},S.member(r,0n),i,x),r,0n),
      +r => S.update(P.edit(P.Mark{},S.member(r,1n),j,y),r,1n)),
    S.chain(S.update(P.edit(P.Clear{},S.member(r,0n),i,x),r,0n),
      +r => S.choose(P.zero(S.member(r,0n),i),S.update(P.edit(P.Clear{},S.member(r,1n),j,y),r,1n),r)))

def equal(old: S.Value, live: Bool) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.binary(S.Ne{},S.Exact{},old,S.word(0n)),S.bit(live))

def read(+cs: List<&2,List<&2,Nat>>, +k: Nat) -> S.Value:
  S.apply(~S.column,S.table(cs),S.apply(~S.pair,S.word(k),S.word(2n)))

# next is the advanced clock, which can still be a fault.
def setting(next: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +clock: Nat,
            +k: Nat, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +live: Bool) -> S.Value:
  +old : S.Value = S.Good{record(xs,ys,cs,clock)}
  +r = S.update(next,old,3n)
  S.choose(equal(read(cs,k),live),old,
    S.seq(r,S.chain(S.update(S.apply(~S.revise,S.member(r,2n),S.apply(~S.pair,S.word(k),S.apply(~S.pair,S.word(2n),
      S.choose(S.bit(live),S.word(1n),S.word(0n))))),r,2n),+r => writing(live,r,i,j,x,y))))

def written(live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom) -> S.Value:
  match live:
    case True{}: P.marking(xs,ys,i,j,x,y,rest)
    case False{}: P.erasing(xs,ys,i,j,x,y,rest)

def differs(a: Bool, +live: Bool) -> Bool:
  Bool.pick(Bool,a,Bool.not(live),live)

def turn(+a: Bool, +live: Bool, +new: S.Value, +old: S.Value) ->
  {S.choose(S.bit(differs(a,live)),new,old) == S.choose(S.binary(S.Eq{},S.Exact{},S.bit(a),S.bit(live)),old,new) : S.Value}:
  match a live:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def stored(+cs: List<&2,List<&2,Nat>>, +k: Nat, +live: Bool) ->
  {S.within(Nat.is_lt(k,S.rows(cs)),S.table(marked(cs,k,live))) ==
   S.apply(~S.revise,S.table(cs),S.apply(~S.pair,S.word(k),S.apply(~S.pair,S.word(2n),
     S.choose(S.bit(live),S.word(1n),S.word(0n))))) : S.Value}:
  match live:
    case True{}: Equal.sym(S.Value,S.set_row(cs,k,2n,1n),S.within(Nat.is_lt(k,S.rows(cs)),S.table(marked(cs,k,True{}))),L.edit(cs,k,2n,1n))
    case False{}: Equal.sym(S.Value,S.set_row(cs,k,2n,0n),S.within(Nat.is_lt(k,S.rows(cs)),S.table(marked(cs,k,False{}))),L.edit(cs,k,2n,0n))

def enter(+ok: Bool, +old: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +ds: List<&2,List<&2,Nat>>,
          +clock: Nat, +next: Nat, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +live: Bool) ->
  {S.within(ok,S.choose(S.bit(differs(Bool.not(Nat.is_eq(old,0n)),live)),
     S.within(ok,written(live,xs,ys,i,j,x,y,rest(ds,next))),S.Good{record(xs,ys,cs,clock)})) ==
   S.choose(equal(S.within(ok,S.word(old)),live),S.Good{record(xs,ys,cs,clock)},
     S.chain(S.update(S.within(ok,S.table(ds)),S.Good{record(xs,ys,cs,next)},2n),+r => writing(live,r,i,j,x,y))) : S.Value}:
  match ok live:
    case False{} live: {==}
    case True{} True{}:
      turn(Bool.not(Nat.is_eq(old,0n)),True{},P.marking(xs,ys,i,j,x,y,rest(ds,next)),S.Good{record(xs,ys,cs,clock)})
    case True{} False{}:
      turn(Bool.not(Nat.is_eq(old,0n)),False{},P.erasing(xs,ys,i,j,x,y,rest(ds,next)),S.Good{record(xs,ys,cs,clock)})

def set(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +clock: Nat, +next: Nat,
        +k: Nat, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +live: Bool) ->
  {S.within(Nat.is_lt(k,S.rows(cs)),S.choose(S.bit(differs(Bool.not(Nat.is_eq(flag(cs,k),0n)),live)),
     S.within(Nat.is_lt(k,S.rows(cs)),written(live,xs,ys,i,j,x,y,rest(marked(cs,k,live),next))),S.Good{record(xs,ys,cs,clock)})) ==
   setting(S.word(next),xs,ys,cs,clock,k,i,j,x,y,live) : S.Value}:
  +ok = Nat.is_lt(k,S.rows(cs))
  +old : S.Value = S.Good{record(xs,ys,cs,clock)}
  %stored(cs,k,live) :
    {S.within(ok,S.choose(S.bit(differs(Bool.not(Nat.is_eq(flag(cs,k),0n)),live)),
       S.within(ok,written(live,xs,ys,i,j,x,y,rest(marked(cs,k,live),next))),old)) ==
     S.choose(equal(read(cs,k),live),old,
       S.chain(S.update(_,S.Good{record(xs,ys,cs,next)},2n),+r => writing(live,r,i,j,x,y))) : S.Value}
  enter(ok,flag(cs,k),xs,ys,cs,marked(cs,k,live),clock,next,i,j,x,y,live)

# The code checks the row twice, once for the read and once for the store.
def compiled(+new: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +clock: Nat, +next: Nat,
             +k: Nat, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +live: Bool,
             same: {new == written(live,xs,ys,i,j,x,y,rest(marked(cs,k,live),next)) : S.Value}) ->
  {P.guard(Nat.cmp(k,S.rows(cs)),S.choose(S.bit(differs(Bool.not(Nat.is_eq(flag(cs,k),0n)),live)),
     S.choose(S.bit(Nat.is_lt(k,S.rows(cs))),new,S.Fault{}),S.Good{record(xs,ys,cs,clock)})) ==
   setting(S.word(next),xs,ys,cs,clock,k,i,j,x,y,live) : S.Value}:
  +ok = Nat.is_lt(k,S.rows(cs))
  +old : S.Value = S.Good{record(xs,ys,cs,clock)}
  +test = S.bit(differs(Bool.not(Nat.is_eq(flag(cs,k),0n)),live))
  +whole = P.guard(Nat.cmp(k,S.rows(cs)),S.choose(test,S.choose(S.bit(ok),new,S.Fault{}),old))
  %set(xs,ys,cs,clock,next,k,i,j,x,y,live) : {whole == _ : S.Value}
  %same : {whole == S.within(ok,S.choose(test,S.within(ok,_),old)) : S.Value}
  %P.reread(ok,new) : {whole == S.within(ok,S.choose(test,_,old)) : S.Value}
  P.gate(Nat.cmp(k,S.rows(cs)),S.choose(test,S.choose(S.bit(ok),new,S.Fault{}),old))

# The two compiled bodies, one for each requested value.
def turned_on(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
              +clock: Nat, +k: Nat, +i: Nat, +j: Nat, +x: Nat, +y: Nat) -> S.Value:
  P.guard(Nat.cmp(i,S.rows(xs)),P.guard(Nat.cmp(j,S.rows(ys)),
    S.Good{P.owner(P.edited(P.Mark{},xs,i,x),P.edited(P.Mark{},ys,j,y),rest(marked(cs,k,True{}),S.sum(64n,clock,1n)))}))

def turned_off(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
               +clock: Nat, +k: Nat, +i: Nat, +j: Nat, +x: Nat, +y: Nat) -> S.Value:
  +zs = P.edited(P.Clear{},xs,i,x)
  +rest = rest(marked(cs,k,False{}),S.sum(64n,clock,1n))
  P.guard(Nat.cmp(i,S.rows(xs)),S.choose(S.bit(Nat.is_lt(i,S.rows(zs))),
    S.choose(S.bit(Bool.not(Nat.is_eq(P.cell(zs,i),0n))),S.Good{P.owner(zs,ys,rest)},
      P.guard(Nat.cmp(j,S.rows(ys)),S.Good{P.owner(zs,P.edited(P.Clear{},ys,j,y),rest)})),S.Fault{}))

def on(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
       +clock: Nat, +k: Nat, +i: Nat, +x: Nat, +y: Nat) ->
  {P.guard(Nat.cmp(k,S.rows(cs)),S.choose(S.bit(differs(Bool.not(Nat.is_eq(flag(cs,k),0n)),True{})),
     S.choose(S.bit(Nat.is_lt(k,S.rows(cs))),turned_on(xs,ys,cs,clock,k,i,P.group(i),x,y),S.Fault{}),S.Good{record(xs,ys,cs,clock)})) ==
   setting(S.word(S.sum(64n,clock,1n)),xs,ys,cs,clock,k,i,P.group(i),x,y,True{}) : S.Value}:
  +j = P.group(i)
  +next = S.sum(64n,clock,1n)
  compiled(turned_on(xs,ys,cs,clock,k,i,j,x,y),xs,ys,cs,clock,next,k,i,j,x,y,True{},
    P.mark_machine(xs,ys,i,j,x,y,rest(marked(cs,k,True{}),next)))

def off(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
        +clock: Nat, +k: Nat, +i: Nat, +x: Nat, +y: Nat) ->
  {P.guard(Nat.cmp(k,S.rows(cs)),S.choose(S.bit(differs(Bool.not(Nat.is_eq(flag(cs,k),0n)),False{})),
     S.choose(S.bit(Nat.is_lt(k,S.rows(cs))),turned_off(xs,ys,cs,clock,k,i,P.group(i),x,y),S.Fault{}),S.Good{record(xs,ys,cs,clock)})) ==
   setting(S.word(S.sum(64n,clock,1n)),xs,ys,cs,clock,k,i,P.group(i),x,y,False{}) : S.Value}:
  +j = P.group(i)
  +next = S.sum(64n,clock,1n)
  compiled(turned_off(xs,ys,cs,clock,k,i,j,x,y),xs,ys,cs,clock,next,k,i,j,x,y,False{},
    P.clear_machine(xs,ys,i,j,x,y,rest(marked(cs,k,False{}),next)))

# The final record. Setting a flag to its old value changes nothing.
def after(live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +rest: S.Atom) -> S.Atom:
  match live:
    case True{}: P.owner(P.edited(P.Mark{},xs,i,x),P.edited(P.Mark{},ys,j,y),rest)
    case False{}: P.owner(P.edited(P.Clear{},xs,i,x),P.summary(P.edited(P.Clear{},xs,i,x),ys,i,j,y),rest)

def outcome(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +clock: Nat,
            +k: Nat, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +live: Bool) -> S.Atom:
  Bool.pick(S.Atom,differs(Bool.not(Nat.is_eq(flag(cs,k),0n)),live),
    after(live,xs,ys,i,j,x,y,rest(marked(cs,k,live),S.sum(64n,clock,1n))),record(xs,ys,cs,clock))

def pick(+c: Bool, a: S.Atom, b: S.Atom) -> {S.choose(S.bit(c),S.Good{a},S.Good{b}) == S.Good{Bool.pick(S.Atom,c,a,b)} : S.Value}:
  match c:
    case True{}: {==}
    case False{}: {==}

def finished(+live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +x: Nat, +y: Nat,
             inside: P.Inside(xs,i) & P.Inside(ys,j), +rest: S.Atom) ->
  {written(live,xs,ys,i,j,x,y,rest) == S.Good{after(live,xs,ys,i,j,x,y,rest)} : S.Value}:
  match live:
    case True{}: P.mark_result(xs,ys,i,j,x,y,inside,rest)
    case False{}: P.clear_result(xs,ys,i,j,x,y,inside,rest)

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +clock: Nat,
           +k: Nat, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +live: Bool,
           inside: P.Inside(cs,k) & (P.Inside(xs,i) & P.Inside(ys,j))) ->
  {setting(S.word(S.sum(64n,clock,1n)),xs,ys,cs,clock,k,i,j,x,y,live) == S.Good{outcome(xs,ys,cs,clock,k,i,j,x,y,live)} : S.Value}:
  (h,others) = inside
  +next = S.sum(64n,clock,1n)
  +ds = marked(cs,k,live)
  +test = differs(Bool.not(Nat.is_eq(flag(cs,k),0n)),live)
  +old : S.Value = S.Good{record(xs,ys,cs,clock)}
  +out : S.Value = S.Good{outcome(xs,ys,cs,clock,k,i,j,x,y,live)}
  %set(xs,ys,cs,clock,next,k,i,j,x,y,live) : {_ == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(k,S.rows(cs)),True{},h) :
    {S.within(_,S.choose(S.bit(test),S.within(_,written(live,xs,ys,i,j,x,y,rest(ds,next))),old)) == out : S.Value}
  %Equal.sym(S.Value,written(live,xs,ys,i,j,x,y,rest(ds,next)),S.Good{after(live,xs,ys,i,j,x,y,rest(ds,next))},
     finished(live,xs,ys,i,j,x,y,others,rest(ds,next))) : {S.choose(S.bit(test),_,old) == out : S.Value}
  pick(test,after(live,xs,ys,i,j,x,y,rest(ds,next)),record(xs,ys,cs,clock))

# The model checks the signed sum. The entry condition admits it.
def advanced(+b: Bool, +n: Nat, ok: {b == True{} : Bool}) -> {S.checked(b,n) == S.word(n) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: Empty.absurd({S.checked(False{},n) == S.word(n) : S.Value},T.yes(S.bit(False{}),
      Equal.cong(Bool,S.Value,z => S.bit(z),False{},True{},ok)))

# The mask of one index within its 64-bit word.
def mask(k: Nat) -> Nat:
  B.low(64n,B.shift(B.low(6n,B.masked(64n,k,63n)),1n))
