import Base
import ./Semantics.bend as S
import ./Token.bend as Tk
import ./RowSlot.bend as R
import ./FactRow.bend as Q

# Facts about the probe of the fact collector. Each condition is a test
# that a reader can evaluate for a given table.

# A slot in use that belongs to another symbol. The probe goes on from it.
def taken(+t: Q.Facts, +k: Q.Sought, +i: Nat) -> Bool:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      Bool.and(Nat.is_lt(i,S.rows(zs)),Bool.and(Q.used(Q.entry(zs,i)),
        Bool.and(Nat.is_lt(Q.link(zs,i),S.rows(ys)),Bool.not(Nat.is_eq(S.cell(S.row_at(ys,Q.link(zs,i)),0n),a)))))

# The first j slots from slot i belong to other symbols.
def passes(j: Nat, +t: Q.Facts, +k: Q.Sought, +mask: Nat, +i: Nat) -> Bool:
  match j:
    case 0n: True{}
    case 1n+j: Bool.and(taken(t,k,i),Bool.and(S.safe(S.Plus{},63n,i,1n),passes(j,t,k,mask,Q.next(i,mask))))

# The slot that the probe reaches after j steps.
def site(j: Nat, +mask: Nat, +i: Nat) -> Nat:
  match j:
    case 0n: i
    case 1n+j: site(j,mask,Q.next(i,mask))

def slot(+t: Q.Facts, +k: Q.Sought, +j: Nat) -> Nat:
  +m = Q.last(Q.slots(t))
  site(j,m,Q.home(Q.key(k),m))

# There are slots, and the probe passes j of them and reaches slot(t,k,j).
def reaches(+t: Q.Facts, +k: Q.Sought, +j: Nat) -> Bool:
  +m = Q.last(Q.slots(t))
  Bool.and(Bool.not(Nat.is_eq(Q.slots(t),0n)),Bool.and(S.safe(S.Minus{},63n,Q.slots(t),1n),
    Bool.and(Nat.is_lt(j,1n+Q.slots(t)),Bool.and(passes(j,t,k,m,Q.home(Q.key(k),m)),Nat.is_lt(slot(t,k,j),Q.slots(t))))))

def free(+t: Q.Facts, +i: Nat) -> Bool:
  Bool.not(Q.used(Q.entry(Q.table(t),i)))

# The entry of slot i belongs to the symbol.
def owned(+t: Q.Facts, +k: Q.Sought, +i: Nat) -> Bool:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      Bool.and(Q.used(Q.entry(zs,i)),Bool.and(Nat.is_lt(Q.link(zs,i),S.rows(ys)),Nat.is_eq(S.cell(S.row_at(ys,Q.link(zs,i)),0n),a)))

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def clash(-A: Type, no: Yes(False{})) -> A:
  Empty.absurd(A,Tk.yes(S.bit(False{}),%no : {S.bit(False{}) == S.bit(_) : S.Value} {==}))

def first(+a: Bool, -b: Bool, ok: Yes(Bool.and(a,b))) -> Yes(a):
  match a:
    case True{}: {==}
    case False{}: ok

def second(+a: Bool, +b: Bool, ok: Yes(Bool.and(a,b))) -> Yes(b):
  match a:
    case True{}: ok
    case False{}: clash(Yes(b),ok)

# The tests of one visit, for a slot of another symbol, a free slot and a
# slot of the symbol itself.
def onward(+inside: Bool, +used: Bool, +low: Bool, +same: Bool, -hit: S.Value, -more: S.Value, -stop: S.Value,
           ok: Yes(Bool.and(inside,Bool.and(used,Bool.and(low,Bool.not(same)))))) ->
  {S.within(inside,S.choose(S.bit(used),S.within(low,S.choose(S.bit(same),hit,more)),stop)) == more : S.Value}:
  match inside used low same:
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}: clash({hit == more : S.Value},ok)
    case True{} True{} False{} _: clash({S.Fault{} == more : S.Value},ok)
    case True{} False{} _ _: clash({stop == more : S.Value},ok)
    case False{} _ _ _: clash({S.Fault{} == more : S.Value},ok)

def opened(+inside: Bool, +used: Bool, -go: S.Value, -stop: S.Value, ok: Yes(inside), clear: Yes(Bool.not(used))) ->
  {S.within(inside,S.choose(S.bit(used),go,stop)) == stop : S.Value}:
  match inside used:
    case True{} False{}: {==}
    case True{} True{}: clash({go == stop : S.Value},clear)
    case False{} _: clash({S.Fault{} == stop : S.Value},ok)

def matched(+inside: Bool, +used: Bool, +low: Bool, +same: Bool, -hit: S.Value, -more: S.Value, -stop: S.Value,
            ok: Yes(inside), mine: Yes(Bool.and(used,Bool.and(low,same)))) ->
  {S.within(inside,S.choose(S.bit(used),S.within(low,S.choose(S.bit(same),hit,more)),stop)) == hit : S.Value}:
  match inside used low same:
    case True{} True{} True{} True{}: {==}
    case True{} True{} True{} False{}: clash({more == hit : S.Value},mine)
    case True{} True{} False{} _: clash({S.Fault{} == hit : S.Value},mine)
    case True{} False{} _ _: clash({stop == hit : S.Value},mine)
    case False{} _ _ _: clash({S.Fault{} == hit : S.Value},ok)

def skipped(+t: Q.Facts, +k: Q.Sought, +i: Nat, -more: S.Value, ok: Yes(taken(t,k,i))) ->
  {Q.visit(t,k,k,i,S.Exact{},more) == more : S.Value}:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      onward(Nat.is_lt(i,S.rows(zs)),Q.used(Q.entry(zs,i)),Nat.is_lt(Q.link(zs,i),S.rows(ys)),Nat.is_eq(S.cell(S.row_at(ys,Q.link(zs,i)),0n),a),
        Q.hit(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d},i,S.Exact{}),more,Q.insert(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d},i,S.Exact{}),ok)

def empty(+t: Q.Facts, +k: Q.Sought, +i: Nat, -more: S.Value, ok: Yes(Nat.is_lt(i,Q.slots(t))), clear: Yes(free(t,i))) ->
  {Q.visit(t,k,k,i,S.Exact{},more) == Q.insert(t,k,i,S.Exact{}) : S.Value}:
  match t:
    case Q.Facts{+xs,+ys,+zs,+n,+o}:
      opened(Nat.is_lt(i,S.rows(zs)),Q.used(Q.entry(zs,i)),Q.checked(Q.Facts{xs,ys,zs,n,o},k,i,S.Exact{},more),Q.insert(Q.Facts{xs,ys,zs,n,o},k,i,S.Exact{}),ok,clear)

def mine(+t: Q.Facts, +k: Q.Sought, +i: Nat, -more: S.Value, ok: Yes(Nat.is_lt(i,Q.slots(t))), own: Yes(owned(t,k,i))) ->
  {Q.visit(t,k,k,i,S.Exact{},more) == Q.hit(t,k,i,S.Exact{}) : S.Value}:
  match t k:
    case Q.Facts{+xs,+ys,+zs,+n,+o} Q.Sought{+a,+f,+d}:
      matched(Nat.is_lt(i,S.rows(zs)),Q.used(Q.entry(zs,i)),Nat.is_lt(Q.link(zs,i),S.rows(ys)),Nat.is_eq(S.cell(S.row_at(ys,Q.link(zs,i)),0n),a),
        Q.hit(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d},i,S.Exact{}),more,Q.insert(Q.Facts{xs,ys,zs,n,o},Q.Sought{a,f,d},i,S.Exact{}),ok,own)

def stepped(+ok: Bool, +s: Nat, +mask: Nat, -rest: S.Value, safe: Yes(ok)) ->
  {S.seq(S.binary(S.BitAnd{64n},S.Exact{},S.checked(ok,s),S.word(mask)),rest) == rest : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: clash({S.Fault{} == rest : S.Value},safe)

# The probe passes the slots of other symbols and stops at the slot where
# a visit has the same result whatever follows.
def probing(+n: Nat, +j: Nat, +t: Q.Facts, +k: Q.Sought, +mask: Nat, +i: Nat, -out: S.Value,
            enough: Yes(Nat.is_lt(j,n)), +ok: Yes(passes(j,t,k,mask,i)),
            stop: @+more:S.Value -> {Q.visit(t,k,k,site(j,mask,i),S.Exact{},more) == out : S.Value}) ->
  {Q.find(n,t,k,k,mask,i,S.Exact{}) == out : S.Value}:
  match n j:
    case 0n 0n: clash({S.Fault{} == out : S.Value},enough)
    case 0n 1n+_: clash({S.Fault{} == out : S.Value},enough)
    case 1n+n 0n: stop(S.seq(Q.step(i,mask,S.Exact{}),Q.find(n,t,k,k,mask,Q.next(i,mask),S.Exact{})))
    case 1n+ +n 1n+ +j:
      +here = first(taken(t,k,i),Bool.and(S.safe(S.Plus{},63n,i,1n),passes(j,t,k,mask,Q.next(i,mask))),ok)
      +rest = second(taken(t,k,i),Bool.and(S.safe(S.Plus{},63n,i,1n),passes(j,t,k,mask,Q.next(i,mask))),ok)
      +safe = first(S.safe(S.Plus{},63n,i,1n),passes(j,t,k,mask,Q.next(i,mask)),rest)
      +more = second(S.safe(S.Plus{},63n,i,1n),passes(j,t,k,mask,Q.next(i,mask)),rest)
      +tail = Q.find(n,t,k,k,mask,Q.next(i,mask),S.Exact{})
      +next = S.seq(Q.step(i,mask,S.Exact{}),tail)
      Equal.trans(S.Value,Q.visit(t,k,k,i,S.Exact{},next),next,out,skipped(t,k,i,next,here),
        Equal.trans(S.Value,next,tail,out,stepped(S.safe(S.Plus{},63n,i,1n),S.sum(64n,i,1n),mask,tail,safe),
          probing(n,j,t,k,mask,Q.next(i,mask),out,enough,more,stop)))

def begun(+zero: Bool, +ok: Bool, +s: Nat, -low: S.Value, -found: S.Value, some: Yes(Bool.not(zero)), safe: Yes(ok)) ->
  {S.choose(S.bit(zero),low,S.seq(S.checked(ok,s),found)) == found : S.Value}:
  match zero ok:
    case False{} True{}: {==}
    case False{} False{}: clash({S.Fault{} == found : S.Value},safe)
    case True{} _: clash({low == found : S.Value},some)

# The slot that the probe reaches is inside the table.
def within(+t: Q.Facts, +k: Q.Sought, +j: Nat, ok: Yes(reaches(t,k,j))) -> Yes(Nat.is_lt(slot(t,k,j),Q.slots(t))):
  +m = Q.last(Q.slots(t))
  +inside = Nat.is_lt(slot(t,k,j),Q.slots(t))
  +way = passes(j,t,k,m,Q.home(Q.key(k),m))
  +short = Nat.is_lt(j,1n+Q.slots(t))
  +fits = S.safe(S.Minus{},63n,Q.slots(t),1n)
  second(way,inside,second(short,Bool.and(way,inside),second(fits,Bool.and(short,Bool.and(way,inside)),
    second(Bool.not(Nat.is_eq(Q.slots(t),0n)),Bool.and(fits,Bool.and(short,Bool.and(way,inside))),ok))))

def arrived(+t: Q.Facts, +k: Q.Sought, +j: Nat, -out: S.Value, +ok: Yes(reaches(t,k,j)),
            stop: @+more:S.Value -> @inside:Yes(Nat.is_lt(slot(t,k,j),Q.slots(t))) -> {Q.visit(t,k,k,slot(t,k,j),S.Exact{},more) == out : S.Value}) ->
  {Q.result(t,k,S.Exact{}) == out : S.Value}:
  +m = Q.last(Q.slots(t))
  +i = Q.home(Q.key(k),m)
  +inside = Nat.is_lt(slot(t,k,j),Q.slots(t))
  +way = passes(j,t,k,m,i)
  +short = Nat.is_lt(j,1n+Q.slots(t))
  +fits = S.safe(S.Minus{},63n,Q.slots(t),1n)
  +zero = Nat.is_eq(Q.slots(t),0n)
  +some = first(Bool.not(zero),Bool.and(fits,Bool.and(short,Bool.and(way,inside))),ok)
  +a = second(Bool.not(zero),Bool.and(fits,Bool.and(short,Bool.and(way,inside))),ok)
  +safe = first(fits,Bool.and(short,Bool.and(way,inside)),a)
  +b = second(fits,Bool.and(short,Bool.and(way,inside)),a)
  +enough = first(short,Bool.and(way,inside),b)
  +c = second(short,Bool.and(way,inside),b)
  +path = first(way,inside,c)
  +in = second(way,inside,c)
  +find = Q.find(1n+Q.slots(t),t,k,k,m,i,S.Exact{})
  Equal.trans(S.Value,Q.result(t,k,S.Exact{}),find,out,begun(zero,fits,m,Q.direct(t,k,S.Exact{}),find,some,safe),
    probing(1n+Q.slots(t),j,t,k,m,i,out,enough,path,+more => stop(more,in)))

# A free slot takes a new entry.
def inserted(+t: Q.Facts, +k: Q.Sought, +j: Nat, ok: Yes(reaches(t,k,j)), clear: Yes(free(t,slot(t,k,j)))) ->
  {Q.result(t,k,S.Exact{}) == Q.insert(t,k,slot(t,k,j),S.Exact{}) : S.Value}:
  arrived(t,k,j,Q.insert(t,k,slot(t,k,j),S.Exact{}),ok,+more => in => empty(t,k,slot(t,k,j),more,in,clear))

# An entry of the same symbol takes the flags and calls.
def joined(+t: Q.Facts, +k: Q.Sought, +j: Nat, ok: Yes(reaches(t,k,j)), own: Yes(owned(t,k,slot(t,k,j)))) ->
  {Q.result(t,k,S.Exact{}) == Q.hit(t,k,slot(t,k,j),S.Exact{}) : S.Value}:
  arrived(t,k,j,Q.hit(t,k,slot(t,k,j),S.Exact{}),ok,+more => in => mine(t,k,slot(t,k,j),more,in,own))

# The first entry of an empty storage fills row 0 and the free slot.
def started(+b: Bool, +xs: List<&2,List<&2,Nat>>, +y: List<&2,Nat>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +o: Bool, +a: Nat, +f: Nat, +d: Nat, +i: Nat,
            ok: Yes(b)) ->
  {S.within(b,Q.record(Q.Facts{xs,R.filled([a,f,d],y,0n) <> ys,S.replaced(zs,i,0n,0n),1n,o})) ==
   Q.record(Q.Facts{xs,R.filled([a,f,d],y,0n) <> ys,S.replaced(zs,i,0n,0n),1n,o}) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: clash({S.Fault{} == Q.record(Q.Facts{xs,R.filled([a,f,d],y,0n) <> ys,S.replaced(zs,i,0n,0n),1n,o}) : S.Value},ok)
