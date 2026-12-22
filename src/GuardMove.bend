import Base
import ./BINDINGS.bend as N
import ./Bits.bend as B
import ./GuardRule.bend as R
import ./LinkedGuard.bend as L
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D

def state(j: Nat,a: Bool,b: Bool,ok: Bool) -> S.Value:
  S.Good{S.Pair{S.Word{j},S.Pair{S.Bit{a},S.Pair{S.Bit{b},S.Bit{ok}}}}}

def pack(go: Bool,j: S.Value,a: Bool,b: Bool,ok: Bool) -> S.Value:
  S.apply(~S.pair,S.bit(go),S.apply(~S.pair,j,S.apply(~S.pair,S.bit(a),S.apply(~S.pair,S.bit(b),S.bit(ok)))))

def reply(next: Nat,a: Bool,b: Bool,op: R.Action) -> S.Value:
  match op:
    case R.Faulted{}: S.Fault{}
    case R.Break{}: pack(False{},S.word(next),a,b,False{})
    case R.Advance{x,y}: pack(True{},S.word(next),x,y,True{})

def both(x: S.Value,y: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},x,y)

def either(x: S.Value,y: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},x,y)

def four(+a: Bool,+b: Bool,+c: Bool,+d: Bool) ->
  {both(both(both(S.bit(a),S.bit(b)),S.bit(c)),S.bit(d)) == S.bit(Bool.and(Bool.and(Bool.and(a,b),c),d)) : S.Value}:
  match a b c:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def five(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool) ->
  {both(both(both(both(S.bit(a),S.bit(b)),S.bit(c)),S.bit(d)),S.bit(e)) ==
   S.bit(Bool.and(Bool.and(Bool.and(Bool.and(a,b),c),d),e)) : S.Value}:
  match a b c d:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} False{} _: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}: {==}

def invalid(+a: Bool,+b: Bool,+c: Bool) ->
  {either(both(S.bit(a),S.bit(b)),S.bit(c)) == S.bit(Bool.or(Bool.and(a,b),c)) : S.Value}:
  match a b:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def eq(v: S.Value,x: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},v,S.word(x))

def ne(v: S.Value,x: Nat) -> S.Value:
  S.binary(S.Ne{},S.Exact{},v,S.word(x))

def ref(k: S.Value,e: S.Value,len: S.Value,pool: S.Value,flags: S.Value,i: Nat) -> S.Value:
  both(both(both(both(eq(k,7n),eq(e,i)),S.binary(S.SignedGt{},S.Exact{},len,S.word(0n))),
    S.binary(S.SignedLt{},S.Exact{},pool,S.word(0n))),
    eq(S.binary(S.BitAnd{64n},S.Exact{},flags,S.word(2n)),0n))

def terminal(k: S.Value,mode: S.Value,e: S.Value,next: S.Value) -> S.Value:
  both(both(both(eq(k,5n),eq(mode,1n)),eq(e,6n)),S.binary(S.SignedLt32{},S.Exact{},next,S.word(0n)))

def bad(+k: S.Value,storage: S.Value) -> S.Value:
  either(both(ne(k,3n),ne(k,2n)),ne(storage,0n))

def reference(+t: List<&2,Nat>,+i: Nat) ->
  {ref(S.word(S.cell(t,0n)),S.word(S.cell(t,1n)),S.word(S.cell(t,11n)),S.word(S.cell(t,13n)),S.word(S.cell(t,5n)),i) ==
   S.bit(R.reference(t,i)) : S.Value}:
  +a = Nat.is_eq(S.cell(t,0n),7n)
  +b = Nat.is_eq(S.cell(t,1n),i)
  +c = Cmp.is_gt(Z.compare(S.cell(t,11n),0n))
  +d = Cmp.is_lt(Z.compare(S.cell(t,13n),0n))
  +f = S.cell(t,5n)
  %Equal.sym(Nat,B.masked(64n,f,2n),B.single(1n,f),B.one_hot(1n,62n,f)) :
    {both(both(both(both(S.bit(a),S.bit(b)),S.bit(c)),S.bit(d)),eq(S.word(_),0n)) == S.bit(R.reference(t,i)) : S.Value}
  five(a,b,c,d,Nat.is_eq(B.single(1n,f),0n))

def last(+t: List<&2,Nat>,+next: Nat) ->
  {terminal(S.word(S.cell(t,0n)),S.word(S.cell(t,9n)),S.word(S.cell(t,1n)),S.word(next)) ==
   S.bit(R.terminal(t,S.link(True{},next))) : S.Value}:
  +a = Nat.is_eq(S.cell(t,0n),5n)
  +b = Nat.is_eq(S.cell(t,9n),1n)
  +c = Nat.is_eq(S.cell(t,1n),6n)
  %L.zero(next) : {terminal(S.word(S.cell(t,0n)),S.word(S.cell(t,9n)),S.word(S.cell(t,1n)),S.word(next)) ==
    S.bit(Bool.and(Bool.and(Bool.and(a,b),c),Cmp.is_lt(_))) : S.Value}
  four(a,b,c,Cmp.is_lt(Z.compare32(next,0n)))

def decide(a: S.Value,b: S.Value,c: S.Value,+next: S.Value,+x: Bool,+y: Bool) -> S.Value:
  S.choose(a,pack(True{},next,True{},y,True{}),
    S.choose(b,pack(True{},next,x,True{},True{}),
      S.choose(c,pack(False{},next,x,y,False{}),pack(True{},next,x,y,True{}))))

def chosen(+a: Bool,+b: Bool,+c: Bool,+next: Nat,+x: Bool,+y: Bool) ->
  {decide(S.bit(a),S.bit(b),S.bit(c),S.word(next),x,y) ==
   reply(next,x,y,Bool.pick(R.Action,a,R.Advance{True{},y},
     Bool.pick(R.Action,b,R.Advance{x,True{}},Bool.pick(R.Action,c,R.Break{},R.Advance{x,y})))) : S.Value}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def fields(+k: S.Value,+e: S.Value,storage: S.Value,len: S.Value,pool: S.Value,flags: S.Value,mode: S.Value,
           i: Nat,+next: S.Value,x: Bool,y: Bool) -> S.Value:
  decide(ref(k,e,len,pool,flags,i),terminal(k,mode,e,next),bad(k,storage),next,x,y)

def cell(t: List<&2,Nat>,k: Nat,ok: Bool) -> S.Value:
  S.within(ok,S.word(S.cell(t,k)))

def cells(+t: List<&2,Nat>,+ok: Bool,i: Nat,next: S.Value,x: Bool,y: Bool) -> S.Value:
  fields(cell(t,0n,ok),cell(t,1n,ok),cell(t,10n,ok),cell(t,11n,ok),cell(t,13n,ok),cell(t,5n,ok),cell(t,9n,ok),i,next,x,y)

def classify(+t: List<&2,Nat>,+i: Nat,+next: Nat,+x: Bool,+y: Bool) ->
  {cells(t,True{},i,S.word(next),x,y) == reply(next,x,y,R.choose(t,i,S.link(True{},next),x,y)) : S.Value}:
  +k = S.word(S.cell(t,0n))
  +e = S.word(S.cell(t,1n))
  +a = ref(k,e,S.word(S.cell(t,11n)),S.word(S.cell(t,13n)),S.word(S.cell(t,5n)),i)
  +b = terminal(k,S.word(S.cell(t,9n)),e,S.word(next))
  +c = bad(k,S.word(S.cell(t,10n)))
  +r = S.bit(R.reference(t,i))
  +q = S.bit(R.terminal(t,S.link(True{},next)))
  +goal = reply(next,x,y,R.choose(t,i,S.link(True{},next),x,y))
  %Equal.sym(S.Value,a,r,reference(t,i)) : {decide(_,b,c,S.word(next),x,y) == goal : S.Value}
  %Equal.sym(S.Value,b,q,last(t,next)) : {decide(r,_,c,S.word(next),x,y) == goal : S.Value}
  %Equal.sym(S.Value,c,S.bit(R.invalid(t)),
    invalid(Nat.is_ne(S.cell(t,0n),3n),Nat.is_ne(S.cell(t,0n),2n),Nat.is_ne(S.cell(t,10n),0n))) :
    {decide(r,q,_,S.word(next),x,y) == goal : S.Value}
  chosen(R.reference(t,i),R.terminal(t,S.link(True{},next)),R.invalid(t),next,x,y)

def take(xs: List<&2,List<&2,Nat>>,key: S.Value) -> S.Value:
  S.bind(key,+j => S.second(S.apply(~S.pair,S.apply(~S.index,S.table(xs),j),j)))

def at(+t: List<&2,Nat>,+j: Nat,ok: Bool) -> S.Value:
  S.second(S.apply(~S.pair,S.within(ok,S.Good{S.Row{t}}),S.word(j)))

def read(xs: List<&2,List<&2,Nat>>,j: S.Value,col: Nat) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,j,S.word(col)))

def load(+ys: List<&2,List<&2,Nat>>,i: Nat,next: S.Value,x: Bool,y: Bool,k: S.Value) -> S.Value:
  S.bind(k,+v => fields(read(ys,v,0n),read(ys,v,1n),read(ys,v,10n),read(ys,v,11n),read(ys,v,13n),read(ys,v,5n),read(ys,v,9n),i,next,x,y))

def loaded(+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+next: Nat,+x: Bool,+y: Bool,+ok: Bool,
           same: {Nat.is_lt(k,S.rows(ys)) == ok : Bool}) ->
  {load(ys,i,S.word(next),x,y,at(S.row_at(ys,k),k,ok)) ==
   reply(next,x,y,Bool.pick(R.Action,ok,R.choose(S.row_at(ys,k),i,S.link(True{},next),x,y),R.Faulted{})) : S.Value}:
  match ok:
    case False{}: {==}
    case True{}:
      +t = S.row_at(ys,k)
      %Equal.sym(Bool,Nat.is_lt(k,S.rows(ys)),True{},same) :
        {cells(t,_,i,S.word(next),x,y) == reply(next,x,y,R.choose(t,i,S.link(True{},next),x,y)) : S.Value}
      classify(t,i,next,x,y)

def shifted(+ys: List<&2,List<&2,Nat>>,i: Nat,+next: S.Value,flags: S.Value,key: S.Value,+x: Bool,+y: Bool) -> S.Value:
  S.choose(ne(S.binary(S.BitAnd{64n},S.Exact{},flags,S.power(19n)),0n),pack(True{},next,x,y,True{}),
    load(ys,i,next,x,y,take(ys,S.widen32(key))))

def skipped(+next: Nat,+x: Bool,+y: Bool,+active: Bool,+op: R.Action,+v: S.Value,ok: {v == reply(next,x,y,op) : S.Value}) ->
  {S.choose(S.bit(Bool.not(active)),pack(True{},S.word(next),x,y,True{}),v) ==
   reply(next,x,y,Bool.pick(R.Action,active,op,R.Advance{x,y})) : S.Value}:
  match active:
    case False{}: {==}
    case True{}: ok

def inspect(+ys: List<&2,List<&2,Nat>>,+i: Nat,+row: List<&2,Nat>,+x: Bool,+y: Bool) ->
  {shifted(ys,i,S.word(S.cell(row,6n)),S.word(S.cell(row,1n)),S.word(S.cell(row,10n)),x,y) ==
   reply(S.cell(row,6n),x,y,R.visit(ys,row,i,x,y)) : S.Value}:
  +k = D.wide(row,10n)
  +next = S.cell(row,6n)
  +inside = Nat.is_lt(k,S.rows(ys))
  +t = S.row_at(ys,k)
  +op = Bool.pick(R.Action,inside,R.choose(t,i,S.link(True{},next),x,y),R.Faulted{})
  skipped(next,x,y,D.active(row),op,load(ys,i,S.word(next),x,y,take(ys,S.word(k))),
    loaded(ys,i,k,next,x,y,inside,{==}))

def outer(+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,x: Bool,y: Bool,key: S.Value) -> S.Value:
  S.bind(key,+j => S.bind(read(xs,j,6n),+next => shifted(ys,i,next,read(xs,j,1n),read(xs,j,10n),x,y)))

def columns(ys: List<&2,List<&2,Nat>>,i: Nat,+row: List<&2,Nat>,x: Bool,y: Bool,+ok: Bool) -> S.Value:
  S.bind(cell(row,6n,ok),+next => shifted(ys,i,next,cell(row,1n,ok),cell(row,10n,ok),x,y))

def result(+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,i: Nat,+x: Bool,+y: Bool,ok: Bool) -> S.Value:
  S.within(ok,reply(S.cell(row,6n),x,y,R.visit(ys,row,i,x,y)))

def access(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+x: Bool,+y: Bool,+ok: Bool,
           same: {Nat.is_lt(j,S.rows(xs)) == ok : Bool}) ->
  {outer(xs,ys,i,x,y,at(S.row_at(xs,j),j,ok)) == result(ys,S.row_at(xs,j),i,x,y,ok) : S.Value}:
  match ok:
    case False{}: {==}
    case True{}:
      +row = S.row_at(xs,j)
      %Equal.sym(Bool,Nat.is_lt(j,S.rows(xs)),True{},same) :
        {columns(ys,i,row,x,y,_) == result(ys,row,i,x,y,True{}) : S.Value}
      inspect(ys,i,row,x,y)

def move(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+x: Bool,+y: Bool) ->
  {N.scan_move(S.Good{D.record(xs,ys)},S.word(i),S.word(j),S.bit(x),S.bit(y),S.bit(True{})) ==
   result(ys,S.row_at(xs,S.link(True{},j)),i,x,y,Nat.is_lt(S.link(True{},j),S.rows(xs))) : S.Value}:
  +k = S.link(True{},j)
  access(xs,ys,i,k,x,y,Nat.is_lt(k,S.rows(xs)),{==})
