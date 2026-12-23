import Base
import ./ListLinks.bend as N
import ./MemoRows.bend as M
import ./Semantics.bend as S
import ./Token.bend as T

# A condition marks one row and returns whether it was marked before.
# The chosen branch then writes a second record from the marked table.
def program(xs: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{1n,S.Table{xs},S.EmptyRecord{}}

def body(serial: Nat, live: Nat) -> S.Atom:
  S.Field{0n,S.Word{serial},S.Field{1n,S.Word{live},S.EmptyRecord{}}}

def cell(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat) -> Nat:
  S.cell(S.row_at(xs,i),k)

def result(hit: Bool, +ys: List<&2,List<&2,Nat>>, serial: Nat, live: Nat, i: Nat) -> S.Atom:
  S.Pair{program(ys),Bool.pick(S.Atom,hit,body(serial,1n),body(cell(ys,i,1n),live))}

def answer(xs: List<&2,List<&2,Nat>>, serial: Nat, live: Nat, +i: Nat) -> S.Atom:
  +xs = xs
  +key = cell(xs,i,0n)
  result(Nat.is_eq(cell(xs,key,1n),1n),S.replaced(xs,key,1n,1n),serial,live,i)

def mark(+w: S.Value, set: S.Value, +xs: List<&2,List<&2,Nat>>, +p: S.Policy) -> S.Value:
  S.seq(w,S.chain(S.update(set,S.Good{program(xs)},1n),+v => S.apply(~S.pair,S.binary(S.Eq{},p,w,S.word(1n)),v)))

def choose(+pair: S.Value, +serial: Nat, +live: Nat, +i: Nat) -> S.Value:
  +ps = S.second(pair)
  S.seq(pair,S.seq(ps,S.choose(S.first(pair),S.apply(~S.pair,ps,S.Good{body(serial,1n)}),
    S.bind(S.update(S.apply(~S.column,S.member(ps,1n),S.apply(~S.pair,S.word(i),S.word(1n))),S.Good{body(serial,live)},0n),
      +b => S.apply(~S.pair,ps,b)))))

def read(k: S.Value, xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,k,S.word(1n)))

def write(k: S.Value, +xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.update(S.apply(~S.revise,S.table(xs),S.apply(~S.pair,k,S.apply(~S.pair,S.word(1n),S.word(1n)))),S.Good{program(xs)},1n)

def called(+w: S.Value, set: S.Value, +p: S.Policy) -> S.Value:
  S.seq(w,S.chain(set,+v => S.apply(~S.pair,S.binary(S.Eq{},p,w,S.word(1n)),v)))

def enter(+k: S.Value, +xs: List<&2,List<&2,Nat>>, +serial: Nat, +live: Nat, +i: Nat, +p: S.Policy) -> S.Value:
  choose(S.seq(k,called(read(k,xs),S.seq(k,write(k,xs)),p)),serial,live,i)

# The model names the pair once, and the source shares it.
def named(+pair: S.Value, +serial: Nat, +live: Nat, +i: Nat) -> S.Value:
  S.chain(pair,+v => S.bind(S.second(v),+ps => S.choose(S.first(v),S.apply(~S.pair,ps,S.Good{body(serial,1n)}),
    S.bind(S.update(S.apply(~S.column,S.member(ps,1n),S.apply(~S.pair,S.word(i),S.word(1n))),S.Good{body(serial,live)},0n),
      +b => S.apply(~S.pair,ps,b)))))

def shared(+pair: S.Value, +serial: Nat, +live: Nat, +i: Nat) -> {named(pair,serial,live,i) == choose(pair,serial,live,i) : S.Value}:
  match pair:
    case S.Fault{}: {==}
    case S.Good{v}: {==}

# Every call repeats a bound that the entry condition already gives.
def bounded(+k: S.Value, +test: S.Value, +xs: List<&2,List<&2,Nat>>, +serial: Nat, +live: Nat, +i: Nat) -> S.Value:
  choose(S.seq(k,S.choose(test,called(read(k,xs),S.seq(k,S.choose(test,write(k,xs),S.Fault{})),S.Exact{}),S.Fault{})),serial,live,i)

# A missing link stops before the mark.
def linked(+a: Bool, +key: Nat, +xs: List<&2,List<&2,Nat>>, +serial: Nat, +live: Nat, +i: Nat, +p: S.Policy) ->
  {enter(S.within(a,S.word(key)),xs,serial,live,i,p) ==
   S.within(a,choose(mark(S.within(Nat.is_lt(key,S.rows(xs)),S.word(cell(xs,key,1n))),S.set_row(xs,key,1n,1n),xs,p),serial,live,i)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def picked(+hit: Bool, +d: Bool, +ys: List<&2,List<&2,Nat>>, +serial: Nat, +live: Nat, +i: Nat) ->
  {S.choose(S.bit(hit),S.Good{S.Pair{program(ys),body(serial,1n)}},
     S.bind(S.update(S.within(d,S.word(cell(ys,i,1n))),S.Good{body(serial,live)},0n),+b => S.apply(~S.pair,S.Good{program(ys)},b))) ==
   S.choose(S.bit(hit),S.Good{result(True{},ys,serial,live,i)},S.within(d,S.Good{result(False{},ys,serial,live,i)})) : S.Value}:
  match hit d:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def marked(+c: Bool, +old: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +serial: Nat, +live: Nat, +i: Nat, +p: S.Policy) ->
  {choose(mark(S.within(c,S.word(old)),S.within(c,S.table(ys)),xs,p),serial,live,i) ==
   S.within(c,S.choose(S.bit(Nat.is_eq(old,1n)),S.Good{result(True{},ys,serial,live,i)},
     S.within(Nat.is_lt(i,S.rows(ys)),S.Good{result(False{},ys,serial,live,i)}))) : S.Value}:
  match c p:
    case False{} _: {==}
    case True{} S.Exact{}: picked(Nat.is_eq(old,1n),Nat.is_lt(i,S.rows(ys)),ys,serial,live,i)
    case True{} S.Modulo{m}: picked(Nat.is_eq(old,1n),Nat.is_lt(i,S.rows(ys)),ys,serial,live,i)

# Marking keeps the length, so the later read passes its bound again.
def settled(+a: Bool, +c: Bool, +hit: Bool, +ys: List<&2,List<&2,Nat>>, +serial: Nat, +live: Nat, +i: Nat) ->
  {S.within(a,S.within(c,S.choose(S.bit(hit),S.Good{result(True{},ys,serial,live,i)},S.within(a,S.Good{result(False{},ys,serial,live,i)})))) ==
   S.within(a,S.within(c,S.Good{result(hit,ys,serial,live,i)})) : S.Value}:
  match a c hit:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}

def effect(+xs: List<&2,List<&2,Nat>>, +serial: Nat, +live: Nat, +i: Nat, +p: S.Policy) ->
  {enter(S.within(Nat.is_lt(i,S.rows(xs)),S.word(cell(xs,i,0n))),xs,serial,live,i,p) ==
   S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(cell(xs,i,0n),S.rows(xs)),S.Good{answer(xs,serial,live,i)})) : S.Value}:
  +a = Nat.is_lt(i,S.rows(xs))
  +key = cell(xs,i,0n)
  +c = Nat.is_lt(key,S.rows(xs))
  +old = cell(xs,key,1n)
  +hit = Nat.is_eq(old,1n)
  +ys = S.replaced(xs,key,1n,1n)
  +start = enter(S.within(a,S.word(key)),xs,serial,live,i,p)
  %settled(a,c,hit,ys,serial,live,i) : {start == _ : S.Value}
  %M.length(xs,key,1n,1n) : {start == S.within(a,S.within(c,S.choose(S.bit(hit),S.Good{result(True{},ys,serial,live,i)},
    S.within(Nat.is_lt(i,_),S.Good{result(False{},ys,serial,live,i)})))) : S.Value}
  %marked(c,old,xs,ys,serial,live,i,p) : {start == S.within(a,_) : S.Value}
  %N.edit(xs,key,1n,1n) : {start == S.within(a,choose(mark(S.within(c,S.word(old)),_,xs,p),serial,live,i)) : S.Value}
  linked(a,key,xs,serial,live,i,p)

# The optimized code checks the marked row twice, once for the read and
# once for the write.
def machine(+order: Cmp, +inner: Cmp, +hit: Bool, +again: Cmp, +yes: S.Atom, +no: S.Atom) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),
    S.choose(S.bit(Cmp.is_ge(inner)),S.Fault{},S.choose(S.bit(Cmp.is_lt(inner)),
      S.choose(S.bit(Cmp.is_ge(inner)),S.Fault{},S.choose(S.bit(Cmp.is_lt(inner)),
        S.choose(S.bit(Bool.not(hit)),
          S.choose(S.bit(Cmp.is_ge(again)),S.Fault{},S.choose(S.bit(Cmp.is_lt(again)),S.Good{no},S.Fault{})),
          S.Good{yes}),
        S.Fault{})),S.Fault{})),S.Fault{}))

def checked(+order: Cmp, +inner: Cmp, +hit: Bool, +ys: List<&2,List<&2,Nat>>, +serial: Nat, +live: Nat, +i: Nat) ->
  {machine(order,inner,hit,order,result(True{},ys,serial,live,i),result(False{},ys,serial,live,i)) ==
   S.within(Cmp.is_lt(order),S.within(Cmp.is_lt(inner),S.Good{result(hit,ys,serial,live,i)})) : S.Value}:
  match order inner hit:
    case EQ{} _ _: {==}
    case GT{} _ _: {==}
    case LT{} EQ{} _: {==}
    case LT{} GT{} _: {==}
    case LT{} LT{} True{}: {==}
    case LT{} LT{} False{}: {==}

def executed(+xs: List<&2,List<&2,Nat>>, +serial: Nat, +live: Nat, +i: Nat, +p: S.Policy) ->
  {machine(Nat.cmp(i,S.rows(xs)),Nat.cmp(cell(xs,i,0n),S.rows(xs)),Nat.is_eq(cell(xs,cell(xs,i,0n),1n),1n),
     Nat.cmp(i,S.rows(S.replaced(xs,cell(xs,i,0n),1n,1n))),result(True{},S.replaced(xs,cell(xs,i,0n),1n,1n),serial,live,i),
     result(False{},S.replaced(xs,cell(xs,i,0n),1n,1n),serial,live,i)) ==
   enter(S.within(Nat.is_lt(i,S.rows(xs)),S.word(cell(xs,i,0n))),xs,serial,live,i,p) : S.Value}:
  +key = cell(xs,i,0n)
  +ys = S.replaced(xs,key,1n,1n)
  +order = Nat.cmp(i,S.rows(xs))
  +inner = Nat.cmp(key,S.rows(xs))
  +hit = Nat.is_eq(cell(xs,key,1n),1n)
  +yes = result(True{},ys,serial,live,i)
  +no = result(False{},ys,serial,live,i)
  +done = S.within(Cmp.is_lt(order),S.within(Cmp.is_lt(inner),S.Good{result(hit,ys,serial,live,i)}))
  +source = enter(S.within(Cmp.is_lt(order),S.word(key)),xs,serial,live,i,p)
  %Equal.sym(S.Value,source,done,effect(xs,serial,live,i,p)) :
    {machine(order,inner,hit,Nat.cmp(i,S.rows(ys)),yes,no) == _ : S.Value}
  %Equal.sym(Nat,S.rows(ys),S.rows(xs),M.length(xs,key,1n,1n)) :
    {machine(order,inner,hit,Nat.cmp(i,_),yes,no) == done : S.Value}
  checked(order,inner,hit,ys,serial,live,i)

# The entry condition reads the link only when its row exists.
def entry(+a: Bool, +key: Nat, +n: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(a),S.binary(S.Lt{},S.Exact{},S.within(a,S.word(key)),S.word(n)))

def required(+a: Bool, +key: Nat, +n: Nat) ->
  {S.binary(S.And{},S.Exact{},S.bit(a),S.within(a,S.bit(Nat.is_lt(key,n)))) == entry(a,key,n) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def ready(+a: Bool, +key: Nat, +n: Nat, ok: {entry(a,key,n) == S.bit(True{}) : S.Value}) ->
  T.Active(S.binary(S.And{},S.Exact{},S.bit(a),S.within(a,S.bit(Nat.is_lt(key,n))))):
  +v = S.binary(S.And{},S.Exact{},S.bit(a),S.within(a,S.bit(Nat.is_lt(key,n))))
  T.yes(v,Equal.trans(S.Value,v,entry(a,key,n),S.bit(True{}),required(a,key,n),ok))

def link(+a: Bool, +key: Nat) -> S.Value:
  S.choose(S.bit(a),S.within(a,S.word(key)),S.Fault{})

def allowed(+a: Bool, +c: Bool, +key: Nat, +xs: List<&2,List<&2,Nat>>, +serial: Nat, +live: Nat, +i: Nat,
            ok: T.Active(S.binary(S.And{},S.Exact{},S.bit(a),S.within(a,S.bit(c))))) ->
  {bounded(link(a,key),S.within(a,S.bit(c)),xs,serial,live,i) == enter(S.within(a,S.word(key)),xs,serial,live,i,S.Exact{}) : S.Value}:
  match a c:
    case True{} True{}: {==}
    case True{} False{}: match ok:
    case False{} _: match ok:

def tested(+a: Bool, +key: Nat, +n: Nat) ->
  {S.within(a,S.bit(Nat.is_lt(key,n))) == S.binary(S.Lt{},S.Exact{},link(a,key),S.word(n)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}
