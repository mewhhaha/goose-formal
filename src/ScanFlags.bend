import Base
import ./ScanPatch.bend as P
import ./ScanMachine.bend as M
import ./ListLinks.bend as L
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Token.bend as T
import ./Signed.bend as Z
import ./Sequence.bend as Q

# A flag update records a patch when a worker is scanning. Otherwise it
# sets bits in one row of a shared table. The table and the scan state
# belong to different records, and both records are returned on every path.
def owner(key: Nat,xs: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{key,S.Table{xs},S.EmptyRecord{}}

def flagged(+xs: List<&2,List<&2,Nat>>,+i: Nat,+col: Nat,flag: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(xs,i,col,B.word_or(64n,S.cell(S.row_at(xs,i),col),flag))

def role(worker: Bool,rest: S.Atom) -> S.Atom:
  S.Field{15n,S.Bit{worker},rest}

# The source, once the earlier update of the scan state is known.
def patch(+ps: S.Value,+tag: Nat,+i: Nat,+policy: S.Policy) -> S.Value:
  S.bind(S.member(ps,11n),+at =>
    S.choose(S.binary(S.Eq{},policy,at,S.member(ps,10n)),S.update(S.bit(True{}),ps,13n),
      S.chain(S.update(S.apply(~S.revise,S.member(ps,9n),S.apply(~S.pair,at,S.apply(~S.pair,S.word(0n),
        S.binary(S.BitOr{64n},policy,S.binary(S.ShiftLeft{64n},policy,S.word(i),S.word(4n)),S.word(tag))))),ps,9n),
        +r => S.update(S.calculate(S.Plus{},False{},policy,at,S.word(1n)),r,11n))))

def finish_with(call: S.Value,+ps: S.Value,+key: Nat,+xs: List<&2,List<&2,Nat>>,+col: Nat,+i: Nat,+flag: Nat,
                +policy: S.Policy) -> S.Value:
  S.choose(S.member(ps,15n),
    S.chain(S.seq(ps,call),+r => S.apply(~S.pair,S.Good{owner(key,xs)},r)),
    S.chain(S.update(S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(col),
      S.binary(S.BitOr{64n},policy,S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.word(i),S.word(col))),
        S.word(flag))))),S.Good{owner(key,xs)},key),+r => S.apply(~S.pair,r,ps)))

def finish(+ps: S.Value,+key: Nat,+xs: List<&2,List<&2,Nat>>,+col: Nat,+i: Nat,+tag: Nat,+flag: Nat,
           +policy: S.Policy) -> S.Value:
  finish_with(patch(ps,tag,i,policy),ps,key,xs,col,i,flag,policy)

def source(+ps: S.Value,+key: Nat,+xs: List<&2,List<&2,Nat>>,+col: Nat,+i: Nat,+tag: Nat,+flag: Nat,
           +policy: S.Policy) -> S.Value:
  S.bind(ps,+r => finish(r,key,xs,col,i,tag,flag,policy))

# The table row is updated in place under one bounds check.
def edited(b: Bool,+key: Nat,+xs: List<&2,List<&2,Nat>>,+ps: S.Atom) -> S.Value:
  S.within(b,S.Good{S.Pair{owner(key,xs),ps}})

def renewed(+key: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ps: S.Atom) ->
  {S.chain(S.update(S.table(ys),S.Good{owner(key,xs)},key),+r => S.apply(~S.pair,r,S.Good{ps})) ==
    S.Good{S.Pair{owner(key,ys),ps}} : S.Value}:
  %Equal.sym(Bool,Nat.is_eq(key,key),True{},Q.reflexive(key)) :
    {S.chain(S.choose(S.bit(_),S.Good{S.Field{key,S.Table{ys},S.EmptyRecord{}}},
       S.put(key,S.table(xs),S.replace(S.EmptyRecord{},key,S.Table{ys}))),+r => S.apply(~S.pair,r,S.Good{ps})) ==
     S.Good{S.Pair{owner(key,ys),ps}} : S.Value}
  {==}

# The load and the store of one cell fail together.
def revised(+b: Bool,+xs: List<&2,List<&2,Nat>>,+col: Nat,+i: Nat,+flag: Nat,+policy: S.Policy) ->
  {S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(col),
     S.binary(S.BitOr{64n},policy,S.within(b,S.word(S.cell(S.row_at(xs,i),col))),S.word(flag))))) ==
   S.within(b,S.set_row(xs,i,col,B.word_or(64n,S.cell(S.row_at(xs,i),col),flag))) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def saved(+b: Bool,+key: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ps: S.Atom) ->
  {S.chain(S.update(S.within(b,S.within(b,S.table(ys))),S.Good{owner(key,xs)},key),+r => S.apply(~S.pair,r,S.Good{ps})) ==
    edited(b,key,ys,ps) : S.Value}:
  match b:
    case True{}: renewed(key,xs,ys,ps)
    case False{}: {==}

def direct(+key: Nat,+xs: List<&2,List<&2,Nat>>,+col: Nat,+i: Nat,+flag: Nat,+policy: S.Policy,+ps: S.Atom) ->
  {S.chain(S.update(S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(col),
     S.binary(S.BitOr{64n},policy,S.within(Nat.is_lt(i,S.rows(xs)),S.word(S.cell(S.row_at(xs,i),col))),
       S.word(flag))))),S.Good{owner(key,xs)},key),+r => S.apply(~S.pair,r,S.Good{ps})) ==
   edited(Nat.is_lt(i,S.rows(xs)),key,flagged(xs,i,col,flag),ps) : S.Value}:
  +b = Nat.is_lt(i,S.rows(xs))
  +v = B.word_or(64n,S.cell(S.row_at(xs,i),col),flag)
  +ys = S.replaced(xs,i,col,v)
  %Equal.sym(S.Value,S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(col),
     S.binary(S.BitOr{64n},policy,S.within(b,S.word(S.cell(S.row_at(xs,i),col))),S.word(flag))))),
     S.within(b,S.set_row(xs,i,col,v)),revised(b,xs,col,i,flag,policy)) :
    {S.chain(S.update(_,S.Good{owner(key,xs)},key),+r => S.apply(~S.pair,r,S.Good{ps})) == edited(b,key,ys,ps) : S.Value}
  %Equal.sym(S.Value,S.set_row(xs,i,col,v),S.within(b,S.table(ys)),L.edit(xs,i,col,v)) :
    {S.chain(S.update(S.within(b,_),S.Good{owner(key,xs)},key),+r => S.apply(~S.pair,r,S.Good{ps})) ==
      edited(b,key,ys,ps) : S.Value}
  saved(b,key,xs,ys,ps)

# What the function returns, and when it may be called.
def update(worker: Bool,+key: Nat,+xs: List<&2,List<&2,Nat>>,+col: Nat,+i: Nat,+tag: Nat,+flag: Nat,
           +ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+rest: S.Atom) -> S.Atom:
  match worker:
    case True{}: S.Pair{owner(key,xs),P.result(ys,cap,at,b,role(True{},rest),tag,i)}
    case False{}: S.Pair{owner(key,flagged(xs,i,col,flag)),P.state(ys,cap,at,b,role(False{},rest))}

def requires(worker: Bool,+xs: List<&2,List<&2,Nat>>,+i: Nat,ys: List<&2,List<&2,Nat>>,cap: Nat,+at: Nat) -> S.Value:
  S.choose(S.bit(worker),P.requires(ys,cap,at),S.bit(Nat.is_lt(i,S.rows(xs))))

def joined(+x: S.Atom,+y: S.Atom,+v: S.Value,same: {v == S.Good{y} : S.Value}) ->
  {S.chain(v,+r => S.apply(~S.pair,S.Good{x},r)) == S.Good{S.Pair{x,y}} : S.Value}:
  %Equal.sym(S.Value,v,S.Good{y},same) :
    {S.chain(_,+r => S.apply(~S.pair,S.Good{x},r)) == S.Good{S.Pair{x,y}} : S.Value}
  {==}

def present(+b: Bool,+v: S.Value,ok: T.Active(S.bit(b))) -> {S.within(b,v) == v : S.Value}:
  match b:
    case True{}: {==}
    case False{}: match ok:

def correct(+worker: Bool,+key: Nat,+xs: List<&2,List<&2,Nat>>,+col: Nat,+i: Nat,+tag: Nat,+flag: Nat,
            +ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+rest: S.Atom,
            ok: {requires(worker,xs,i,ys,cap,at) == S.bit(True{}) : S.Value}) ->
  {finish(S.Good{P.state(ys,cap,at,b,role(worker,rest))},key,xs,col,i,tag,flag,S.Exact{}) ==
    S.Good{update(worker,key,xs,col,i,tag,flag,ys,cap,at,b,rest)} : S.Value}:
  match worker:
    case True{}:
      joined(owner(key,xs),P.result(ys,cap,at,b,role(True{},rest),tag,i),
        P.source(ys,cap,at,b,role(True{},rest),tag,i,S.Exact{}),
        P.correct(ys,cap,at,b,role(True{},rest),tag,i,ok))
    case False{}:
      +ps = P.state(ys,cap,at,b,role(False{},rest))
      %Equal.sym(S.Value,finish(S.Good{ps},key,xs,col,i,tag,flag,S.Exact{}),
        edited(Nat.is_lt(i,S.rows(xs)),key,flagged(xs,i,col,flag),ps),direct(key,xs,col,i,flag,S.Exact{},ps)) :
        {_ == S.Good{S.Pair{owner(key,flagged(xs,i,col,flag)),ps}} : S.Value}
      present(Nat.is_lt(i,S.rows(xs)),S.Good{S.Pair{owner(key,flagged(xs,i,col,flag)),ps}},T.yes(S.bit(Nat.is_lt(i,S.rows(xs))),ok))

# The same source with the callee's precondition tested at the call.
def permitted(+ps: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.member(ps,11n),S.member(ps,10n)),
    S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},S.member(ps,11n),S.length(S.member(ps,9n))),
      S.calculate(S.Plus{},True{},S.Exact{},S.member(ps,11n),S.word(1n))))

def tested(+ps: S.Value,+key: Nat,+xs: List<&2,List<&2,Nat>>,+col: Nat,+i: Nat,+tag: Nat,+flag: Nat) -> S.Value:
  finish_with(S.choose(permitted(ps),patch(ps,tag,i,S.Exact{}),S.Fault{}),ps,key,xs,col,i,flag,S.Exact{})

def calls(+worker: Bool,+key: Nat,+xs: List<&2,List<&2,Nat>>,+col: Nat,+i: Nat,+tag: Nat,+flag: Nat,
          +ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+rest: S.Atom,
          ok: {requires(worker,xs,i,ys,cap,at) == S.bit(True{}) : S.Value}) ->
  {tested(S.Good{P.state(ys,cap,at,b,role(worker,rest))},key,xs,col,i,tag,flag) ==
    finish(S.Good{P.state(ys,cap,at,b,role(worker,rest))},key,xs,col,i,tag,flag,S.Exact{}) : S.Value}:
  match worker:
    case True{}:
      +call = P.source(ys,cap,at,b,role(True{},rest),tag,i,S.Exact{})
      %Equal.sym(S.Value,P.requires(ys,cap,at),S.bit(True{}),ok) :
        {S.chain(S.choose(_,call,S.Fault{}),+r => S.apply(~S.pair,S.Good{owner(key,xs)},r)) ==
          S.chain(call,+r => S.apply(~S.pair,S.Good{owner(key,xs)},r)) : S.Value}
      {==}
    case False{}: {==}

# Optimized code pairs the records after its last branch, and compares
# the row index with the length before it forms the address.
def recorded(full: Bool,+order: Cmp,+x: S.Atom,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,b: Bool,+tail: S.Atom,
             v: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(full)),
    S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
      S.choose(S.bit(Cmp.is_lt(order)),
        S.Good{S.Pair{x,P.state(S.replaced(ys,at,0n,v),cap,S.sum(64n,at,1n),b,tail)}},S.Fault{})),
    S.Good{S.Pair{x,P.state(ys,cap,at,True{},tail)}})

def marked(+order: Cmp,x: S.Atom) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),S.Good{x},S.Fault{}))

def machine(worker: Bool,+key: Nat,+xs: List<&2,List<&2,Nat>>,+col: Nat,+i: Nat,+tag: Nat,+flag: Nat,
            +ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+rest: S.Atom) -> S.Value:
  match worker:
    case True{}: recorded(Nat.is_eq(at,cap),Nat.cmp(at,S.rows(ys)),owner(key,xs),ys,cap,at,b,role(True{},rest),P.packed(tag,i))
    case False{}: marked(Nat.cmp(i,S.rows(xs)),
      S.Pair{owner(key,flagged(xs,i,col,flag)),P.state(ys,cap,at,b,role(False{},rest))})

def paired(+full: Bool,+order: Cmp,+x: S.Atom,+ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+tail: S.Atom,
           +v: Nat) ->
  {recorded(full,order,x,ys,cap,at,b,tail,v) ==
    S.chain(M.run(full,order,ys,cap,at,b,tail,v),+r => S.apply(~S.pair,S.Good{x},r)) : S.Value}:
  match full order:
    case True{} _: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

def guarded(+order: Cmp,+x: S.Atom) -> {marked(order,x) == S.within(Cmp.is_lt(order),S.Good{x}) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def same(+worker: Bool,+key: Nat,+xs: List<&2,List<&2,Nat>>,+col: Nat,+i: Nat,+tag: Nat,+flag: Nat,
         +ys: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+rest: S.Atom,+m: Nat) ->
  {machine(worker,key,xs,col,i,tag,flag,ys,cap,at,b,rest) ==
    finish(S.Good{P.state(ys,cap,at,b,role(worker,rest))},key,xs,col,i,tag,flag,S.Modulo{m}) : S.Value}:
  match worker:
    case True{}:
      +tail = role(True{},rest)
      %M.same(ys,cap,at,b,tail,tag,i,m) :
        {machine(True{},key,xs,col,i,tag,flag,ys,cap,at,b,rest) ==
          S.chain(_,+r => S.apply(~S.pair,S.Good{owner(key,xs)},r)) : S.Value}
      paired(Nat.is_eq(at,cap),Nat.cmp(at,S.rows(ys)),owner(key,xs),ys,cap,at,b,tail,P.packed(tag,i))
    case False{}:
      +ps = P.state(ys,cap,at,b,role(False{},rest))
      %Equal.sym(S.Value,finish(S.Good{ps},key,xs,col,i,tag,flag,S.Modulo{m}),
        edited(Nat.is_lt(i,S.rows(xs)),key,flagged(xs,i,col,flag),ps),direct(key,xs,col,i,flag,S.Modulo{m},ps)) :
        {machine(False{},key,xs,col,i,tag,flag,ys,cap,at,b,rest) == _ : S.Value}
      guarded(Nat.cmp(i,S.rows(xs)),S.Pair{owner(key,flagged(xs,i,col,flag)),ps})

# A symbol update first compares the symbol's owner with the current
# function. The row is read only for an index inside the signed range.
def limits(address: Bool,sroa: Bool,cur: Nat) -> S.Atom:
  S.Field{20n,S.Bit{address},S.Field{21n,S.Bit{sroa},S.Field{27n,S.Word{cur},S.EmptyRecord{}}}}

def differs(+inside: Bool,+cell: Nat,+cur: Nat,+policy: S.Policy) ->
  {S.binary(S.Ne{},policy,S.within(inside,S.word(cell)),S.word(cur)) ==
    S.within(inside,S.bit(Bool.not(Nat.is_eq(cell,cur)))) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def outer(ge: Bool,lt: Bool,other: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(ge),S.bit(lt)),other)

def marks(test: S.Value,four: Bool,five: Bool,+plain: S.Value,address: S.Value,sroa: S.Value) -> S.Value:
  S.choose(test,S.choose(S.bit(four),address,S.choose(S.bit(five),sroa,plain)),plain)

def beyond(+ge: Bool,+inside: Bool,+other: Bool) ->
  {outer(ge,False{},S.within(inside,S.bit(other))) == S.bit(Bool.and(ge,False{})) : S.Value}:
  match ge:
    case True{}: {==}
    case False{}: {==}

def within(+ge: Bool,+lt: Bool,+other: Bool) ->
  {outer(ge,lt,S.within(lt,S.bit(other))) == S.bit(Bool.and(ge,Bool.and(lt,other))) : S.Value}:
  match ge lt:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

# A nonnegative index below the signed length is also below the length.
def ranged(+x: Bool,+y: Bool,+a: Nat,+n: Nat,+other: Bool) ->
  {outer(Cmp.is_ge(Z.order(x,False{},a,0n)),Cmp.is_lt(Z.order(x,y,a,n)),S.within(Cmp.is_lt(Nat.cmp(a,n)),S.bit(other))) ==
   S.bit(Bool.and(Cmp.is_ge(Z.order(x,False{},a,0n)),Bool.and(Cmp.is_lt(Z.order(x,y,a,n)),other))) : S.Value}:
  match x y:
    case True{} _: {==}
    case False{} True{}: beyond(Cmp.is_ge(Nat.cmp(a,0n)),Cmp.is_lt(Nat.cmp(a,n)),other)
    case False{} False{}: within(Cmp.is_ge(Nat.cmp(a,0n)),Cmp.is_lt(Nat.cmp(a,n)),other)

# The comparison evaluates its row read even when the range test fails,
# but the conjunction discards that result.
def test(+xs: List<&2,List<&2,Nat>>,+i: Nat,+cur: Nat) -> S.Value:
  outer(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,S.rows(xs))),
    S.binary(S.Ne{},S.Exact{},S.within(Nat.is_lt(i,S.rows(xs)),S.word(S.cell(S.row_at(xs,i),7n))),S.word(cur)))

def tests(+xs: List<&2,List<&2,Nat>>,+i: Nat,+cur: Nat) ->
  {test(xs,i,cur) == S.bit(Bool.and(Cmp.is_ge(Z.compare(i,0n)),Bool.and(Cmp.is_lt(Z.compare(i,S.rows(xs))),
     Bool.not(Nat.is_eq(S.cell(S.row_at(xs,i),7n),cur))))) : S.Value}:
  +inside = Nat.is_lt(i,S.rows(xs))
  +cell = S.cell(S.row_at(xs,i),7n)
  %Equal.sym(S.Value,S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(cell)),S.word(cur)),
     S.within(inside,S.bit(Bool.not(Nat.is_eq(cell,cur)))),differs(inside,cell,cur,S.Exact{})) :
    {outer(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,S.rows(xs))),_) ==
     S.bit(Bool.and(Cmp.is_ge(Z.compare(i,0n)),Bool.and(Cmp.is_lt(Z.compare(i,S.rows(xs))),Bool.not(Nat.is_eq(cell,cur))))) : S.Value}
  ranged(Z.high(63n,i),Z.high(63n,S.rows(xs)),i,S.rows(xs),Bool.not(Nat.is_eq(cell,cur)))
