import Base
import ./Bounds.bend as B
import ./Capture.bend as T
import ./Chains.bend as C
import ./Cursor32.bend as D
import ./Finite.bend as N
import ./Goose.bend as G
import ./Guard.bend as Guard
import ./LAWS.bend as L
import ./LinkedGuard.bend as J
import ./Links.bend as K
import ./Model.bend as M
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def root(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.put(11n,S.table(zs),S.blank())))

def both(x: S.Value, y: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},x,y)

def equals(x: S.Value, n: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},x,S.word(n))

def nonnegative(x: S.Value) -> S.Value:
  S.binary(S.SignedGe32{},S.Exact{},x,S.word(0n))

def load(xs: List<&2,List<&2,Nat>>, i: S.Value, k: Nat) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,i,S.word(k)))

def through(+ys: List<&2,List<&2,Nat>>, +t: S.Value, +own: S.Value) -> S.Value:
  S.choose(both(nonnegative(t),equals(load(ys,S.widen32(t),0n),7n)),load(ys,S.widen32(t),1n),own)

# The statements behind the index block, on the node v.
def later(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  S.choose(both(equals(S.widen32(S.member(v,2n)),18n),equals(S.member(v,0n),23n)),
    S.bind(load(xs,S.widen32(S.member(v,7n)),10n),+t => through(ys,t,S.widen32(S.member(v,10n)))),
    S.widen32(S.member(v,10n)))

def seed(+xs: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  S.widen32(load(xs,S.widen32(S.member(v,7n)),10n))

# The function around the value w of its walk.
def around(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +v: S.Value, w: S.Value) -> S.Value:
  +sym = S.member(v,11n)
  S.seq(v,S.choose(both(both(equals(S.widen32(S.member(v,2n)),17n),nonnegative(sym)),
      S.binary(S.SignedLt{},S.Exact{},S.widen32(sym),S.word(S.rows(zs)))),load(zs,S.widen32(sym),1n),
    S.choose(both(equals(S.widen32(S.member(v,2n)),21n),nonnegative(sym)),S.widen32(load(xs,S.widen32(sym),10n)),
      S.choose(equals(S.widen32(S.member(v,2n)),22n),S.seq(seed(xs,v),w),later(xs,ys,v)))))

def walk(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat, +v: S.Value, i: S.Value) -> S.Value:
  M.walk(n,root(xs,ys,zs),S.word(a),v,i)

def node(+xs: List<&2,List<&2,Nat>>, +a: Nat) -> S.Value:
  S.within(Nat.is_lt(a,S.rows(xs)),S.Good{S.Row{S.row_at(xs,a)}})

def shape(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat) ->
  {M.run(xs,ys,zs,a) == around(xs,ys,zs,node(xs,a),
    walk(1n+S.rows(ys),xs,ys,zs,a,node(xs,a),seed(xs,node(xs,a)))) : S.Value}:
  {==}

def picked(b: Bool, +x: S.Value, +y: S.Value) -> {S.choose(S.bit(b),x,y) == Bool.pick(S.Value,b,x,y) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

# The pointer at the end of the later statements.
def pointer(sign: Cmp, inside: Bool, +k: Nat, +el: Nat, +own: S.Value) ->
  {S.choose(both(S.bit(Cmp.is_ge(sign)),equals(S.within(inside,S.word(k)),7n)),S.within(inside,S.word(el)),own) ==
   Bool.pick(S.Value,Cmp.is_ge(sign),S.within(inside,Bool.pick(S.Value,Nat.is_eq(k,7n),S.word(el),own)),own) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: picked(Nat.is_eq(k,7n),S.word(el),own)
    case GT{} True{}: picked(Nat.is_eq(k,7n),S.word(el),own)

def dereference(a: Bool, b: Bool, inside: Bool, +t: Nat, +own: S.Value, +v: S.Value, f: @+x:S.Value -> S.Value,
                eq: {f(S.word(t)) == v : S.Value}) ->
  {S.choose(both(S.bit(a),S.bit(b)),S.bind(S.within(inside,S.word(t)),f),own) ==
   Bool.pick(S.Value,Bool.and(a,b),S.within(inside,v),own) : S.Value}:
  match a b inside:
    case True{} True{} True{}: eq
    case True{} True{} False{}: {==}
    case True{} False{} _: {==}
    case False{} _ _: {==}

def settled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) ->
  {later(xs,ys,S.Good{S.Row{row}}) == L.otherwise(xs,ys,row) : S.Value}:
  +own = S.word(L.type_of(row))
  +t = S.cell(S.row_at(xs,L.left(row)),10n)
  +i = S.link(True{},t)
  dereference(Nat.is_eq(L.kind(row),18n),Nat.is_eq(S.cell(row,0n),23n),Nat.is_lt(L.left(row),S.rows(xs)),t,own,
    L.pointee(ys,t,own),+x => through(ys,x,own),
    pointer(Z.compare32(t,0n),Nat.is_lt(i,S.rows(ys)),S.cell(S.row_at(ys,i),0n),S.cell(S.row_at(ys,i),1n),own))

def tag(inside: Bool, k: Nat, want: Nat) -> S.Value:
  equals(S.within(inside,S.word(k)),want)

# The statements directly after the loop, at the cursor i.
def after(sign: Cmp, +inside: Bool, +k: Nat, +el: Nat, +rest: S.Value) -> S.Value:
  S.choose(both(S.bit(Cmp.is_ge(sign)),S.binary(S.Or{},S.Exact{},tag(inside,k,5n),tag(inside,k,6n))),S.within(inside,S.word(el)),rest)

def either(a: Bool, b: Bool, +x: S.Value, +y: S.Value) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)),x,y) == Bool.pick(S.Value,Bool.or(a,b),x,y) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def exits(sign: Cmp, inside: Bool, +k: Nat, +el: Nat, +rest: S.Value) ->
  {after(sign,inside,k,el,rest) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),rest,S.within(inside,
     Bool.pick(S.Value,Bool.or(Nat.is_eq(k,5n),Nat.is_eq(k,6n)),S.word(el),rest))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: either(Nat.is_eq(k,5n),Nat.is_eq(k,6n),S.word(el),rest)
    case GT{} True{}: either(Nat.is_eq(k,5n),Nat.is_eq(k,6n),S.word(el),rest)

def last(+ys: List<&2,List<&2,Nat>>, +i: Nat, +rest: S.Value) -> S.Value:
  +row = S.row_at(ys,i)
  after(Z.compare(i,0n),Nat.is_lt(i,S.rows(ys)),S.cell(row,0n),S.cell(row,1n),rest)

def exit(+ys: List<&2,List<&2,Nat>>, +i: Nat, +rest: S.Value) -> {last(ys,i,rest) == L.answer(ys,i,rest) : S.Value}:
  +row = S.row_at(ys,i)
  exits(Z.compare(i,0n),Nat.is_lt(i,S.rows(ys)),S.cell(row,0n),S.cell(row,1n),rest)

def choice(b: Bool, +ys: List<&2,List<&2,Nat>>, +i: Nat, +rest: S.Value, +x: S.Value, +v: S.Value, +y: S.Value,
           go: {x == L.finish(ys,v,rest) : S.Value}, stop: {y == L.answer(ys,i,rest) : S.Value}) ->
  {S.choose(S.bit(b),x,y) == L.finish(ys,Bool.pick(S.Value,b,v,S.word(i)),rest) : S.Value}:
  match b:
    case True{}: go
    case False{}: stop

def step(sign: Cmp, inside: Bool, +ys: List<&2,List<&2,Nat>>, +i: Nat, +rest: S.Value, +k: Nat, +j: Nat,
         +v: S.Value, +y: S.Value, f: @+x:S.Value -> S.Value,
         go: {f(S.word(j)) == L.finish(ys,v,rest) : S.Value}, stop: {y == L.answer(ys,i,rest) : S.Value}) ->
  {S.choose(both(S.bit(Cmp.is_ge(sign)),tag(inside,k,7n)),S.bind(S.within(inside,S.word(j)),f),y) ==
   L.finish(ys,C.select(Cmp.is_lt(sign),inside,Nat.is_eq(k,7n),i,v),rest) : S.Value}:
  match sign inside:
    case LT{} _: stop
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: choice(Nat.is_eq(k,7n),ys,i,rest,f(S.word(j)),v,y,go,stop)
    case GT{} True{}: choice(Nat.is_eq(k,7n),ys,i,rest,f(S.word(j)),v,y,go,stop)

def connect(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat, +v: S.Value, +i: Nat) ->
  {walk(n,xs,ys,zs,a,v,S.word(i)) == L.finish(ys,L.follow(n,ys,i),later(xs,ys,v)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +row = S.row_at(ys,i)
      +j = S.cell(row,1n)
      +rest = later(xs,ys,v)
      step(Z.compare(i,0n),Nat.is_lt(i,S.rows(ys)),ys,i,rest,S.cell(row,0n),j,
        L.follow(k,ys,j),last(ys,i,rest),+x => walk(k,xs,ys,zs,a,v,x),connect(k,xs,ys,zs,a,v,j),exit(ys,i,rest))

def seeded(inside: Bool, +t: Nat, +v: S.Value, f: @+x:S.Value -> S.Value, eq: {f(S.word(S.link(True{},t))) == v : S.Value}) ->
  {S.bind(S.widen32(S.within(inside,S.word(t))),f) == S.within(inside,v) : S.Value}:
  match inside:
    case True{}: eq
    case False{}: {==}

def widened(inside: Bool, +t: Nat) ->
  {S.widen32(S.within(inside,S.word(t))) == S.within(inside,S.word(S.link(True{},t))) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def chosen(name: Bool, pos: Bool, below: Bool, member: Bool, index: Bool, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value) ->
  {S.choose(both(both(S.bit(name),S.bit(pos)),S.bit(below)),a,
     S.choose(both(S.bit(member),S.bit(pos)),b,S.choose(S.bit(index),c,d))) ==
   Bool.pick(S.Value,Bool.and(Bool.and(name,pos),below),a,
     Bool.pick(S.Value,Bool.and(member,pos),b,Bool.pick(S.Value,index,c,d))) : S.Value}:
  match name pos below member index:
    case True{} True{} True{} _ _: {==}
    case True{} True{} False{} True{} _: {==}
    case True{} True{} False{} False{} True{}: {==}
    case True{} True{} False{} False{} False{}: {==}
    case True{} False{} _ True{} True{}: {==}
    case True{} False{} _ True{} False{}: {==}
    case True{} False{} _ False{} True{}: {==}
    case True{} False{} _ False{} False{}: {==}
    case False{} True{} _ True{} _: {==}
    case False{} True{} _ False{} True{}: {==}
    case False{} True{} _ False{} False{}: {==}
    case False{} False{} _ True{} True{}: {==}
    case False{} False{} _ True{} False{}: {==}
    case False{} False{} _ False{} True{}: {==}
    case False{} False{} _ False{} False{}: {==}

def stored(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat, +row: List<&2,Nat>) ->
  {around(xs,ys,zs,S.Good{S.Row{row}},walk(1n+S.rows(ys),xs,ys,zs,a,S.Good{S.Row{row}},seed(xs,S.Good{S.Row{row}}))) ==
   L.storage(xs,ys,zs,row) : S.Value}:
  +n : Nat = 1n+S.rows(ys)
  +v : S.Value = S.Good{S.Row{row}}
  +k = L.kind(row)
  +sym = L.symbol(row)
  +t = S.cell(S.row_at(xs,L.left(row)),10n)
  +name = Nat.is_eq(k,17n)
  +pos = L.present(row)
  +below = Cmp.is_lt(Z.compare(sym,S.rows(zs)))
  +there = Nat.is_lt(sym,S.rows(xs))
  +inside = Nat.is_lt(L.left(row),S.rows(xs))
  +member = Nat.is_eq(k,21n)
  +index = Nat.is_eq(k,22n)
  +one = L.named(zs,sym)
  +raw = S.widen32(S.within(there,S.word(S.cell(S.row_at(xs,sym),10n))))
  +go = S.bind(seed(xs,v),+x => walk(n,xs,ys,zs,a,v,x))
  +rest = later(xs,ys,v)
  %settled(xs,ys,row) : {around(xs,ys,zs,v,walk(n,xs,ys,zs,a,v,seed(xs,v))) ==
    Bool.pick(S.Value,Bool.and(Bool.and(name,pos),below),one,Bool.pick(S.Value,Bool.and(member,pos),L.field(xs,sym),
      Bool.pick(S.Value,index,S.within(inside,L.finish(ys,L.follow(n,ys,S.link(True{},t)),_)),_))) : S.Value}
  %seeded(inside,t,L.finish(ys,L.follow(n,ys,S.link(True{},t)),rest),+x => walk(n,xs,ys,zs,a,v,x),
      connect(n,xs,ys,zs,a,v,S.link(True{},t))) : {around(xs,ys,zs,v,walk(n,xs,ys,zs,a,v,seed(xs,v))) ==
    Bool.pick(S.Value,Bool.and(Bool.and(name,pos),below),one,Bool.pick(S.Value,Bool.and(member,pos),L.field(xs,sym),
      Bool.pick(S.Value,index,_,rest))) : S.Value}
  %widened(there,S.cell(S.row_at(xs,sym),10n)) : {around(xs,ys,zs,v,walk(n,xs,ys,zs,a,v,seed(xs,v))) ==
    Bool.pick(S.Value,Bool.and(Bool.and(name,pos),below),one,Bool.pick(S.Value,Bool.and(member,pos),_,
      Bool.pick(S.Value,index,go,rest))) : S.Value}
  chosen(name,pos,below,member,index,one,raw,go,rest)

def opened(inside: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat, +row: List<&2,Nat>, +w: S.Value,
           eq: {around(xs,ys,zs,S.Good{S.Row{row}},walk(1n+S.rows(ys),xs,ys,zs,a,S.Good{S.Row{row}},seed(xs,S.Good{S.Row{row}}))) == w : S.Value}) ->
  {around(xs,ys,zs,S.within(inside,S.Good{S.Row{row}}),
     walk(1n+S.rows(ys),xs,ys,zs,a,S.within(inside,S.Good{S.Row{row}}),seed(xs,S.within(inside,S.Good{S.Row{row}})))) ==
   S.within(inside,w) : S.Value}:
  match inside:
    case True{}: eq
    case False{}: {==}

def L.storage_type(xs,ys,zs,a):
  +xs = xs
  +ys = ys
  +zs = zs
  +a = a
  +row = S.row_at(xs,a)
  opened(Nat.is_lt(a,S.rows(xs)),xs,ys,zs,a,row,L.storage(xs,ys,zs,row),stored(xs,ys,zs,a,row))

# The parts of the captured walk. It sits in a block behind two guards.
type Part is Data:
  Test{}
  Link{}
  Rest{}

def pick(p: Part, test: G.Expr, link: G.Expr, rest: G.Expr) -> G.Expr:
  match p:
    case Test{}: test
    case Link{}: link
    case Rest{}: rest

def find(e: G.Expr, p: Part) -> G.Expr:
  match e:
    case G.Block{x}: find(x,p)
    case G.Let{slot,init,G.Walk{r,t,s,guard,stop,found,load,finish}}: pick(p,guard,load,finish)
    case G.Let{_,_,rest}: find(rest,p)
    case G.If{_,G.Block{G.Let{slot,init,G.Walk{r,t,s,guard,stop,found,load,finish}}},_}: pick(p,guard,load,finish)
    case G.If{_,_,no}: find(no,p)
    case _: G.Abort{}

def part(p: Part) -> G.Expr:
  find(T.tree(),p)

def loop(n: Nat) -> G.Expr:
  G.walk(n,4n,part(Test{}),G.Boolean{False{}},G.Abort{},part(Link{}),part(Rest{}))

def at(p: Part, env: G.Env, v: S.Value) -> S.Value:
  G.execute(part(p),G.Bind{4n,v,env},S.Exact{})

def round(+env: G.Env, +v: S.Value, next: S.Value) -> S.Value:
  S.choose(at(Test{},env,v),S.seq(at(Link{},env,v),next),at(Rest{},env,v))

def one(+n: Nat, +env: G.Env, +v: S.Value, p: S.Policy) ->
  {G.execute(loop(1n+n),G.Bind{4n,v,env},p) ==
   round(env,v,G.execute(loop(n),G.Bind{4n,at(Link{},env,v),G.Bind{4n,v,env}},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def translate(n: Nat, +env: G.Env, +v: S.Value, +p: S.Policy) ->
  {G.execute(loop(n),G.Bind{4n,v,env},p) == M.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %translate(k,G.Bind{4n,v,env},at(Link{},env,v),p) :
        {G.execute(loop(1n+k),G.Bind{4n,v,env},p) == round(env,v,_) : S.Value}
      one(k,env,v,p)

def scope(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat) -> G.Env:
  G.Bind{2n,node(xs,a),T.inputs(xs,ys,zs,a)}

def prologue(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat, p: S.Policy) ->
  {G.eval(T.tree(),T.inputs(xs,ys,zs,a),p) == around(xs,ys,zs,node(xs,a),
    G.execute(loop(1n+S.rows(ys)),G.Bind{4n,seed(xs,node(xs,a)),scope(xs,ys,zs,a)},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat, +p: S.Policy) ->
  {G.eval(T.tree(),T.inputs(xs,ys,zs,a),p) == M.run(xs,ys,zs,a) : S.Value}:
  +v = node(xs,a)
  %translate(1n+S.rows(ys),scope(xs,ys,zs,a),seed(xs,v),p) :
    {G.eval(T.tree(),T.inputs(xs,ys,zs,a),p) == around(xs,ys,zs,v,_) : S.Value}
  prologue(xs,ys,zs,a,p)

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat) ->
  {M.run(xs,ys,zs,a) == G.eval(T.tree(),T.inputs(xs,ys,zs,a),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(T.tree(),T.inputs(xs,ys,zs,a),S.Exact{}),M.run(xs,ys,zs,a),source(xs,ys,zs,a,S.Exact{}))

def Good(v: S.Value) -> Type:
  (&answer:S.Atom -> {v == S.Good{answer} : S.Value})

def Holds(v: S.Value) -> Type:
  {v == S.bit(True{}) : S.Value}

def no(+v: S.Value, ok: Holds(S.bit(False{}))) -> Good(v):
  Empty.absurd(Good(v),D.truth(False{},ok))

def either_good(b: Bool, +x: S.Value, +y: S.Value, one: Good(x), two: Good(y)) -> Good(Bool.pick(S.Value,b,x,y)):
  match b:
    case True{}: one
    case False{}: two

# What the entry condition asks of the later statements.
def operand(+ys: List<&2,List<&2,Nat>>, +inside: Bool, +t: Nat) -> S.Value:
  +v = S.within(inside,S.word(t))
  both(S.bit(inside),S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt32{},S.Exact{},v,S.word(0n)),
    S.binary(S.Lt{},S.Exact{},S.widen32(v),S.word(S.rows(ys)))))

def pointed(sign: Cmp, inside: Bool, +b: Bool, +el: Nat, +own: Nat,
            ok: Holds(S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(sign)),S.bit(inside)))) ->
  Good(Bool.pick(S.Value,Cmp.is_ge(sign),S.within(inside,Bool.pick(S.Value,b,S.word(el),S.word(own))),S.word(own))):
  match sign inside:
    case LT{} _: (S.Word{own},{==})
    case EQ{} True{}: either_good(b,S.word(el),S.word(own),(S.Word{el},{==}),(S.Word{own},{==}))
    case GT{} True{}: either_good(b,S.word(el),S.word(own),(S.Word{el},{==}),(S.Word{own},{==}))
    case EQ{} False{}: no(S.Fault{},ok)
    case GT{} False{}: no(S.Fault{},ok)

def reached(inside: Bool, +ys: List<&2,List<&2,Nat>>, +t: Nat, +own: Nat, ok: Holds(operand(ys,inside,t))) ->
  Good(S.within(inside,L.pointee(ys,t,S.word(own)))):
  match inside:
    case True{}:
      +i = S.link(True{},t)
      pointed(Z.compare32(t,0n),Nat.is_lt(i,S.rows(ys)),Nat.is_eq(S.cell(S.row_at(ys,i),0n),7n),S.cell(S.row_at(ys,i),1n),own,ok)
    case False{}: no(S.Fault{},ok)

def finished(a: Bool, b: Bool, +inside: Bool, +ys: List<&2,List<&2,Nat>>, +t: Nat, +own: Nat,
             ok: Holds(S.choose(both(S.bit(a),S.bit(b)),operand(ys,inside,t),S.bit(True{})))) ->
  Good(Bool.pick(S.Value,Bool.and(a,b),S.within(inside,L.pointee(ys,t,S.word(own))),S.word(own))):
  match a b:
    case True{} True{}: reached(inside,ys,t,own,ok)
    case True{} False{}: (S.Word{own},{==})
    case False{} _: (S.Word{own},{==})

def settle(sign: Bool, inside: Bool, seen: Bool, active: Bool, +hit: Bool, +el: Nat, +rest: S.Value,
           done: C.Done(sign,inside,seen,active), good: Good(rest)) ->
  Good(Bool.pick(S.Value,sign,rest,S.within(inside,Bool.pick(S.Value,hit,S.word(el),rest)))):
  match sign inside:
    case True{} _: good
    case False{} False{}:
      match done:
    case False{} True{}: either_good(hit,S.word(el),rest,(S.Word{el},{==}),good)

def ends(ids: List<&2,Nat>, +ys: List<&2,List<&2,Nat>>, +visited: List<&2,Nat>, +i: Nat, +j: Nat, +rest: S.Value,
         path: C.Path(ids,ys,1n,False{},L.gate(),visited,i,j), good: Good(rest)) -> Good(L.answer(ys,j,rest)):
  match ids:
    case Nil{}:
      (eq,done) = path
      +row = S.row_at(ys,i)
      +k = S.cell(row,0n)
      %eq : Good(L.answer(ys,_,rest))
      settle(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys)),S.seen(visited,i),
        S.follows(L.gate(),i,row),Bool.or(Nat.is_eq(k,5n),Nat.is_eq(k,6n)),S.cell(row,1n),rest,done,good)
    case x <> tail:
      (eq,step,more) = path
      ends(tail,ys,i <> visited,K.next(ys,1n,False{},i),j,rest,more,good)

def walked(+ys: List<&2,List<&2,Nat>>, +i: Nat, +rest: S.Value, good: Good(rest),
           found: C.Answer(1n+S.rows(ys),ys,1n,False{},L.gate(),Nil{},i,L.follow(1n+S.rows(ys),ys,i))) ->
  Good(L.finish(ys,L.follow(1n+S.rows(ys),ys,i),rest)):
  (ids,+j,path,len,end) = found
  %Equal.sym(S.Value,L.follow(1n+S.rows(ys),ys,i),S.word(j),end) : Good(L.finish(ys,_,rest))
  ends(ids,ys,Nil{},i,j,rest,path,good)

def begun(inside: Bool, +ys: List<&2,List<&2,Nat>>, +t: Nat, +rest: S.Value, good: Good(rest),
          ok: Holds(both(S.bit(inside),S.check_path(S.widen32(S.within(inside,S.word(t))),S.table(ys),1n,False{},L.gate())))) ->
  Good(S.within(inside,L.finish(ys,L.follow(1n+S.rows(ys),ys,S.link(True{},t)),rest))):
  match inside:
    case True{}:
      +i = S.link(True{},t)
      walked(ys,i,rest,good,C.finite(ys,1n,False{},L.gate(),i,ok))
    case False{}: no(S.Fault{},ok)

# A nonnegative symbol below the signed length has a fact.
def fit(lo: Cmp, hi: Cmp, inside: Bool, pos: B.Truth(Cmp.is_ge(lo)), cov: Guard.Covered(inside,lo,hi)) ->
  B.Truth(Bool.or(Bool.not(Cmp.is_lt(hi)),inside)):
  match lo hi inside:
    case LT{} _ _: match pos:
    case EQ{} EQ{} _: Unit{}
    case EQ{} GT{} _: Unit{}
    case EQ{} LT{} True{}: Unit{}
    case EQ{} LT{} False{}: match cov:
    case GT{} EQ{} _: Unit{}
    case GT{} GT{} _: Unit{}
    case GT{} LT{} True{}: Unit{}
    case GT{} LT{} False{}: match cov:

def counted(+sym: Nat, +limit: Nat, pos: B.Truth(Cmp.is_ge(Z.compare32(sym,0n)))) ->
  B.Truth(Bool.or(Bool.not(Cmp.is_lt(Z.compare(D.wide(sym),limit))),Nat.is_lt(D.wide(sym),limit))):
  +s = D.wide(sym)
  fit(Z.compare(s,0n),Z.compare(s,limit),Nat.is_lt(s,limit),
    (%J.zero(sym) : B.Truth(Cmp.is_ge(_)) pos),Guard.covered(s,limit))

# The condition as a value of the tests on one checked row.
def Admitted(name: Bool, sign: Cmp, member: Bool, index: Bool, there: Bool, w: S.Value, o: S.Value) -> Type:
  Holds(S.choose(both(S.bit(member),S.bit(Bool.not(Cmp.is_lt(sign)))),S.bit(there),S.choose(S.bit(index),w,o)))

def symbols(sign: Cmp, below: Bool, inside: Bool, +el: Nat, +rest: S.Value,
            fact: B.Truth(Cmp.is_ge(sign)) -> B.Truth(Bool.or(Bool.not(below),inside)), good: Good(rest)) ->
  Good(Bool.pick(S.Value,Bool.and(Cmp.is_ge(sign),below),S.within(inside,S.word(el)),rest)):
  match sign below inside:
    case LT{} _ _: good
    case EQ{} False{} _: good
    case GT{} False{} _: good
    case EQ{} True{} True{}: (S.Word{el},{==})
    case GT{} True{} True{}: (S.Word{el},{==})
    case EQ{} True{} False{}: Empty.absurd(Good(S.Fault{}),fact(Unit{}))
    case GT{} True{} False{}: Empty.absurd(Good(S.Fault{}),fact(Unit{}))

def titled(b: Bool, +sign: Cmp, +below: Bool, +inside: Bool, +el: Nat, +rest: S.Value,
           fact: B.Truth(Cmp.is_ge(sign)) -> B.Truth(Bool.or(Bool.not(below),inside)), good: Good(rest)) ->
  Good(Bool.pick(S.Value,Bool.and(Bool.and(b,Cmp.is_ge(sign)),below),S.within(inside,S.word(el)),rest)):
  match b:
    case True{}: symbols(sign,below,inside,el,rest,fact,good)
    case False{}: good

def read(there: Bool, +el: Nat, ok: Holds(S.bit(there))) -> Good(S.within(there,S.word(el))):
  match there:
    case True{}: (S.Word{el},{==})
    case False{}: no(S.Fault{},ok)

def after_name(member: Bool, sign: Cmp, there: Bool, index: Bool, +el: Nat, +x: S.Value, +y: S.Value, +cx: S.Value, +cy: S.Value,
               one: {index == True{} : Bool} -> Holds(cx) -> Good(x), two: Holds(cy) -> Good(y),
               ok: Holds(S.choose(both(S.bit(member),S.invert(S.bit(Cmp.is_lt(sign)))),S.bit(there),S.choose(S.bit(index),cx,cy)))) ->
  Good(Bool.pick(S.Value,Bool.and(member,Cmp.is_ge(sign)),S.within(there,S.word(el)),Bool.pick(S.Value,index,x,y))):
  match member sign index:
    case True{} EQ{} _: read(there,el,ok)
    case True{} GT{} _: read(there,el,ok)
    case True{} LT{} True{}: one({==},ok)
    case True{} LT{} False{}: two(ok)
    case False{} LT{} True{}: one({==},ok)
    case False{} EQ{} True{}: one({==},ok)
    case False{} GT{} True{}: one({==},ok)
    case False{} LT{} False{}: two(ok)
    case False{} EQ{} False{}: two(ok)
    case False{} GT{} False{}: two(ok)

# An index is no dereference, so its later tests keep the node's type.
def plain(+k: Nat, +b: Bool, +x: S.Value, +own: Nat, index: {Nat.is_eq(k,22n) == True{} : Bool}) ->
  Good(Bool.pick(S.Value,Bool.and(Nat.is_eq(k,18n),b),x,S.word(own))):
  %Equal.sym(Nat,k,22n,N.reflect(k,22n,%Equal.sym(Bool,Nat.is_eq(k,22n),True{},index) : N.Passed(Some{_}) Unit{})) :
    Good(Bool.pick(S.Value,Bool.and(Nat.is_eq(_,18n),b),x,S.word(own)))
  (S.Word{own},{==})

def part_of(inside: Bool, row: List<&2,Nat>, k: Nat) -> S.Value:
  S.within(inside,S.word(S.cell(row,k)))

# The entry condition behind its bound, on one node.
def asked(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +inside: Bool, +row: List<&2,Nat>) -> S.Value:
  +kind = S.widen32(part_of(inside,row,2n))
  +left = S.widen32(part_of(inside,row,7n))
  +held = load(xs,left,10n)
  S.choose(both(equals(kind,21n),S.invert(S.binary(S.SignedLt32{},S.Exact{},part_of(inside,row,11n),S.word(0n)))),
    S.binary(S.Lt{},S.Exact{},S.widen32(part_of(inside,row,11n)),S.word(S.rows(xs))),
    S.choose(equals(kind,22n),
      both(S.binary(S.Lt{},S.Exact{},left,S.word(S.rows(xs))),S.check_path(S.widen32(held),S.table(ys),1n,False{},L.gate())),
      S.choose(both(equals(kind,18n),equals(part_of(inside,row,0n),23n)),
        both(S.binary(S.Lt{},S.Exact{},left,S.word(S.rows(xs))),S.binary(S.Or{},S.Exact{},
          S.binary(S.SignedLt32{},S.Exact{},held,S.word(0n)),S.binary(S.Lt{},S.Exact{},S.widen32(held),S.word(S.rows(ys))))),
        S.bit(True{}))))

def typed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>,
          ok: Holds(asked(xs,ys,True{},row))) -> Good(L.storage(xs,ys,zs,row)):
  +k = L.kind(row)
  +raw = S.cell(row,11n)
  +sym = L.symbol(row)
  +sign = Z.compare32(raw,0n)
  +t = S.cell(S.row_at(xs,L.left(row)),10n)
  +near = Nat.is_lt(L.left(row),S.rows(xs))
  +x = L.element_type(xs,ys,row)
  +y = L.otherwise(xs,ys,row)
  +unary = Nat.is_eq(k,18n)
  +star = Nat.is_eq(S.cell(row,0n),23n)
  titled(Nat.is_eq(k,17n),sign,Cmp.is_lt(Z.compare(sym,S.rows(zs))),Nat.is_lt(sym,S.rows(zs)),S.cell(S.row_at(zs,sym),1n),
    Bool.pick(S.Value,Bool.and(Nat.is_eq(k,21n),Cmp.is_ge(sign)),L.field(xs,sym),Bool.pick(S.Value,Nat.is_eq(k,22n),x,y)),
    pos => counted(raw,S.rows(zs),pos),
    after_name(Nat.is_eq(k,21n),sign,Nat.is_lt(sym,S.rows(xs)),Nat.is_eq(k,22n),L.type_of(S.row_at(xs,sym)),x,y,
      both(S.bit(near),S.check_path(S.widen32(S.within(near,S.word(t))),S.table(ys),1n,False{},L.gate())),
      S.choose(both(S.bit(unary),S.bit(star)),operand(ys,near,t),S.bit(True{})),
      hit => fine => begun(near,ys,t,y,plain(k,star,S.within(near,L.pointee(ys,t,S.word(L.type_of(row)))),L.type_of(row),hit),fine),
      fine => finished(unary,star,near,ys,t,L.type_of(row),fine),ok))

def bounded(inside: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>,
            ok: Holds(both(S.bit(inside),asked(xs,ys,inside,row)))) ->
  Good(S.within(inside,L.storage(xs,ys,zs,row))):
  match inside:
    case True{}: typed(xs,ys,zs,row,ok)
    case False{}: no(S.Fault{},ok)

def Safety.total(xs,ys,zs,a,ok):
  +xs = xs
  +ys = ys
  +zs = zs
  +a = a
  %Equal.sym(S.Value,M.run(xs,ys,zs,a),L.result(xs,ys,zs,a),L.storage_type(xs,ys,zs,a)) : Good(_)
  bounded(Nat.is_lt(a,S.rows(xs)),xs,ys,zs,S.row_at(xs,a),ok)

# An index into a reference to an array.
def Safety.satisfiable():
  ([[0n,0n,22n,0n,0n,0n,0n,1n],[0n,0n,17n]],[[7n,1n],[5n]],[],0n,{==})
