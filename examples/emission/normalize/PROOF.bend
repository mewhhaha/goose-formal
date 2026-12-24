import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Query.bend as Q
import ./TypeQuery.bend as K
import ./Contracts.bend as Checks
import ./Requires.bend as Requires
import ./UnsignedQuery.bend as U
import ./Model.bend as Model
import ./LAWS.bend as L
import ./Safety.bend as Safety

def written(+out: List<&2,Nat>, +ys: List<&2,Nat>) -> S.Value:
  S.Good{S.Buffer{out,ys}}

def signedness(+kind: S.Value, negative: Bool, past: Bool, inside: Bool, flags: Nat) -> S.Value:
  U.select(S.binary(S.Eq{},S.Exact{},kind,S.word(2n)),S.binary(S.Eq{},S.Exact{},kind,S.word(7n)),
    U.fallback(negative,past,inside,Q.BitAt{flags,0n,63n},S.Exact{}),S.Exact{})

# The model over the three values that it reads from the row. This is the
# text of the captured code: comparing the two then takes no computation.
def outline(+kind: S.Value, +width: S.Value, +unsigned: S.Value, +out: S.Value) -> S.Value:
  S.choose(S.binary(S.Eq{},S.Exact{},kind,S.word(2n)),S.chain(Model.fn631293(out,S.word(69n)),+v => Model.fn631293(v,S.word(69n))),
    S.choose(S.binary(S.Ne{},S.Exact{},kind,S.word(3n)),out,
      S.bind(width,+w => S.bind(S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(8n)),S.bind(S.choose(unsigned,S.chain(Model.fn631994(out,S.boundary(False{},8n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(out,S.word(192n)),+v => v)),+v => v),out),+y =>
        S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(16n)),S.bind(S.choose(unsigned,S.chain(Model.fn631994(y,S.boundary(False{},16n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(y,S.word(193n)),+v => v)),+v => v),y)))))

def source(negative: Bool, past: Bool, inside: Bool, +kind: Nat, width: Nat, flags: Nat, +out: List<&2,Nat>) -> S.Value:
  +negative = negative
  +past = past
  +inside = inside
  +found = K.lookup(negative,past,inside,kind)
  outline(found,S.within(inside,S.word(width)),signedness(found,negative,past,inside,flags),S.buffer(out))

# Evaluate each number once, on the bytes already written.
def after_mask(+out: List<&2,Nat>, +xs: List<&2,Nat>, +mask: S.Value, +n: Nat, +ys: List<&2,Nat>, +zs: List<&2,Nat>,
               number: {Model.fn631994(written(out,xs),mask) == written(out,ys) : S.Value},
               last: {Model.fn631293(written(out,ys),S.word(113n)) == written(out,zs) : S.Value}) ->
  {S.choose(S.bit(True{}),S.bind(S.choose(S.bit(True{}),S.chain(Model.fn631994(written(out,xs),mask),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(written(out,xs),S.word(n)),+v => v)),+v => v),written(out,xs)) == written(out,zs) : S.Value}:
  %Equal.sym(S.Value,Model.fn631994(written(out,xs),mask),written(out,ys),number) :
    {S.bind(S.chain(_,+v => S.chain(Model.fn631293(v,S.word(113n)),+w => w)),+v => v) == written(out,zs) : S.Value}
  %last : {S.bind(S.chain(Model.fn631293(written(out,ys),S.word(113n)),+w => w),+v => v) == _ : S.Value}
  {==}

def low(+out: List<&2,Nat>) ->
  {Model.fn631994(written(out,[]),S.boundary(False{},8n)) == written(out,[65n,255n,1n]) : S.Value}:
  {==}

def high(+out: List<&2,Nat>) ->
  {Model.fn631994(written(out,[]),S.boundary(False{},16n)) == written(out,[65n,255n,255n,3n]) : S.Value}:
  {==}

def both(+out: List<&2,Nat>) ->
  {Model.fn631994(written(out,[65n,255n,1n,113n]),S.boundary(False{},16n)) ==
   written(out,[65n,255n,1n,113n,65n,255n,255n,3n]) : S.Value}:
  {==}

def first(+hit: Bool, +unsigned: Bool, +out: List<&2,Nat>) ->
  {S.choose(S.bit(hit),S.bind(S.choose(S.bit(unsigned),S.chain(Model.fn631994(S.buffer(out),S.boundary(False{},8n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.buffer(out),S.word(192n)),+v => v)),+v => v),S.buffer(out)) ==
   written(out,L.integer(hit,False{},unsigned)) : S.Value}:
  match hit unsigned:
    case True{} True{}: after_mask(out,[],S.boundary(False{},8n),192n,[65n,255n,1n],[65n,255n,1n,113n],low(out),{==})
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def second(+byte: Bool, +hit: Bool, +unsigned: Bool, +out: List<&2,Nat>) ->
  {S.choose(S.bit(hit),S.bind(S.choose(S.bit(unsigned),S.chain(Model.fn631994(written(out,L.integer(byte,False{},unsigned)),S.boundary(False{},16n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(written(out,L.integer(byte,False{},unsigned)),S.word(193n)),+v => v)),+v => v),written(out,L.integer(byte,False{},unsigned))) ==
   written(out,L.integer(byte,hit,unsigned)) : S.Value}:
  match byte hit unsigned:
    case True{} True{} True{}:
      after_mask(out,[65n,255n,1n,113n],S.boundary(False{},16n),193n,
        [65n,255n,1n,113n,65n,255n,255n,3n],[65n,255n,1n,113n,65n,255n,255n,3n,113n],both(out),{==})
    case False{} True{} True{}:
      after_mask(out,[],S.boundary(False{},16n),193n,[65n,255n,255n,3n],[65n,255n,255n,3n,113n],high(out),{==})
    case True{} True{} False{}: {==}
    case False{} True{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def digits(+byte: Bool, +short: Bool, +unsigned: Bool, +out: List<&2,Nat>) ->
  {S.bind(S.choose(S.bit(byte),S.bind(S.choose(S.bit(unsigned),S.chain(Model.fn631994(S.buffer(out),S.boundary(False{},8n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.buffer(out),S.word(192n)),+v => v)),+v => v),S.buffer(out)),+y =>
     S.choose(S.bit(short),S.bind(S.choose(S.bit(unsigned),S.chain(Model.fn631994(y,S.boundary(False{},16n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(y,S.word(193n)),+v => v)),+v => v),y)) ==
   written(out,L.integer(byte,short,unsigned)) : S.Value}:
  %Equal.sym(S.Value,S.choose(S.bit(byte),S.bind(S.choose(S.bit(unsigned),S.chain(Model.fn631994(S.buffer(out),S.boundary(False{},8n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.buffer(out),S.word(192n)),+v => v)),+v => v),S.buffer(out)),
     written(out,L.integer(byte,False{},unsigned)),first(byte,unsigned,out)) :
    {S.bind(_,+y => S.choose(S.bit(short),S.bind(S.choose(S.bit(unsigned),S.chain(Model.fn631994(y,S.boundary(False{},16n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(y,S.word(193n)),+v => v)),+v => v),y)) ==
     written(out,L.integer(byte,short,unsigned)) : S.Value}
  second(byte,short,unsigned,out)

# The tests of the width become Booleans before anything is written.
def equals(+n: Nat, +k: Nat) -> {S.binary(S.Eq{},S.Exact{},S.word(n),S.word(k)) == S.bit(Nat.is_eq(n,k)) : S.Value}:
  {==}

def integer(+width: Nat, +unsigned: Bool, +out: List<&2,Nat>) ->
  {outline(S.word(3n),S.word(width),S.bit(unsigned),S.buffer(out)) ==
   written(out,L.integer(Nat.is_eq(width,8n),Nat.is_eq(width,16n),unsigned)) : S.Value}:
  %Equal.sym(S.Value,S.binary(S.Eq{},S.Exact{},S.word(width),S.word(8n)),S.bit(Nat.is_eq(width,8n)),equals(width,8n)) :
    {S.bind(S.choose(_,S.bind(S.choose(S.bit(unsigned),S.chain(Model.fn631994(S.buffer(out),S.boundary(False{},8n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.buffer(out),S.word(192n)),+v => v)),+v => v),S.buffer(out)),+y => S.choose(S.binary(S.Eq{},S.Exact{},S.word(width),S.word(16n)),S.bind(S.choose(S.bit(unsigned),S.chain(Model.fn631994(y,S.boundary(False{},16n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(y,S.word(193n)),+v => v)),+v => v),y)) == written(out,L.integer(Nat.is_eq(width,8n),Nat.is_eq(width,16n),unsigned)) : S.Value}
  %Equal.sym(S.Value,S.binary(S.Eq{},S.Exact{},S.word(width),S.word(16n)),S.bit(Nat.is_eq(width,16n)),equals(width,16n)) :
    {S.bind(S.choose(S.bit(Nat.is_eq(width,8n)),S.bind(S.choose(S.bit(unsigned),S.chain(Model.fn631994(S.buffer(out),S.boundary(False{},8n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.buffer(out),S.word(192n)),+v => v)),+v => v),S.buffer(out)),+y => S.choose(_,S.bind(S.choose(S.bit(unsigned),S.chain(Model.fn631994(y,S.boundary(False{},16n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(y,S.word(193n)),+v => v)),+v => v),y)) == written(out,L.integer(Nat.is_eq(width,8n),Nat.is_eq(width,16n),unsigned)) : S.Value}
  digits(Nat.is_eq(width,8n),Nat.is_eq(width,16n),unsigned,out)

def expected(+inside: Bool, +kind: Nat, +width: Nat, +flags: Nat) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,inside,L.code(Nat.is_eq(kind,2n),Nat.is_eq(kind,3n),
    L.integer(Nat.is_eq(width,8n),Nat.is_eq(width,16n),Q.matches(Q.BitAt{flags,0n,63n}))),[])

def present(+kind: Nat, +width: Nat, +flags: Nat, +out: List<&2,Nat>) ->
  {source(False{},False{},True{},kind,width,flags,out) == written(out,expected(True{},kind,width,flags)) : S.Value}:
  match kind:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n:
      +flag : Q.Test = Q.BitAt{flags,0n,63n}
      %Equal.sym(S.Value,Q.source(flag,True{},S.Exact{}),S.bit(Q.matches(flag)),Q.present_as(flag,S.Exact{})) :
        {outline(S.word(3n),S.word(width),_,S.buffer(out)) == written(out,expected(True{},3n,width,flags)) : S.Value}
      integer(width,Q.matches(flag),out)
    case 4n+k: {==}

def ordered(+order: Cmp, +kind: Nat, +width: Nat, +flags: Nat, +out: List<&2,Nat>) ->
  {source(False{},Cmp.is_ge(order),Cmp.is_lt(order),kind,width,flags,out) ==
   written(out,expected(Cmp.is_lt(order),kind,width,flags)) : S.Value}:
  match order:
    case LT{}: present(kind,width,flags,out)
    case EQ{}: {==}
    case GT{}: {==}

def classified(+neg: Bool, +huge: Bool, +id: Nat, +n: Nat, +kind: Nat, +width: Nat, +flags: Nat, +out: List<&2,Nat>) ->
  {source(Cmp.is_lt(Z.order(neg,False{},id,0n)),Cmp.is_ge(Z.order(neg,huge,id,n)),Nat.is_lt(id,n),kind,width,flags,out) ==
   written(out,expected(K.valid(neg,huge,Nat.is_lt(id,n)),kind,width,flags)) : S.Value}:
  match neg huge id:
    case True{} _ _: {==}
    case False{} True{} 0n: {==}
    case False{} True{} 1n+i: {==}
    case False{} False{} 0n: ordered(Nat.cmp(0n,n),kind,width,flags,out)
    case False{} False{} 1n+i: ordered(Nat.cmp(1n+i,n),kind,width,flags,out)

def outlined(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat) ->
  {Model.run(types,out,id) ==
   outline(Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),
     S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),
     Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.buffer(out)) : S.Value}:
  {==}

# The model's reads of the row, in terms of its columns.
def kinds(+types: List<&2,List<&2,Nat>>, +id: Nat) ->
  {Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)) == K.lookup(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(types))),Nat.is_lt(id,S.rows(types)),L.column(types,id,0n)) : S.Value}:
  {==}

def signs(+types: List<&2,List<&2,Nat>>, +id: Nat) ->
  {Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)) ==
   signedness(K.lookup(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(types))),Nat.is_lt(id,S.rows(types)),L.column(types,id,0n)),Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(types))),Nat.is_lt(id,S.rows(types)),L.column(types,id,5n)) : S.Value}:
  {==}

def widened(+types: List<&2,List<&2,Nat>>, +id: Nat) ->
  {S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))) == S.within(Nat.is_lt(id,S.rows(types)),S.word(L.column(types,id,2n))) : S.Value}:
  {==}

# The two captures of this function agree, but comparing them in one step
# is too large for the kernel. The lemmas below compare one call at a time,
# with the bytes written so far as an unknown value.
# A caller's proof may rely on wb_slice_s only where its scratch array is
# large enough. With t set, every call checks that condition first.
def step(t: Bool, +code: G.Expr) -> G.Expr:
  Bool.pick(G.Expr,t,Checks.enforce(code,Requires.rules()),code)

def program(+t: Bool) -> G.Expr:
  G.Block{G.If{G.Binary{S.Eq{}, G.Call{1n, G.Let{3n, G.Name{0n}, G.Let{4n, G.Name{2n}, step(t,C.body1())}}}, G.Constant{1n, 2n}}, G.Block{G.Return{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{69n}, step(t,C.body2())}}}, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{69n}, step(t,C.body2())}}}}}}, G.If{G.Binary{S.Ne{}, G.Call{1n, G.Let{3n, G.Name{0n}, G.Let{4n, G.Name{2n}, step(t,C.body1())}}}, G.Constant{2n, 3n}}, G.Block{G.Return{G.Name{1n}}}, G.Let{7n, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{2n}, G.Integer{2n}}}, G.Let{1n, G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{8n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 8n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{192n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}}, G.Return{G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{16n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 16n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{193n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}}}}}}}}

def push(+t: Bool, +n: Nat, +p: S.Atom, +env: G.Env, +one: {G.lookup(env,1n) == S.Good{p} : S.Value}) ->
  {G.execute(G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{n}, step(t,C.body2())}}},env,S.Exact{}) == Model.fn631293(S.Good{p},S.word(n)) : S.Value}:
  match t:
    case True{}:
      %Equal.sym(S.Value,G.lookup(env,1n),S.Good{p},one) :
        {S.bind(_,+v => G.execute(G.Let{6n, G.Integer{n}, step(True{},C.body2())},G.Bind{5n,v,env},S.Exact{})) == Model.fn631293(S.Good{p},S.word(n)) : S.Value}
      {==}
    case False{}:
      %Equal.sym(S.Value,G.lookup(env,1n),S.Good{p},one) :
        {S.bind(_,+v => G.execute(G.Let{6n, G.Integer{n}, step(False{},C.body2())},G.Bind{5n,v,env},S.Exact{})) == Model.fn631293(S.Good{p},S.word(n)) : S.Value}
      {==}

def mask(+t: Bool, +k: Nat, +p: S.Atom, +env: G.Env, +one: {G.lookup(env,1n) == S.Good{p} : S.Value}) ->
  {G.execute(G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, k}, step(t,C.body4())}}},env,S.Exact{}) == Model.fn631994(S.Good{p},S.boundary(False{},k)) : S.Value}:
  match t:
    case True{}:
      %Equal.sym(S.Value,G.lookup(env,1n),S.Good{p},one) :
        {S.bind(_,+v => G.execute(G.Let{11n, G.Boundary{False{}, k}, step(True{},C.body4())},G.Bind{10n,v,env},S.Exact{})) == Model.fn631994(S.Good{p},S.boundary(False{},k)) : S.Value}
      {==}
    case False{}:
      %Equal.sym(S.Value,G.lookup(env,1n),S.Good{p},one) :
        {S.bind(_,+v => G.execute(G.Let{11n, G.Boundary{False{}, k}, step(False{},C.body4())},G.Bind{10n,v,env},S.Exact{})) == Model.fn631994(S.Good{p},S.boundary(False{},k)) : S.Value}
      {==}

def pushed(+t: Bool, +n: Nat, +p: S.Atom, +env: G.Env, +one: {G.lookup(env,1n) == S.Good{p} : S.Value}) ->
  {G.execute(G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{n}, step(t,C.body2())}}}, G.Name{1n}}},env,S.Exact{}) == S.chain(Model.fn631293(S.Good{p},S.word(n)),+v => v) : S.Value}:
  %Equal.sym(S.Value,G.execute(G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{n}, step(t,C.body2())}}},env,S.Exact{}),Model.fn631293(S.Good{p},S.word(n)),push(t,n,p,env,one)) :
    {S.chain(_,+v => G.execute(G.Name{1n},G.Bind{1n,v,env},S.Exact{})) == S.chain(Model.fn631293(S.Good{p},S.word(n)),+v => v) : S.Value}
  {==}

def finish(+t: Bool, +r: S.Value, +env: G.Env) ->
  {S.chain(r,+v => G.execute(G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}},G.Bind{1n,v,env},S.Exact{})) == S.chain(r,+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)) : S.Value}:
  match r:
    case S.Fault{}: {==}
    case S.Good{+p}: pushed(t,113n,p,G.Bind{1n,S.Good{p},env},{==})

def masked(+t: Bool, +k: Nat, +p: S.Atom, +env: G.Env, +one: {G.lookup(env,1n) == S.Good{p} : S.Value}) ->
  {G.execute(G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, k}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}},env,S.Exact{}) == S.chain(Model.fn631994(S.Good{p},S.boundary(False{},k)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)) : S.Value}:
  %Equal.sym(S.Value,G.execute(G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, k}, step(t,C.body4())}}},env,S.Exact{}),Model.fn631994(S.Good{p},S.boundary(False{},k)),mask(t,k,p,env,one)) :
    {S.chain(_,+v => G.execute(G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}},G.Bind{1n,v,env},S.Exact{})) == S.chain(Model.fn631994(S.Good{p},S.boundary(False{},k)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)) : S.Value}
  finish(t,Model.fn631994(S.Good{p},S.boundary(False{},k)),env)

def half(+t: Bool, +k: Nat, +n: Nat, +w: S.Value, +u: S.Value, +p: S.Atom, +env: G.Env, +one: {G.lookup(env,1n) == S.Good{p} : S.Value},
    +seven: {G.lookup(env,7n) == w : S.Value}, +sign: {G.execute(G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}},env,S.Exact{}) == u : S.Value}) ->
  {G.execute(G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{k}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, k}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}},env,S.Exact{}) == S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(k)),S.bind(S.choose(u,S.chain(Model.fn631994(S.Good{p},S.boundary(False{},k)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.Good{p},S.word(n)),+v => v)),+v => v),S.Good{p}) : S.Value}:
  %Equal.sym(S.Value,G.lookup(env,7n),w,seven) :
    {S.choose(S.binary(S.Eq{},S.Exact{},_,S.word(k)),S.bind(S.choose(G.execute(G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}},env,S.Exact{}),G.execute(G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, k}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}},env,S.Exact{}),G.execute(G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{n}, step(t,C.body2())}}}, G.Name{1n}}},env,S.Exact{})),+v => G.execute(G.Name{1n},G.Bind{1n,v,env},S.Exact{})),G.lookup(env,1n)) == S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(k)),S.bind(S.choose(u,S.chain(Model.fn631994(S.Good{p},S.boundary(False{},k)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.Good{p},S.word(n)),+v => v)),+v => v),S.Good{p}) : S.Value}
  %Equal.sym(S.Value,G.execute(G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}},env,S.Exact{}),u,sign) :
    {S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(k)),S.bind(S.choose(_,G.execute(G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, k}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}},env,S.Exact{}),G.execute(G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{n}, step(t,C.body2())}}}, G.Name{1n}}},env,S.Exact{})),+v => G.execute(G.Name{1n},G.Bind{1n,v,env},S.Exact{})),G.lookup(env,1n)) == S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(k)),S.bind(S.choose(u,S.chain(Model.fn631994(S.Good{p},S.boundary(False{},k)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.Good{p},S.word(n)),+v => v)),+v => v),S.Good{p}) : S.Value}
  %Equal.sym(S.Value,G.execute(G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, k}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}},env,S.Exact{}),S.chain(Model.fn631994(S.Good{p},S.boundary(False{},k)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),masked(t,k,p,env,one)) :
    {S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(k)),S.bind(S.choose(u,_,G.execute(G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{n}, step(t,C.body2())}}}, G.Name{1n}}},env,S.Exact{})),+v => G.execute(G.Name{1n},G.Bind{1n,v,env},S.Exact{})),G.lookup(env,1n)) == S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(k)),S.bind(S.choose(u,S.chain(Model.fn631994(S.Good{p},S.boundary(False{},k)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.Good{p},S.word(n)),+v => v)),+v => v),S.Good{p}) : S.Value}
  %Equal.sym(S.Value,G.execute(G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{n}, step(t,C.body2())}}}, G.Name{1n}}},env,S.Exact{}),S.chain(Model.fn631293(S.Good{p},S.word(n)),+v => v),pushed(t,n,p,env,one)) :
    {S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(k)),S.bind(S.choose(u,S.chain(Model.fn631994(S.Good{p},S.boundary(False{},k)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),_),+v => G.execute(G.Name{1n},G.Bind{1n,v,env},S.Exact{})),G.lookup(env,1n)) == S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(k)),S.bind(S.choose(u,S.chain(Model.fn631994(S.Good{p},S.boundary(False{},k)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.Good{p},S.word(n)),+v => v)),+v => v),S.Good{p}) : S.Value}
  %Equal.sym(S.Value,G.lookup(env,1n),S.Good{p},one) :
    {S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(k)),S.bind(S.choose(u,S.chain(Model.fn631994(S.Good{p},S.boundary(False{},k)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.Good{p},S.word(n)),+v => v)),+v => G.execute(G.Name{1n},G.Bind{1n,v,env},S.Exact{})),_) == S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(k)),S.bind(S.choose(u,S.chain(Model.fn631994(S.Good{p},S.boundary(False{},k)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.Good{p},S.word(n)),+v => v)),+v => v),S.Good{p}) : S.Value}
  {==}

# Whether a type is unsigned, asked from any frame that holds the ID.
def sign(+t: Bool, +types: List<&2,List<&2,Nat>>, +id: Nat, +env: G.Env, +zero: {G.lookup(env,0n) == S.put(5n,S.table(types),S.blank()) : S.Value}, +two: {G.lookup(env,2n) == S.word(id) : S.Value}) ->
  {G.execute(G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}},env,S.Exact{}) == Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)) : S.Value}:
  match t:
    case True{}:
      %Equal.sym(S.Value,G.lookup(env,0n),S.put(5n,S.table(types),S.blank()),zero) :
        {S.bind(_,+a => S.bind(G.lookup(env,2n),+b => G.execute(step(True{},C.body3()),G.Bind{9n,b,G.Bind{8n,a,env}},S.Exact{}))) == Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)) : S.Value}
      %Equal.sym(S.Value,G.lookup(env,2n),S.word(id),two) :
        {S.bind(S.put(5n,S.table(types),S.blank()),+a => S.bind(_,+b => G.execute(step(True{},C.body3()),G.Bind{9n,b,G.Bind{8n,a,env}},S.Exact{}))) == Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)) : S.Value}
      {==}
    case False{}:
      %Equal.sym(S.Value,G.lookup(env,0n),S.put(5n,S.table(types),S.blank()),zero) :
        {S.bind(_,+a => S.bind(G.lookup(env,2n),+b => G.execute(step(False{},C.body3()),G.Bind{9n,b,G.Bind{8n,a,env}},S.Exact{}))) == Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)) : S.Value}
      %Equal.sym(S.Value,G.lookup(env,2n),S.word(id),two) :
        {S.bind(S.put(5n,S.table(types),S.blank()),+a => S.bind(_,+b => G.execute(step(False{},C.body3()),G.Bind{9n,b,G.Bind{8n,a,env}},S.Exact{}))) == Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)) : S.Value}
      {==}

def short_width(+t: Bool, +types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat, +w: S.Value, +r: S.Value) ->
  {S.bind(r,+y => G.execute(G.Return{G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{16n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 16n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{193n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}}},G.Bind{1n,y,G.Bind{7n,w,C.inputs(types,out,id)}},S.Exact{})) == S.bind(r,+y => S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(16n)),S.bind(S.choose(Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.chain(Model.fn631994(y,S.boundary(False{},16n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(y,S.word(193n)),+v => v)),+v => v),y)) : S.Value}:
  match r:
    case S.Fault{}: {==}
    case S.Good{+p}:
      half(t,16n,193n,w,Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),p,G.Bind{1n,S.Good{p},G.Bind{7n,w,C.inputs(types,out,id)}},{==},{==},sign(t,types,id,G.Bind{1n,S.Good{p},G.Bind{7n,w,C.inputs(types,out,id)}},{==},{==}))

def both_widths(+t: Bool, +types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat, +w: S.Value) ->
  {G.execute(G.Let{1n, G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{8n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 8n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{192n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}}, G.Return{G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{16n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 16n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{193n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}}}},G.Bind{7n,w,C.inputs(types,out,id)},S.Exact{}) == S.bind(S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(8n)),S.bind(S.choose(Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.chain(Model.fn631994(S.buffer(out),S.boundary(False{},8n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.buffer(out),S.word(192n)),+v => v)),+v => v),S.buffer(out)),+y => S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(16n)),S.bind(S.choose(Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.chain(Model.fn631994(y,S.boundary(False{},16n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(y,S.word(193n)),+v => v)),+v => v),y)) : S.Value}:
  %Equal.sym(S.Value,G.execute(G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{8n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 8n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{192n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}},G.Bind{7n,w,C.inputs(types,out,id)},S.Exact{}),S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(8n)),S.bind(S.choose(Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.chain(Model.fn631994(S.buffer(out),S.boundary(False{},8n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.buffer(out),S.word(192n)),+v => v)),+v => v),S.buffer(out)),half(t,8n,192n,w,Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.Buffer{out,Nil{}},G.Bind{7n,w,C.inputs(types,out,id)},{==},{==},sign(t,types,id,G.Bind{7n,w,C.inputs(types,out,id)},{==},{==}))) :
    {S.bind(_,+y => G.execute(G.Return{G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{16n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 16n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{193n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}}},G.Bind{1n,y,G.Bind{7n,w,C.inputs(types,out,id)}},S.Exact{})) == S.bind(S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(8n)),S.bind(S.choose(Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.chain(Model.fn631994(S.buffer(out),S.boundary(False{},8n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.buffer(out),S.word(192n)),+v => v)),+v => v),S.buffer(out)),+y => S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(16n)),S.bind(S.choose(Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.chain(Model.fn631994(y,S.boundary(False{},16n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(y,S.word(193n)),+v => v)),+v => v),y)) : S.Value}
  short_width(t,types,out,id,w,S.choose(S.binary(S.Eq{},S.Exact{},w,S.word(8n)),S.bind(S.choose(Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.chain(Model.fn631994(S.buffer(out),S.boundary(False{},8n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.buffer(out),S.word(192n)),+v => v)),+v => v),S.buffer(out)))

def again(+t: Bool, +r: S.Value, +env: G.Env) ->
  {S.chain(r,+v => G.execute(G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{69n}, step(t,C.body2())}}},G.Bind{1n,v,env},S.Exact{})) == S.chain(r,+v => Model.fn631293(v,S.word(69n))) : S.Value}:
  match r:
    case S.Fault{}: {==}
    case S.Good{+p}: push(t,69n,p,G.Bind{1n,S.Good{p},env},{==})

def negated(+t: Bool, +types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat) ->
  {G.execute(G.Block{G.Return{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{69n}, step(t,C.body2())}}}, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{69n}, step(t,C.body2())}}}}}},C.inputs(types,out,id),S.Exact{}) == S.chain(Model.fn631293(S.buffer(out),S.word(69n)),+v => Model.fn631293(v,S.word(69n))) : S.Value}:
  %Equal.sym(S.Value,G.execute(G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{69n}, step(t,C.body2())}}},C.inputs(types,out,id),S.Exact{}),Model.fn631293(S.buffer(out),S.word(69n)),push(t,69n,S.Buffer{out,Nil{}},C.inputs(types,out,id),{==})) :
    {S.chain(_,+v => G.execute(G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{69n}, step(t,C.body2())}}},G.Bind{1n,v,C.inputs(types,out,id)},S.Exact{})) == S.chain(Model.fn631293(S.buffer(out),S.word(69n)),+v => Model.fn631293(v,S.word(69n))) : S.Value}
  again(t,Model.fn631293(S.buffer(out),S.word(69n)),C.inputs(types,out,id))

def kind(+t: Bool, +types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat) -> {G.execute(G.Call{1n, G.Let{3n, G.Name{0n}, G.Let{4n, G.Name{2n}, step(t,C.body1())}}},C.inputs(types,out,id),S.Exact{}) == Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)) : S.Value}:
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

def width(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat) -> {G.execute(G.Column{G.Member{0n, 5n}, G.Pair{G.Name{2n}, G.Integer{2n}}},C.inputs(types,out,id),S.Exact{}) == S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))) : S.Value}:
  {==}

def agree(+t: Bool, +types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat) ->
  {outline(Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),
    Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.buffer(out)) == G.execute(program(t),C.inputs(types,out,id),S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.execute(G.Call{1n, G.Let{3n, G.Name{0n}, G.Let{4n, G.Name{2n}, step(t,C.body1())}}},C.inputs(types,out,id),S.Exact{}),Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),kind(t,types,out,id)) :
    {outline(Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),
    Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.buffer(out)) == S.choose(S.binary(S.Eq{},S.Exact{},_,S.word(2n)),G.execute(G.Block{G.Return{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{69n}, step(t,C.body2())}}}, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{69n}, step(t,C.body2())}}}}}},C.inputs(types,out,id),S.Exact{}),S.choose(S.binary(S.Ne{},S.Exact{},_,S.word(3n)),S.buffer(out),S.seq(G.execute(G.Column{G.Member{0n, 5n}, G.Pair{G.Name{2n}, G.Integer{2n}}},C.inputs(types,out,id),S.Exact{}),G.execute(G.Let{1n, G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{8n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 8n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{192n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}}, G.Return{G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{16n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 16n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{193n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}}}},G.Bind{7n,G.execute(G.Column{G.Member{0n, 5n}, G.Pair{G.Name{2n}, G.Integer{2n}}},C.inputs(types,out,id),S.Exact{}),C.inputs(types,out,id)},S.Exact{})))) : S.Value}
  %Equal.sym(S.Value,G.execute(G.Block{G.Return{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{69n}, step(t,C.body2())}}}, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{69n}, step(t,C.body2())}}}}}},C.inputs(types,out,id),S.Exact{}),S.chain(Model.fn631293(S.buffer(out),S.word(69n)),+v => Model.fn631293(v,S.word(69n))),negated(t,types,out,id)) :
    {outline(Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),
    Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.buffer(out)) == S.choose(S.binary(S.Eq{},S.Exact{},Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),S.word(2n)),_,S.choose(S.binary(S.Ne{},S.Exact{},Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),S.word(3n)),S.buffer(out),S.seq(G.execute(G.Column{G.Member{0n, 5n}, G.Pair{G.Name{2n}, G.Integer{2n}}},C.inputs(types,out,id),S.Exact{}),G.execute(G.Let{1n, G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{8n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 8n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{192n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}}, G.Return{G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{16n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 16n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{193n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}}}},G.Bind{7n,G.execute(G.Column{G.Member{0n, 5n}, G.Pair{G.Name{2n}, G.Integer{2n}}},C.inputs(types,out,id),S.Exact{}),C.inputs(types,out,id)},S.Exact{})))) : S.Value}
  %Equal.sym(S.Value,G.execute(G.Column{G.Member{0n, 5n}, G.Pair{G.Name{2n}, G.Integer{2n}}},C.inputs(types,out,id),S.Exact{}),S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),width(types,out,id)) :
    {outline(Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),
    Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.buffer(out)) == S.choose(S.binary(S.Eq{},S.Exact{},Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),S.word(2n)),S.chain(Model.fn631293(S.buffer(out),S.word(69n)),+v => Model.fn631293(v,S.word(69n))),S.choose(S.binary(S.Ne{},S.Exact{},Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),S.word(3n)),S.buffer(out),S.seq(_,G.execute(G.Let{1n, G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{8n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 8n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{192n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}}, G.Return{G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{16n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 16n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{193n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}}}},G.Bind{7n,_,C.inputs(types,out,id)},S.Exact{})))) : S.Value}
  %Equal.sym(S.Value,G.execute(G.Let{1n, G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{8n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 8n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{192n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}}, G.Return{G.If{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{16n}}, G.Block{G.Let{1n, G.If{G.Call{3n, G.Let{8n, G.Name{0n}, G.Let{9n, G.Name{2n}, step(t,C.body3())}}}, G.Block{G.Let{1n, G.Call{4n, G.Let{10n, G.Name{1n}, G.Let{11n, G.Boundary{False{}, 16n}, step(t,C.body4())}}}, G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{113n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Block{G.Let{1n, G.Call{2n, G.Let{5n, G.Name{1n}, G.Let{6n, G.Integer{193n}, step(t,C.body2())}}}, G.Name{1n}}}}, G.Name{1n}}}, G.Name{1n}}}},G.Bind{7n,S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),C.inputs(types,out,id)},S.Exact{}),S.bind(S.choose(S.binary(S.Eq{},S.Exact{},S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),S.word(8n)),S.bind(S.choose(Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.chain(Model.fn631994(S.buffer(out),S.boundary(False{},8n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(S.buffer(out),S.word(192n)),+v => v)),+v => v),S.buffer(out)),+y => S.choose(S.binary(S.Eq{},S.Exact{},S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),S.word(16n)),S.bind(S.choose(Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.chain(Model.fn631994(y,S.boundary(False{},16n)),+v => S.chain(Model.fn631293(v,S.word(113n)),+x => x)),S.chain(Model.fn631293(y,S.word(193n)),+v => v)),+v => v),y)),both_widths(t,types,out,id,S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))))) :
    {outline(Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),
    Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.buffer(out)) == S.choose(S.binary(S.Eq{},S.Exact{},Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),S.word(2n)),S.chain(Model.fn631293(S.buffer(out),S.word(69n)),+v => Model.fn631293(v,S.word(69n))),S.choose(S.binary(S.Ne{},S.Exact{},Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),S.word(3n)),S.buffer(out),S.seq(S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),_))) : S.Value}
  {==}

def opened(+t: Bool, +types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat) -> {G.execute(program(t),C.inputs(types,out,id),S.Exact{}) == G.eval(program(t),C.inputs(types,out,id),S.Exact{}) : S.Value}:
  match t:
    case True{}: {==}
    case False{}: {==}

def translated(+t: Bool, +types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat) -> {Model.run(types,out,id) == G.eval(program(t),C.inputs(types,out,id),S.Exact{}) : S.Value}:
  %opened(t,types,out,id) : {Model.run(types,out,id) == _ : S.Value}
  Equal.trans(S.Value,Model.run(types,out,id),outline(Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),
    Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.buffer(out)),G.execute(program(t),C.inputs(types,out,id),S.Exact{}),
    outlined(types,out,id),agree(t,types,out,id))

def spelled() -> {program(False{}) == C.tree() : G.Expr}:
  {==}

def guarded() -> {program(True{}) == Checks.enforce(C.tree(),Requires.rules()) : G.Expr}:
  {==}

def translation(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat) -> {Model.run(types,out,id) == G.eval(C.tree(),C.inputs(types,out,id),S.Exact{}) : S.Value}:
  %spelled() : {Model.run(types,out,id) == G.eval(_,C.inputs(types,out,id),S.Exact{}) : S.Value}
  translated(False{},types,out,id)

def L.emit(types,out,id):
  +types = types
  +out = out
  +id = id
  %Equal.sym(S.Value,Model.run(types,out,id),outline(Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),
    S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.buffer(out)),outlined(types,out,id)) :
    {_ == written(out,L.normalize(types,id)) : S.Value}
  %Equal.sym(S.Value,Model.fn465354(S.put(5n,S.table(types),S.blank()),S.word(id)),K.lookup(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(types))),Nat.is_lt(id,S.rows(types)),L.column(types,id,0n)),kinds(types,id)) :
    {outline(_,S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.buffer(out)) == written(out,L.normalize(types,id)) : S.Value}
  %Equal.sym(S.Value,S.apply(~S.column,S.member(S.put(5n,S.table(types),S.blank()),5n),S.apply(~S.pair,S.word(id),S.word(2n))),S.within(Nat.is_lt(id,S.rows(types)),S.word(L.column(types,id,2n))),widened(types,id)) :
    {outline(K.lookup(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(types))),Nat.is_lt(id,S.rows(types)),L.column(types,id,0n)),_,Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),S.buffer(out)) == written(out,L.normalize(types,id)) : S.Value}
  %Equal.sym(S.Value,Model.fn465703(S.put(5n,S.table(types),S.blank()),S.word(id)),signedness(K.lookup(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(types))),Nat.is_lt(id,S.rows(types)),L.column(types,id,0n)),Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(types))),Nat.is_lt(id,S.rows(types)),L.column(types,id,5n)),signs(types,id)) :
    {outline(K.lookup(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(types))),Nat.is_lt(id,S.rows(types)),L.column(types,id,0n)),S.within(Nat.is_lt(id,S.rows(types)),S.word(L.column(types,id,2n))),_,S.buffer(out)) == written(out,L.normalize(types,id)) : S.Value}
  classified(Z.high(63n,id),Z.high(63n,S.rows(types)),id,S.rows(types),L.column(types,id,0n),L.column(types,id,2n),L.column(types,id,5n),out)

def Safety.total(types,out,id):
  +types = types
  +out = out
  +id = id
  (S.Buffer{out,L.normalize(types,id)},L.emit(types,out,id))

def Safety.calls(types,out,id):
  +types = types
  +out = out
  +id = id
  %guarded() : {G.eval(_,C.inputs(types,out,id),S.Exact{}) == G.eval(C.tree(),C.inputs(types,out,id),S.Exact{}) : S.Value}
  Equal.trans(S.Value,G.eval(program(True{}),C.inputs(types,out,id),S.Exact{}),Model.run(types,out,id),G.eval(C.tree(),C.inputs(types,out,id),S.Exact{}),
    Equal.sym(S.Value,Model.run(types,out,id),G.eval(program(True{}),C.inputs(types,out,id),S.Exact{}),translated(True{},types,out,id)),translation(types,out,id))
