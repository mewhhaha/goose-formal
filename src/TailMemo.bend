import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as M
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeBounds.bend as B
import ./SizeCheckRoot.bend as Q
import ./SizeRoot.bend as R
import ./StorageCache.bend as E
import ./TailAgree.bend as A
import ./TailCache.bend as H
import ./TailParts.bend as T
import ./TailRooted.bend as F
import ./TailRule.bend as U
import ./TailSource.bend as P
import ./TailValue.bend as V

# The cache calls at any shift. A concrete one would make the checker
# unfold the clear mask.
def get(+k: Nat) -> G.Expr:
  G.Call{N.tail_call1(), G.Let{N.tail2(), G.Name{N.tail0()}, G.Let{N.tail3(), G.Name{N.tail1()}, G.Let{N.tail4(), G.Integer{k}, N.tail_code1()}}}}

def set(+k: Nat) -> G.Expr:
  G.Call{N.tail_call9(), G.Let{N.tail68(), G.Name{N.tail0()}, G.Let{N.tail69(), G.Name{N.tail1()}, G.Let{N.tail70(), G.Integer{k}, G.Let{N.tail71(), G.Name{N.tail6()}, N.tail_code9()}}}}}

def get_call(+check: Bool,+d: Nat,+n: Nat,+child: G.Expr) -> {T.part(check,d,n,child,T.get()) == T.enforced(check,get(24n)) : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}

def set_call(+check: Bool,+d: Nat,+n: Nat,+child: G.Expr) -> {T.part(check,d,n,child,T.save()) == T.enforced(check,set(24n)) : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}

def start(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env) -> G.Env:
  G.Bind{N.tail1(),S.word(i),G.Bind{N.tail0(),Y.input(xs,ys),outer}}

def fetch(+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env,+k: Nat) ->
  {G.execute(T.enforced(U.strict(check),get(k)),start(xs,ys,i,outer),U.policy(check)) == E.read(U.strict(check),U.policy(check),ys,i,k) : S.Value}:
  match check:
    case U.Checked{}: {==}
    case U.Plain{S.Exact{}}: {==}
    case U.Plain{S.Modulo{m}}: {==}

def load(+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env) ->
  {G.execute(T.enforced(U.strict(check),get(24n)),start(xs,ys,i,outer),U.policy(check)) ==
   S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)),E.encode(U.lookup(ys,i))) : S.Value}:
  Equal.trans(S.Value,G.execute(T.enforced(U.strict(check),get(24n)),start(xs,ys,i,outer),U.policy(check)),E.read(U.strict(check),U.policy(check),ys,i,24n),
    S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)),E.encode(U.lookup(ys,i))),fetch(check,xs,ys,i,outer,24n),H.loaded(check,ys,i))

def saving(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env,+b: Bool,+zs: U.Rows()) -> G.Env:
  A.save_env(V.base(start(xs,ys,i,outer),S.word(0n),S.word(i)),xs,b,zs)

def stored(+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+i: Nat,+b: Bool,+outer: G.Env,+k: Nat) ->
  {G.execute(T.enforced(U.strict(check),set(k)),saving(xs,ys,i,outer,b,zs),U.policy(check)) ==
   E.checked(U.strict(check),U.policy(check),xs,zs,i,k,X.code(b),M.valid(Nat.is_lt(i,S.rows(zs)),B.small(i))) : S.Value}:
  match check b:
    case U.Checked{} True{}: {==}
    case U.Checked{} False{}: {==}
    case U.Plain{S.Exact{}} True{}: {==}
    case U.Plain{S.Exact{}} False{}: {==}
    case U.Plain{S.Modulo{m}} True{}: {==}
    case U.Plain{S.Modulo{m}} False{}: {==}

def put(+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env) ->
  A.Saved(check,xs,i,+e => +_ => +_ => +_ => G.execute(T.enforced(U.strict(check),set(24n)),e,U.policy(check)),V.base(start(xs,ys,i,outer),S.word(0n),S.word(i))):
  +ok => +b => +zs => H.put(check,xs,zs,i,b,+k => G.execute(T.enforced(U.strict(check),set(k)),saving(xs,ys,i,outer,b,zs),U.policy(check)),ok,
    +k => stored(check,xs,ys,zs,i,b,outer,k))

# root_struct_type for a row inside the table.
def root_code(check: Bool) -> G.Expr:
  Bool.pick(G.Expr,check,Q.helper(),N.root())

def root_call(+check: Bool,+d: Nat,+n: Nat,+child: G.Expr) ->
  {T.part(check,d,n,child,T.root()) == G.Call{N.tail_call2(),G.Let{N.tail8(),G.Name{N.tail0()},G.Let{N.tail9(),G.Name{N.tail1()},root_code(check)}}} : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}

def root_entry(+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env) ->
  {G.execute(root_code(U.strict(check)),G.Bind{N.tail9(),S.word(i),G.Bind{N.tail8(),Y.input(xs,ys),outer}},U.policy(check)) ==
   R.invoke(root_code(U.strict(check)),U.policy(check),Y.input(xs,ys),i) : S.Value}:
  match check:
    case U.Checked{}: {==}
    case U.Plain{S.Exact{}}: {==}
    case U.Plain{S.Modulo{m}}: {==}

def root_plain(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+inside: {X.outside(i,ys) == False{} : Bool}) ->
  {R.invoke(N.root(),p,Y.input(xs,ys),i) == A.rooted(xs,S.row_at(ys,i)) : S.Value}:
  Equal.trans(S.Value,R.invoke(N.root(),p,Y.input(xs,ys),i),
    S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(False{}),R.check(xs,ys,i,Nat.is_lt(i,S.rows(ys)))),A.rooted(xs,S.row_at(ys,i)),
    R.expand(p,xs,ys,i),F.rooted(xs,ys,i,inside))

def root_checked(+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+inside: {X.outside(i,ys) == False{} : Bool}) ->
  {R.invoke(root_code(U.strict(check)),U.policy(check),Y.input(xs,ys),i) == A.rooted(xs,S.row_at(ys,i)) : S.Value}:
  match check:
    case U.Plain{+p}: root_plain(p,xs,ys,i,inside)
    case U.Checked{}:
      Equal.trans(S.Value,R.invoke(Q.helper(),S.Exact{},Y.input(xs,ys),i),R.invoke(N.root(),S.Exact{},Y.input(xs,ys),i),
        A.rooted(xs,S.row_at(ys,i)),Q.same(xs,ys,i,F.positive(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))),inside)),
        root_plain(S.Exact{},xs,ys,i,inside))

def root(+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env,+inside: {X.outside(i,ys) == False{} : Bool}) ->
  {G.execute(root_code(U.strict(check)),G.Bind{N.tail9(),S.word(i),G.Bind{N.tail8(),Y.input(xs,ys),outer}},U.policy(check)) == A.rooted(xs,S.row_at(ys,i)) : S.Value}:
  Equal.trans(S.Value,G.execute(root_code(U.strict(check)),G.Bind{N.tail9(),S.word(i),G.Bind{N.tail8(),Y.input(xs,ys),outer}},U.policy(check)),
    R.invoke(root_code(U.strict(check)),U.policy(check),Y.input(xs,ys),i),A.rooted(xs,S.row_at(ys,i)),
    root_entry(check,xs,ys,i,outer),root_checked(check,xs,ys,i,inside))
