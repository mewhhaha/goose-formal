import Base
import ./Bits.bend as B
import ./RowPush.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeHash.bend as H
import ./TypeIndex.bend as I
import ./TypeIndexLink.bend as K
import ./TypeIndexMachine.bend as X
import ./Wasm.bend as W

# The source and the optimized code hash the same five fields.
def identity(+k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +m: Nat) ->
  {I.identity(S.Modulo{m},S.word(k),S.word(e),S.word(c),S.word(f),S.word(d)) ==
   H.choice(S.Modulo{m},H.prefix(k,e,c,f),d,Nat.is_eq(k,5n),0n) : S.Value}:
  {==}

def result(array: Bool, +plain: Nat, +fixed: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(array)),S.word(plain),S.word(fixed))

def chosen(+h: Nat, +d: Nat, array: Bool, +m: Nat) ->
  {H.choice(S.Modulo{m},h,d,array,0n) == result(array,X.result(B.exclusive(64n,h,d)),X.result(B.xor_negative(h,0n))) : S.Value}:
  match array:
    case True{}: {==}
    case False{}: {==}

def keyed(+xs: List<&2,Nat>, inside: Bool, +m: Nat) ->
  {I.key(S.Modulo{m},S.within(inside,S.Good{S.Row{xs}})) == S.within(inside,H.choice(S.Modulo{m},
     H.prefix(S.cell(xs,0n),S.cell(xs,1n),S.cell(xs,2n),S.cell(xs,5n)),S.cell(xs,3n),Nat.is_eq(S.cell(xs,0n),5n),0n)) : S.Value}:
  match inside:
    case True{}: identity(S.cell(xs,0n),S.cell(xs,1n),S.cell(xs,2n),S.cell(xs,5n),S.cell(xs,3n),m)
    case False{}: {==}

def value(+t: List<&2,List<&2,Nat>>, +n: Nat) -> S.Value:
  S.within(Nat.is_lt(n,S.rows(t)),result(Nat.is_eq(X.part(t,n,0n),5n),X.result(X.plain(t,n)),X.result(X.array(t,n))))

def hashed(+t: List<&2,List<&2,Nat>>, +n: Nat, +a: S.Atom, +b: S.Atom, +m: Nat) ->
  {I.hash(S.Modulo{m},K.full(t,n,a,b),S.word(n)) == value(t,n) : S.Value}:
  +inside = Nat.is_lt(n,S.rows(t))
  +xs = S.row_at(t,n)
  %chosen(X.shared(t,n),X.part(t,n,3n),Nat.is_eq(X.part(t,n,0n),5n),m) :
    {I.key(S.Modulo{m},S.within(inside,S.Good{S.Row{xs}})) == S.within(inside,_) : S.Value}
  keyed(xs,inside,m)

def extended(xs: List<&2,List<&2,Nat>>, +cells: List<&2,S.Cell>) ->
  {S.extend_cells(xs,cells) == S.join_rows(xs,W.index_behind(xs,cells)) : List<&2,List<&2,Nat>>}:
  match xs:
    case Nil{}: {==}
    case +h <> +t:
      %extended(t,cells) : {h <> S.extend_cells(t,cells) == h <> _ : List<&2,List<&2,Nat>>}
      {==}

def flat(v: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value) ->
  {S.chain(S.chain(v,f),g) == S.chain(v,+x => S.chain(f(x),g)) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{a}: {==}

def counting(+policy: S.Policy, +r: S.Value) -> S.Value:
  S.update(I.next(policy,S.member(r,18n)),r,18n)

# Link the new row and count it.
def step(+t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +policy: S.Policy, g: @+v:S.Value -> S.Value) -> S.Value:
  S.chain(I.link(False{},policy,K.full(t,n,S.Table{a},S.Table{b}),S.word(n)),+r => S.chain(counting(policy,r),g))

def pushed(+t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +h: S.Value) -> S.Value:
  S.update(S.apply(~S.push_row,S.table(b),P.cons(S.boundary(False{},64n),P.cons(h,P.empty()))),K.full(t,n,S.Table{a},S.Table{b}),17n)

def one(+t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +h: Nat, +policy: S.Policy, -g: @+v:S.Value -> S.Value) ->
  {S.chain(S.chain(pushed(t,n,a,b,S.word(h)),+r => S.chain(I.link(False{},policy,r,S.word(n)),+r => counting(policy,r))),g) ==
   step(t,n,a,X.behind(b,h),policy,g) : S.Value}:
  %extended(b,X.cells(h)) : {S.chain(S.chain(pushed(t,n,a,b,S.word(h)),+r => S.chain(I.link(False{},policy,r,S.word(n)),+r => counting(policy,r))),g) ==
    step(t,n,a,_,policy,g) : S.Value}
  flat(I.link(False{},policy,K.full(t,n,S.Table{a},S.Table{S.extend_cells(b,X.cells(h))}),S.word(n)),+r => counting(policy,r),g)

def rows(inside: Bool, array: Bool, +t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat,
         +policy: S.Policy, -g: @+v:S.Value -> S.Value) ->
  {S.chain(S.chain(pushed(t,n,a,b,S.within(inside,result(array,p,q))),+r => S.chain(I.link(False{},policy,r,S.word(n)),+r => counting(policy,r))),g) ==
   S.within(inside,S.choose(S.bit(Bool.not(array)),step(t,n,a,X.behind(b,p),policy,g),step(t,n,a,X.behind(b,q),policy,g))) : S.Value}:
  match inside array:
    case False{} True{}: {==}
    case False{} False{}: {==}
    case True{} True{}: one(t,n,a,b,q,policy,g)
    case True{} False{}: one(t,n,a,b,p,policy,g)

# One visit of the append loop in the source.
def added(+t: List<&2,List<&2,Nat>>, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +m: Nat, -g: @+v:S.Value -> S.Value) ->
  {S.chain(I.added(False{},S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})),g) ==
   S.within(Nat.is_lt(n,S.rows(t)),S.choose(S.bit(Bool.not(Nat.is_eq(X.part(t,n,0n),5n))),
     step(t,n,a,X.behind(b,X.result(X.plain(t,n))),S.Modulo{m},g),step(t,n,a,X.behind(b,X.result(X.array(t,n))),S.Modulo{m},g))) : S.Value}:
  %Equal.sym(S.Value,I.hash(S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(n)),value(t,n),hashed(t,n,S.Table{a},S.Table{b},m)) :
    {S.chain(S.chain(pushed(t,n,a,b,_),+r => S.chain(I.link(False{},S.Modulo{m},r,S.word(n)),+r => counting(S.Modulo{m},r))),g) ==
     S.within(Nat.is_lt(n,S.rows(t)),S.choose(S.bit(Bool.not(Nat.is_eq(X.part(t,n,0n),5n))),
     step(t,n,a,X.behind(b,X.result(X.plain(t,n))),S.Modulo{m},g),step(t,n,a,X.behind(b,X.result(X.array(t,n))),S.Modulo{m},g))) : S.Value}
  rows(Nat.is_lt(n,S.rows(t)),Nat.is_eq(X.part(t,n,0n),5n),t,n,a,b,X.result(X.plain(t,n)),X.result(X.array(t,n)),S.Modulo{m},g)
