import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L
import ./GuardedPath.bend as H
import ./ChildWalk.bend as U
import ./VisitAgreement.bend as V

def one(+n: Nat, +bound: Nat, +env: G.Env, p: S.Policy) ->
  {G.execute(V.loop(1n+n,bound),env,p) ==
   V.round(env,G.execute(V.loop(n,bound),V.back(env),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def translate(n: Nat, +bound: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(V.loop(n,bound),env,p) == M.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),G.lookup(env,3n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %translate(k,bound,V.back(env),p) :
        {G.execute(V.loop(1n+k,bound),env,p) == V.round(env,_) : S.Value}
      one(k,bound,env,p)

def evaluated(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +slot: Bool, p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i,slot),p) ==
   V.before(C.inputs(xs,ys,i,slot),G.execute(V.loop(1n+S.rows(xs),1n+S.rows(xs)),V.start(C.inputs(xs,ys,i,slot)),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +slot: Bool, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i,slot),p) == M.run(xs,ys,i,slot) : S.Value}:
  +env = C.inputs(xs,ys,i,slot)
  %translate(1n+S.rows(xs),1n+S.rows(xs),V.start(env),p) :
    {G.eval(C.tree(),env,p) == V.before(env,_) : S.Value}
  evaluated(xs,ys,i,slot,p)


def program(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))

def pick(+hit: Bool, +elem: Nat, +v: S.Value) ->
  {S.choose(S.bit(hit),S.word(elem),v) == Bool.pick(S.Value,hit,S.word(elem),v) : S.Value}:
  match hit:
    case True{}: {==}
    case False{}: {==}

def base_test(sign: Bool, +kind: S.Value, elem: S.Value, v: S.Value) -> S.Value:
  hit = S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(7n)),S.binary(S.Eq{},S.Exact{},kind,S.word(6n)))
  S.choose(S.choose(S.bit(sign),hit,S.bit(False{})),elem,v)

def either(+ref: Bool, +slice: Bool, +elem: Nat, +v: S.Value) ->
  {S.choose(S.choose(S.bit(ref),S.bit(True{}),S.bit(slice)),S.word(elem),v) ==
   Bool.pick(S.Value,Bool.or(ref,slice),S.word(elem),v) : S.Value}:
  match ref:
    case True{}: {==}
    case False{}: pick(slice,elem,v)

def base(+sign: Bool, +inside: Bool, +kind: Nat, +elem: Nat, +v: S.Value) ->
  {base_test(sign,S.within(inside,S.word(kind)),S.within(inside,S.word(elem)),v) ==
   L.query(sign,inside,Bool.or(Nat.is_eq(kind,7n),Nat.is_eq(kind,6n)),elem,v) : S.Value}:
  match sign inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: either(Nat.is_eq(kind,7n),Nat.is_eq(kind,6n),elem,v)

def column(ys: List<&2,List<&2,Nat>>, id: S.Value, key: Nat) -> S.Value:
  S.apply(~S.column,S.table(ys),S.apply(~S.pair,S.widen32(id),S.word(key)))

def through(+ys: List<&2,List<&2,Nat>>, +id: S.Value, v: S.Value) -> S.Value:
  +hit = S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},column(ys,id,0n),S.word(7n)),
    S.binary(S.Eq{},S.Exact{},column(ys,id,0n),S.word(6n)))
  +sign = S.binary(S.SignedGe32{},S.Exact{},id,S.word(0n))
  S.choose(S.binary(S.And{},S.Exact{},sign,hit),column(ys,id,1n),v)

def inspect(+inside: Bool, +ys: List<&2,List<&2,Nat>>, +id: Nat, +v: S.Value) ->
  {S.bind(S.within(inside,S.word(id)),+raw => through(ys,raw,v)) == S.within(inside,L.base(ys,id,v)) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +k = D.wide(id)
      base(Cmp.is_ge(Z.compare32(id,0n)),Nat.is_lt(k,S.rows(ys)),D.value(ys,k,0n),D.value(ys,k,1n),v)

def descend(+a: Bool, +b: Bool, +neg: Bool, +v: S.Value) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.choose(S.bit(Bool.not(a)),S.bit(Bool.not(b)),S.bit(False{})),S.bit(neg)),
    L.miss(),v) == Bool.pick(S.Value,Bool.and(Bool.or(a,b),Bool.not(neg)),v,L.miss()) : S.Value}:
  match a b neg:
    case True{} _ True{}: {==}
    case True{} _ False{}: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} _: {==}

def path(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +tag: S.Value, +left: S.Value, v: S.Value) -> S.Value:
  wrong = S.binary(S.And{},S.Exact{},S.binary(S.Ne{},S.Exact{},tag,S.word(21n)),S.binary(S.Ne{},S.Exact{},tag,S.word(22n)))
  stop = S.binary(S.Or{},S.Exact{},wrong,S.binary(S.SignedLt32{},S.Exact{},left,S.word(0n)))
  S.choose(stop,L.miss(),S.bind(column(xs,left,10n),+raw => through(ys,raw,v)))

def child(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value) ->
  {path(xs,ys,S.word(D.wide(D.value(xs,i,2n))),S.word(D.value(xs,i,7n)),v) == L.child(xs,ys,i,v) : S.Value}:
  +tag = D.wide(D.value(xs,i,2n))
  +left = D.value(xs,i,7n)
  +neg = Cmp.is_lt(Z.compare32(left,0n))
  +j = D.wide(left)
  +inside = Nat.is_lt(j,S.rows(xs))
  +id = D.value(xs,j,10n)
  +rest = S.bind(S.within(inside,S.word(id)),+raw => through(ys,raw,v))
  %inspect(inside,ys,id,v) :
    {path(xs,ys,S.word(tag),S.word(left),v) == Bool.pick(S.Value,Bool.and(L.place(tag),Bool.not(neg)),_,L.miss()) : S.Value}
  descend(Nat.is_eq(tag,21n),Nat.is_eq(tag,22n),neg,rest)

def test(slot: Bool, sign: S.Value, kind: S.Value, elem: S.Value, first: Bool, v: S.Value) -> S.Value:
  ok = S.choose(S.bit(Bool.not(slot)),sign,S.bit(False{}))
  ref = S.binary(S.And{},S.Exact{},ok,S.binary(S.Eq{},S.Exact{},kind,S.word(7n)))
  S.choose(S.binary(S.And{},S.Exact{},ref,S.bit(first)),elem,v)

def refer(+ref: Bool, +first: Bool, +elem: Nat, +v: S.Value) ->
  {S.choose(S.choose(S.bit(ref),S.bit(first),S.bit(False{})),S.word(elem),v) ==
   Bool.pick(S.Value,Bool.and(ref,first),S.word(elem),v) : S.Value}:
  match ref:
    case False{}: {==}
    case True{}: pick(first,elem,v)

def target(+slot: Bool, +sign: Bool, +inside: Bool, +kind: Nat, +elem: Nat, +first: Bool, +v: S.Value) ->
  {test(slot,S.bit(sign),S.within(inside,S.word(kind)),S.within(inside,S.word(elem)),first,v) ==
   L.query(Bool.and(Bool.not(slot),sign),inside,Bool.and(Nat.is_eq(kind,7n),first),elem,v) : S.Value}:
  match slot sign inside:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: refer(Nat.is_eq(kind,7n),first,elem,v)

def deref(+unary: Bool, +mul: Bool, +id: Nat, +v: S.Value) ->
  {S.choose(S.choose(S.bit(unary),S.bit(mul),S.bit(False{})),S.word(id),v) ==
   Bool.pick(S.Value,Bool.and(unary,mul),S.word(id),v) : S.Value}:
  match unary:
    case True{}: pick(mul,id,v)
    case False{}: {==}

def attempt(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +r: S.Value, slot: Bool, first: Bool, v: S.Value) -> S.Value:
  +tag = S.widen32(S.member(r,2n))
  +id = S.member(r,10n)
  +unary = S.binary(S.Eq{},S.Exact{},tag,S.word(18n))
  +mul = S.binary(S.Eq{},S.Exact{},S.member(r,0n),S.word(23n))
  +sign = S.binary(S.SignedGe32{},S.Exact{},id,S.word(0n))
  +other = path(xs,ys,tag,S.member(r,7n),v)
  S.choose(S.binary(S.And{},S.Exact{},unary,mul),S.widen32(id),
    test(slot,sign,column(ys,id,0n),column(ys,id,1n),first,other))

def visit(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +slot: Bool, +i: Nat, +v: S.Value) ->
  {attempt(xs,ys,S.Good{S.Row{S.row_at(xs,i)}},slot,Nat.is_eq(i,dst),v) == L.visit(xs,ys,dst,slot,i,v) : S.Value}:
  +tag = D.wide(D.value(xs,i,2n))
  +id = D.value(xs,i,10n)
  +k = D.wide(id)
  +first = Nat.is_eq(i,dst)
  +unary = Nat.is_eq(tag,18n)
  +mul = Nat.is_eq(D.value(xs,i,0n),23n)
  +rest = path(xs,ys,S.word(tag),S.word(D.value(xs,i,7n)),v)
  +out = attempt(xs,ys,S.Good{S.Row{S.row_at(xs,i)}},slot,first,v)
  %child(xs,ys,i,v) :
    {out == Bool.pick(S.Value,Bool.and(unary,mul),S.word(k),L.target(ys,id,slot,first,_)) : S.Value}
  %target(slot,Cmp.is_ge(Z.compare32(id,0n)),Nat.is_lt(k,S.rows(ys)),D.value(ys,k,0n),D.value(ys,k,1n),first,rest) :
    {out == Bool.pick(S.Value,Bool.and(unary,mul),S.word(k),_) : S.Value}
  deref(unary,mul,k,test(slot,S.bit(Cmp.is_ge(Z.compare32(id,0n))),D.seed(ys,k,0n),D.seed(ys,k,1n),first,rest))

def read(+sign: Cmp, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +slot: Bool, +i: Nat, next: @+v:S.Value -> S.Value, +out: S.Value,
         ok: {next(S.word(L.link(xs,i))) == out : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.bind(S.within(inside,S.Good{S.Row{S.row_at(xs,i)}}),+r =>
     attempt(xs,ys,r,slot,Nat.is_eq(i,dst),S.bind(S.widen32(S.member(r,7n)),next))),L.miss()) ==
   L.start(Cmp.is_lt(sign),inside,L.visit(xs,ys,dst,slot,i,out)) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}:
      +v = next(S.word(L.link(xs,i)))
      %ok : {attempt(xs,ys,S.Good{S.Row{S.row_at(xs,i)}},slot,Nat.is_eq(i,dst),v) == L.visit(xs,ys,dst,slot,i,_) : S.Value}
      visit(xs,ys,dst,slot,i,v)
    case GT{} True{}:
      +v = next(S.word(L.link(xs,i)))
      %ok : {attempt(xs,ys,S.Good{S.Row{S.row_at(xs,i)}},slot,Nat.is_eq(i,dst),v) == L.visit(xs,ys,dst,slot,i,_) : S.Value}
      visit(xs,ys,dst,slot,i,v)

def prove(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +slot: Bool, +i: Nat) ->
  {M.walk(n,program(xs,ys),S.word(dst),S.bit(slot),S.word(i)) == L.scan(n,xs,ys,dst,slot,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +j = L.link(xs,i)
      read(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),xs,ys,dst,slot,i,
        +v => M.walk(k,program(xs,ys),S.word(dst),S.bit(slot),v),L.scan(k,xs,ys,dst,slot,j),prove(k,xs,ys,dst,slot,j))

def agreement(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +slot: Bool) ->
  {M.run(xs,ys,i,slot) == L.result(xs,ys,i,slot) : S.Value}:
  prove(1n+S.rows(xs),xs,ys,i,slot,i)

def field(+slot: Bool, +sign: Cmp, +inside: Bool, +hit: Bool, +elem: Nat, +v: S.Value,
          allowed: A.Truth(Bool.or(Cmp.is_lt(sign),inside)), more: H.Total(True{},v)) ->
  H.Total(True{},L.query(Bool.and(Bool.not(slot),Cmp.is_ge(sign)),inside,hit,elem,v)):
  match slot sign inside hit:
    case True{} _ _ _: more
    case False{} LT{} _ _: more
    case False{} EQ{} False{} _: match allowed:
    case False{} GT{} False{} _: match allowed:
    case False{} EQ{} True{} True{}: (S.Word{elem},{==})
    case False{} GT{} True{} True{}: (S.Word{elem},{==})
    case False{} EQ{} True{} False{}: more
    case False{} GT{} True{} False{}: more

def descend_safe(+place: Bool, +neg: Bool, +inside: Bool, +ys: List<&2,List<&2,Nat>>, +id: Nat, +v: S.Value,
                 ok: A.Truth(Bool.or(neg,Bool.and(inside,U.known(ys,id)))), more: H.Total(True{},v)) ->
  H.Total(True{},L.descend(place,neg,inside,L.base(ys,id,v))):
  match place neg inside:
    case False{} _ _: (S.Limit{True{},0n},{==})
    case True{} True{} _: (S.Limit{True{},0n},{==})
    case True{} False{} False{}: match ok:
    case True{} False{} True{}:
      +k = D.wide(id)
      +kind = D.value(ys,k,0n)
      field(False{},Z.compare32(id,0n),Nat.is_lt(k,S.rows(ys)),Bool.or(Nat.is_eq(kind,7n),Nat.is_eq(kind,6n)),
        D.value(ys,k,1n),v,ok,more)

def direct(+deref: Bool, +id: Nat, +v: S.Value, other: H.Total(True{},v)) ->
  H.Total(True{},Bool.pick(S.Value,deref,S.word(id),v)):
  match deref:
    case True{}: (S.Word{id},{==})
    case False{}: other

def checked(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +slot: Bool, +i: Nat, +v: S.Value,
            allow: A.Truth(S.child_valid(S.DirectChild{},ys,D.wide(D.value(xs,i,10n)))),
            ok: A.Truth(U.valid(n,xs,ys,L.link(xs,i))), more: H.Total(True{},v)) ->
  H.Total(True{},L.visit(xs,ys,dst,slot,i,v)):
  +j = L.link(xs,i)
  +id = D.value(xs,i,10n)
  +k = D.wide(id)
  +tag = D.wide(D.value(xs,i,2n))
  +left = D.value(xs,i,7n)
  +first = Nat.is_eq(i,dst)
  +hit = Bool.and(Nat.is_eq(D.value(ys,k,0n),7n),first)
  +rest = L.child(xs,ys,i,v)
  direct(Bool.and(Nat.is_eq(tag,18n),Nat.is_eq(D.value(xs,i,0n),23n)),k,L.target(ys,id,slot,first,rest),
    field(slot,Z.compare32(id,0n),Nat.is_lt(k,S.rows(ys)),hit,D.value(ys,k,1n),rest,U.typed(ys,id,allow),
      descend_safe(L.place(tag),Cmp.is_lt(Z.compare32(left,0n)),Nat.is_lt(j,S.rows(xs)),ys,D.value(xs,j,10n),v,
        U.child(n,xs,ys,left,ok),more)))

def advance(+neg: Bool, +inside: Bool, +typed: Bool, +rest: Bool, +v: S.Value,
            ok: A.Truth(Bool.or(neg,Bool.and(inside,Bool.and(typed,rest)))),
            go: A.Truth(typed) -> A.Truth(rest) -> A.Truth(rest) -> H.Total(True{},v)) ->
  H.Total(True{},L.start(neg,inside,v)):
  match neg inside typed:
    case True{} _ _: (S.Limit{True{},0n},{==})
    case False{} False{} _: match ok:
    case False{} True{} False{}: match ok:
    case False{} True{} True{}: U.fork(rest,H.Total(True{},v),ok,go(Unit{}))

def finite(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +slot: Bool, +i: Nat, ok: A.Truth(U.valid(n,xs,ys,i))) ->
  H.Total(True{},L.scan(n,xs,ys,dst,slot,i)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +j = L.link(xs,i)
      +v = L.scan(k,xs,ys,dst,slot,j)
      +typed = S.child_valid(S.DirectChild{},ys,D.wide(D.value(xs,i,10n)))
      advance(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),typed,U.valid(k,xs,ys,j),
        L.visit(xs,ys,dst,slot,i,v),ok,allow => path => tail =>
          checked(k,xs,ys,dst,slot,i,v,allow,path,finite(k,xs,ys,dst,slot,j,tail)))
