import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L
import ./Bits.bend as Bit
import ./GuardedPath.bend as H
import ./ChildWalk.bend as U
import ./VisitAgreement.bend as V

def one(+n: Nat, +bound: Nat, +env: G.Env, p: S.Policy) ->
  {G.execute(V.loop(1n+n,bound),env,p) ==
   V.forks(env,G.execute(V.loop(n,bound),V.back(env),p),G.execute(V.loop(n,bound),V.other(env),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def translate(n: Nat, +bound: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(V.loop(n,bound),env,p) == M.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %translate(k,bound,V.back(env),p) :
        {G.execute(V.loop(1n+k,bound),env,p) ==
         V.forks(env,_,M.walk(k,G.lookup(env,0n),G.lookup(env,1n),G.lookup(V.other(env),2n))) : S.Value}
      %translate(k,bound,V.other(env),p) :
        {G.execute(V.loop(1n+k,bound),env,p) ==
         V.forks(env,G.execute(V.loop(k,bound),V.back(env),p),_) : S.Value}
      one(k,bound,env,p)

def evaluated(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) ==
   V.before(C.inputs(xs,ys,i),G.execute(V.loop(1n+S.rows(xs),1n+S.rows(xs)),V.start(C.inputs(xs,ys,i)),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == M.run(xs,ys,i) : S.Value}:
  +env = C.inputs(xs,ys,i)
  %translate(1n+S.rows(xs),1n+S.rows(xs),V.start(env),p) :
    {G.eval(C.tree(),env,p) == V.before(env,_) : S.Value}
  evaluated(xs,ys,i,p)


def program(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))

def reject(+a: Bool, +b: Bool, neg: Bool, test: S.Value) -> S.Value:
  wrong = S.choose(S.bit(Bool.not(a)),S.bit(Bool.not(b)),S.bit(False{}))
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},wrong,S.bit(neg)),test)

def pick(+ref: Bool, +i: Nat, +v: S.Value) ->
  {S.choose(S.bit(ref),S.word(i),v) == Bool.pick(S.Value,ref,S.word(i),v) : S.Value}:
  match ref:
    case True{}: {==}
    case False{}: {==}

def base(+a: Bool, +b: Bool, +neg: Bool, +inside: Bool, +kind: Nat, +i: Nat, +v: S.Value) ->
  {S.choose(reject(a,b,neg,S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(kind)),S.word(7n))),S.word(i),v) ==
   L.base(Bool.or(a,b),neg,inside,Nat.is_eq(kind,7n),i,v) : S.Value}:
  match a b neg inside:
    case True{} _ True{} _: {==}
    case True{} _ False{} False{}: {==}
    case True{} _ False{} True{}: pick(Nat.is_eq(kind,7n),i,v)
    case False{} True{} True{} _: {==}
    case False{} True{} False{} False{}: {==}
    case False{} True{} False{} True{}: pick(Nat.is_eq(kind,7n),i,v)
    case False{} False{} _ _: {==}

def test(+row: S.Value, ys: List<&2,List<&2,Nat>>) -> S.Value:
  +tag = S.widen32(S.member(row,2n))
  +id = S.member(row,10n)
  wrong = S.binary(S.And{},S.Exact{},S.binary(S.Ne{},S.Exact{},tag,S.word(21n)),S.binary(S.Ne{},S.Exact{},tag,S.word(22n)))
  kind = S.apply(~S.column,S.table(ys),S.apply(~S.pair,S.widen32(id),S.word(0n)))
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},wrong,S.binary(S.SignedLt32{},S.Exact{},id,S.word(0n))),
    S.binary(S.Eq{},S.Exact{},kind,S.word(7n)))

def inspect(+inside: Bool, +row: List<&2,Nat>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value) ->
  {S.bind(S.within(inside,S.Good{S.Row{row}}),+r => S.choose(test(r,ys),S.word(i),v)) ==
   S.within(inside,L.base(L.place(D.wide(S.cell(row,2n))),Cmp.is_lt(Z.compare32(S.cell(row,10n),0n)),
     Nat.is_lt(D.wide(S.cell(row,10n)),S.rows(ys)),Nat.is_eq(D.value(ys,D.wide(S.cell(row,10n)),0n),7n),i,v)) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +k = D.wide(S.cell(row,2n))
      +id = S.cell(row,10n)
      +t = D.wide(id)
      base(Nat.is_eq(k,21n),Nat.is_eq(k,22n),Cmp.is_lt(Z.compare32(id,0n)),Nat.is_lt(t,S.rows(ys)),D.value(ys,t,0n),i,v)

def check(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, v: S.Value) -> S.Value:
  +j = L.link(xs,i)
  S.bind(S.within(Nat.is_lt(j,S.rows(xs)),S.Good{S.Row{S.row_at(xs,j)}}),+r => S.choose(test(r,ys),S.word(i),v))

def dispatch(unary: Bool, neg: Bool, mul: Bool, flag: Bool, address: Bool, +i: Nat, v: S.Value, other: S.Value) -> S.Value:
  stop = S.choose(S.bit(Bool.not(unary)),S.bit(True{}),S.bit(neg))
  next = S.choose(S.bit(mul),S.bit(flag),S.bit(False{}))
  S.choose(stop,S.word(i),S.choose(next,v,S.choose(S.bit(Bool.not(address)),S.word(i),other)))

def branch(+unary: Bool, +neg: Bool, +mul: Bool, +flag: Bool, +address: Bool, +i: Nat, +v: S.Value, +out: S.Value) ->
  {dispatch(unary,neg,mul,flag,address,i,v,out) == L.branch(unary,neg,Bool.and(mul,flag),address,i,v,out) : S.Value}:
  match unary neg mul flag address:
    case False{} _ _ _ _: {==}
    case True{} True{} _ _ _: {==}
    case True{} False{} False{} _ True{}: {==}
    case True{} False{} False{} _ False{}: {==}
    case True{} False{} True{} False{} True{}: {==}
    case True{} False{} True{} False{} False{}: {==}
    case True{} False{} True{} True{} _: {==}

def visit(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value) -> S.Value:
  +r = S.row_at(xs,i)
  +op = S.cell(r,0n)
  dispatch(Nat.is_eq(D.wide(S.cell(r,2n)),18n),Cmp.is_lt(Z.compare32(S.cell(r,7n),0n)),
    Nat.is_eq(op,23n),Nat.is_ne(Bit.single(34n,S.cell(r,1n)),0n),Nat.is_eq(op,49n),i,v,check(xs,ys,i,v))

def decide(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value) ->
  {visit(xs,ys,i,v) == L.branch(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Cmp.is_lt(Z.compare32(D.value(xs,i,7n),0n)),
    L.synthetic(S.row_at(xs,i)),Nat.is_eq(D.value(xs,i,0n),49n),i,v,L.inspect(xs,ys,i,v)) : S.Value}:
  +j = L.link(xs,i)
  +r = S.row_at(xs,i)
  +unary = Nat.is_eq(D.wide(S.cell(r,2n)),18n)
  +neg = Cmp.is_lt(Z.compare32(S.cell(r,7n),0n))
  +op = S.cell(r,0n)
  +addr = Nat.is_eq(op,49n)
  %inspect(Nat.is_lt(j,S.rows(xs)),S.row_at(xs,j),ys,i,v) :
    {visit(xs,ys,i,v) == L.branch(unary,neg,L.synthetic(r),addr,i,v,_) : S.Value}
  branch(unary,neg,Nat.is_eq(op,23n),Nat.is_ne(Bit.single(34n,S.cell(r,1n)),0n),addr,i,v,check(xs,ys,i,v))

def attempt(+r: S.Value, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +i: Nat, next: @+v:S.Value -> S.Value) -> S.Value:
  +tag = S.widen32(S.member(r,2n))
  +link = S.member(r,7n)
  +op = S.member(r,0n)
  +flag = S.binary(S.BitAnd{64n},S.Exact{},S.member(r,1n),S.power(34n))
  +stop = S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},tag,S.word(18n)),
    S.binary(S.SignedLt32{},S.Exact{},link,S.word(0n)))
  +synth = S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},op,S.word(23n)),
    S.binary(S.Ne{},S.Exact{},flag,S.word(0n)))
  +child = S.apply(~S.index,S.table(xs),S.widen32(link))
  +go = S.bind(S.widen32(link),next)
  S.choose(stop,S.word(i),S.choose(synth,go,S.choose(S.binary(S.Ne{},S.Exact{},op,S.word(49n)),S.word(i),
    S.bind(child,+c => S.choose(test(c,ys),S.word(i),go)))))

def read(+sign: Cmp, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
         next: @+v:S.Value -> S.Value, +out: S.Value, ok: {next(S.word(L.link(xs,i))) == out : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.bind(S.within(inside,S.Good{S.Row{S.row_at(xs,i)}}),+r => attempt(r,xs,ys,i,next)),S.word(i)) ==
   L.start(Cmp.is_lt(sign),inside,i,L.branch(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Cmp.is_lt(Z.compare32(D.value(xs,i,7n),0n)),
     L.synthetic(S.row_at(xs,i)),Nat.is_eq(D.value(xs,i,0n),49n),i,out,L.inspect(xs,ys,i,out))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}:
      %Equal.sym(S.Value,next(S.word(L.link(xs,i))),out,ok) :
        {visit(xs,ys,i,_) == L.branch(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Cmp.is_lt(Z.compare32(D.value(xs,i,7n),0n)),
          L.synthetic(S.row_at(xs,i)),Nat.is_eq(D.value(xs,i,0n),49n),i,out,L.inspect(xs,ys,i,out)) : S.Value}
      decide(xs,ys,i,out)
    case GT{} True{}:
      %Equal.sym(S.Value,next(S.word(L.link(xs,i))),out,ok) :
        {visit(xs,ys,i,_) == L.branch(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Cmp.is_lt(Z.compare32(D.value(xs,i,7n),0n)),
          L.synthetic(S.row_at(xs,i)),Nat.is_eq(D.value(xs,i,0n),49n),i,out,L.inspect(xs,ys,i,out)) : S.Value}
      decide(xs,ys,i,out)

def prove(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +original: Nat, +i: Nat) ->
  {M.walk(n,program(xs,ys),S.word(original),S.word(i)) == L.scan(n,xs,ys,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +j = L.link(xs,i)
      read(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),xs,ys,i,
        +v => M.walk(k,program(xs,ys),S.word(original),v),L.scan(k,xs,ys,j),prove(k,xs,ys,original,j))

def agreement(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,ys,i) == L.result(xs,ys,i) : S.Value}:
  prove(1n+S.rows(xs),xs,ys,i,i)

def field(+place: Bool, +neg: Bool, +inside: Bool, +ref: Bool, +i: Nat, +v: S.Value,
          allowed: A.Truth(Bool.or(neg,inside)), more: H.Total(True{},v)) ->
  H.Total(True{},L.base(place,neg,inside,ref,i,v)):
  match place neg inside ref:
    case False{} _ _ _: (S.Word{i},{==})
    case True{} True{} _ _: (S.Word{i},{==})
    case True{} False{} False{} _: match allowed:
    case True{} False{} True{} True{}: (S.Word{i},{==})
    case True{} False{} True{} False{}: more

def safe(+unary: Bool, +neg: Bool, +synth: Bool, +address: Bool, +i: Nat, +v: S.Value,
         +inside: Bool, +known: Bool, +out: S.Value, ok: A.Truth(Bool.or(neg,Bool.and(inside,known))),
         more: H.Total(True{},v), get: A.Truth(known) -> H.Total(True{},v) -> H.Total(True{},out)) ->
  H.Total(True{},L.branch(unary,neg,synth,address,i,v,S.within(inside,out))):
  match unary neg synth address inside:
    case False{} _ _ _ _: (S.Word{i},{==})
    case True{} True{} _ _ _: (S.Word{i},{==})
    case True{} False{} True{} _ _: more
    case True{} False{} False{} False{} _: (S.Word{i},{==})
    case True{} False{} False{} True{} False{}: match ok:
    case True{} False{} False{} True{} True{}: get(ok,more)

def checked(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value, ok: A.Truth(U.valid(n,xs,ys,L.link(xs,i))), more: H.Total(True{},v)) ->
  H.Total(True{},L.branch(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Cmp.is_lt(Z.compare32(D.value(xs,i,7n),0n)),
    L.synthetic(S.row_at(xs,i)),Nat.is_eq(D.value(xs,i,0n),49n),i,v,L.inspect(xs,ys,i,v))):
  +j = L.link(xs,i)
  +id = D.value(xs,j,10n)
  +place = L.place(D.wide(D.value(xs,j,2n)))
  +neg = Cmp.is_lt(Z.compare32(id,0n))
  +inside = Nat.is_lt(D.wide(id),S.rows(ys))
  +ref = Nat.is_eq(D.value(ys,D.wide(id),0n),7n)
  safe(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Cmp.is_lt(Z.compare32(D.value(xs,i,7n),0n)),
    L.synthetic(S.row_at(xs,i)),Nat.is_eq(D.value(xs,i,0n),49n),i,v,Nat.is_lt(j,S.rows(xs)),U.known(ys,id),
    L.base(place,neg,inside,ref,i,v),U.child(n,xs,ys,D.value(xs,i,7n),ok),more,
    proof => tail => field(place,neg,inside,ref,i,v,proof,tail))

def advance(+neg: Bool, +inside: Bool, +i: Nat, +typed: Bool, +rest: Bool, +v: S.Value,
            ok: A.Truth(Bool.or(neg,Bool.and(inside,Bool.and(typed,rest)))),
            go: A.Truth(rest) -> A.Truth(rest) -> H.Total(True{},v)) ->
  H.Total(True{},L.start(neg,inside,i,v)):
  match neg inside:
    case True{} _: (S.Word{i},{==})
    case False{} False{}: match ok:
    case False{} True{}: U.fork(rest,H.Total(True{},v),U.rest(typed,rest,ok),go)

def finite(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, ok: A.Truth(U.valid(n,xs,ys,i))) ->
  H.Total(True{},L.scan(n,xs,ys,i)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +j = L.link(xs,i)
      +v = L.scan(k,xs,ys,j)
      +typed = S.child_valid(S.DirectChild{},ys,D.wide(D.value(xs,i,10n)))
      advance(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),i,typed,U.valid(k,xs,ys,j),
        L.branch(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Cmp.is_lt(Z.compare32(D.value(xs,i,7n),0n)),
          L.synthetic(S.row_at(xs,i)),Nat.is_eq(D.value(xs,i,0n),49n),i,v,L.inspect(xs,ys,i,v)),
        ok,path => tail => checked(k,xs,ys,i,v,path,finite(k,xs,ys,j,tail)))
