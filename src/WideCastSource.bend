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
  {G.execute(V.loop(n,bound),env,p) == M.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %translate(k,bound,V.back(env),p) :
        {G.execute(V.loop(1n+k,bound),env,p) == V.round(env,_) : S.Value}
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

def widen(su: S.Value, du: S.Value, +sb: S.Value, +db: S.Value, i: Nat, v: S.Value) -> S.Value:
  +su = su
  +du = du
  same = S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},su,du),S.binary(S.SignedGe{},S.Exact{},db,sb))
  extra = S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},su,S.invert(du)),S.binary(S.SignedGt{},S.Exact{},db,sb))
  S.choose(S.binary(S.Or{},S.Exact{},same,extra),v,S.word(i))

def rule(+su: Bool, +du: Bool, +order: Cmp, +i: Nat, +v: S.Value) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.choose(S.binary(S.Eq{},S.Exact{},S.bit(su),S.bit(du)),S.bit(Cmp.is_ge(order)),S.bit(False{})),
    S.binary(S.And{},S.Exact{},S.choose(S.bit(su),S.bit(Bool.not(du)),S.bit(False{})),S.bit(Cmp.is_gt(order)))),v,S.word(i)) ==
   Bool.pick(S.Value,L.widening(su,du,order),v,S.word(i)) : S.Value}:
  match su du order:
    case True{} True{} LT{}: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}
    case True{} False{} LT{}: {==}
    case True{} False{} EQ{}: {==}
    case True{} False{} GT{}: {==}
    case False{} True{} _: {==}
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}

def flag(value: S.Value) -> S.Value:
  S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},value,S.word(1n)),S.word(0n))

def check(dn: S.Value, sn: S.Value, dk: S.Value, sk: S.Value, df: S.Value, sf: S.Value,
          db: S.Value, sb: S.Value, +i: Nat, v: S.Value) -> S.Value:
  neg = S.binary(S.Or{},S.Exact{},dn,sn)
  wrong = S.binary(S.Or{},S.Exact{},neg,S.binary(S.Ne{},S.Exact{},dk,S.word(3n)))
  stop = S.binary(S.Or{},S.Exact{},wrong,S.binary(S.Ne{},S.Exact{},sk,S.word(3n)))
  S.choose(stop,S.word(i),S.bind(flag(sf),+su => S.bind(flag(df),+du =>
    S.bind(sb,+a => S.bind(db,+b => widen(su,du,a,b,i,v))))))

def inside(+dn: Bool, +sn: Bool, +di: Bool, +si: Bool, +dk: Nat, +sk: Nat, +df: Nat, +sf: Nat,
           +db: Nat, +sb: Nat, +i: Nat, +v: S.Value) -> S.Value:
  check(S.bit(dn),S.bit(sn),S.within(di,S.word(dk)),S.within(si,S.word(sk)),S.within(di,S.word(df)),S.within(si,S.word(sf)),
    S.within(di,S.word(db)),S.within(si,S.word(sb)),i,v)

def ints(+di: Bool, +si: Bool, +a: Bool, +b: Bool, +i: Nat, +wide: Bool, +go: S.Value, +v: S.Value,
         ok: {go == Bool.pick(S.Value,wide,v,S.word(i)) : S.Value}) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.within(di,S.bit(Bool.not(a))),S.within(si,S.bit(Bool.not(b)))),S.word(i),go) ==
   L.decide(False{},False{},di,si,a,b,wide,i,v) : S.Value}:
  match di si a b:
    case False{} _ _ _: {==}
    case True{} _ False{} _: {==}
    case True{} False{} True{} _: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}: ok

def real(+si: Bool, +a: Bool, +sk: Nat, +df: Nat, +sf: Nat, +db: Nat, +sb: Nat, +i: Nat, +v: S.Value) ->
  {S.choose(S.binary(S.Or{},S.Exact{},S.bit(Bool.not(a)),S.binary(S.Ne{},S.Exact{},S.within(si,S.word(sk)),S.word(3n))),S.word(i),
    S.bind(flag(S.within(si,S.word(sf))),+su => S.bind(flag(S.word(df)),+du =>
      S.bind(S.within(si,S.word(sb)),+x => S.bind(S.word(db),+y => widen(su,du,x,y,i,v)))))) ==
   L.decide(False{},False{},True{},si,a,Nat.is_eq(sk,3n),L.widening(L.unsigned(sf),L.unsigned(df),Z.compare(db,sb)),i,v) : S.Value}:
  match si a:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} +d:
      +su = L.unsigned(sf)
      +du = L.unsigned(df)
      +order = Z.compare(db,sb)
      ints(True{},True{},d,Nat.is_eq(sk,3n),i,L.widening(su,du,order),
        widen(S.bit(su),S.bit(du),S.word(sb),S.word(db),i,v),v,rule(su,du,order,i,v))

def decide(+dn: Bool, +sn: Bool, +di: Bool, +si: Bool, +dk: Nat, +sk: Nat, +df: Nat, +sf: Nat,
           +db: Nat, +sb: Nat, +i: Nat, +v: S.Value) ->
  {inside(dn,sn,di,si,dk,sk,df,sf,db,sb,i,v) ==
   L.decide(dn,sn,di,si,Nat.is_eq(dk,3n),Nat.is_eq(sk,3n),L.widening(L.unsigned(sf),L.unsigned(df),Z.compare(db,sb)),i,v) : S.Value}:
  match dn sn di:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} False{}: {==}
    case False{} False{} True{}: real(si,Nat.is_eq(dk,3n),sk,df,sf,db,sb,i,v)

def column(ys: List<&2,List<&2,Nat>>, id: S.Value, key: Nat) -> S.Value:
  S.apply(~S.column,S.table(ys),S.apply(~S.pair,S.widen32(id),S.word(key)))

def attempt(+ys: List<&2,List<&2,Nat>>, +d: S.Value, +s: S.Value, i: Nat, v: S.Value) -> S.Value:
  check(S.binary(S.SignedLt32{},S.Exact{},d,S.word(0n)),S.binary(S.SignedLt32{},S.Exact{},s,S.word(0n)),
    column(ys,d,0n),column(ys,s,0n),column(ys,d,5n),column(ys,s,5n),column(ys,d,2n),column(ys,s,2n),i,v)

def child(+ok: Bool, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +src: Nat, +i: Nat, +v: S.Value) ->
  {S.bind(S.within(ok,S.word(src)),+raw => attempt(ys,S.word(dst),raw,i,v)) ==
   S.within(ok,L.types(ys,dst,src,i,v)) : S.Value}:
  match ok:
    case False{}: {==}
    case True{}:
      +d = D.wide(dst)
      +s = D.wide(src)
      decide(Cmp.is_lt(Z.compare32(dst,0n)),Cmp.is_lt(Z.compare32(src,0n)),
        Nat.is_lt(d,S.rows(ys)),Nat.is_lt(s,S.rows(ys)),D.value(ys,d,0n),D.value(ys,s,0n),
        D.value(ys,d,5n),D.value(ys,s,5n),D.value(ys,d,2n),D.value(ys,s,2n),i,v)

def read_child(+cast: Bool, +sign: Cmp, +i: Nat, +child: S.Value, +out: S.Value, ok: {child == out : S.Value}) ->
  {S.choose(S.choose(S.bit(cast),S.bit(Cmp.is_ge(sign)),S.bit(False{})),child,S.word(i)) ==
   Bool.pick(S.Value,Bool.and(cast,Bool.not(Cmp.is_lt(sign))),out,S.word(i)) : S.Value}:
  match cast sign:
    case False{} _: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: ok
    case True{} GT{}: ok

def visit(+sign: Cmp, +tag: S.Value, +left: S.Value, dst: S.Value, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>,
          +i: Nat, next: @+v:S.Value -> S.Value) -> S.Value:
  cast = S.choose(S.bit(Cmp.is_ge(sign)),S.binary(S.Eq{},S.Exact{},S.widen32(tag),S.word(45n)),S.bit(False{}))
  active = S.binary(S.And{},S.Exact{},cast,S.binary(S.SignedGe32{},S.Exact{},left,S.word(0n)))
  S.choose(active,S.bind(dst,+d => S.bind(column(xs,left,10n),+s =>
    attempt(ys,d,s,i,S.bind(S.widen32(left),next)))),S.word(i))

def positive(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value) ->
  {S.choose(S.choose(S.bit(Nat.is_eq(D.wide(D.value(xs,i,2n)),45n)),S.bit(Cmp.is_ge(Z.compare32(D.value(xs,i,7n),0n))),S.bit(False{})),
    S.bind(D.seed(xs,L.link(xs,i),10n),+s => attempt(ys,S.word(D.value(xs,i,10n)),s,i,v)),S.word(i)) ==
   L.step(False{},True{},Nat.is_eq(D.wide(D.value(xs,i,2n)),45n),Cmp.is_lt(Z.compare32(D.value(xs,i,7n),0n)),
     Nat.is_lt(L.link(xs,i),S.rows(xs)),i,L.types(ys,D.value(xs,i,10n),D.value(xs,L.link(xs,i),10n),i,v)) : S.Value}:
  +j = L.link(xs,i)
  +dst = D.value(xs,i,10n)
  +src = D.value(xs,j,10n)
  +inside = Nat.is_lt(j,S.rows(xs))
  read_child(Nat.is_eq(D.wide(D.value(xs,i,2n)),45n),Z.compare32(D.value(xs,i,7n),0n),i,
    S.bind(D.seed(xs,j,10n),+s => attempt(ys,S.word(dst),s,i,v)),S.within(inside,L.types(ys,dst,src,i,v)),
    child(inside,ys,dst,src,i,v))

def read(+sign: Cmp, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, next: @+v:S.Value -> S.Value, +out: S.Value,
         ok: {next(S.word(L.link(xs,i))) == out : S.Value}) ->
  {visit(sign,S.within(inside,S.word(D.value(xs,i,2n))),S.within(inside,S.word(D.value(xs,i,7n))),
    S.within(inside,S.word(D.value(xs,i,10n))),xs,ys,i,next) ==
   L.step(Cmp.is_lt(sign),inside,Nat.is_eq(D.wide(D.value(xs,i,2n)),45n),Cmp.is_lt(Z.compare32(D.value(xs,i,7n),0n)),
      Nat.is_lt(L.link(xs,i),S.rows(xs)),i,L.types(ys,D.value(xs,i,10n),D.value(xs,L.link(xs,i),10n),i,out)) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}:
      +j = L.link(xs,i)
      +v = next(S.word(j))
      %ok : {S.choose(S.choose(S.bit(Nat.is_eq(D.wide(D.value(xs,i,2n)),45n)),S.bit(Cmp.is_ge(Z.compare32(D.value(xs,i,7n),0n))),S.bit(False{})),
          S.bind(D.seed(xs,j,10n),+s => attempt(ys,S.word(D.value(xs,i,10n)),s,i,v)),S.word(i)) ==
        L.step(False{},True{},Nat.is_eq(D.wide(D.value(xs,i,2n)),45n),Cmp.is_lt(Z.compare32(D.value(xs,i,7n),0n)),
          Nat.is_lt(j,S.rows(xs)),i,L.types(ys,D.value(xs,i,10n),D.value(xs,j,10n),i,_)) : S.Value}
      positive(xs,ys,i,v)
    case GT{} True{}:
      +j = L.link(xs,i)
      +v = next(S.word(j))
      %ok : {S.choose(S.choose(S.bit(Nat.is_eq(D.wide(D.value(xs,i,2n)),45n)),S.bit(Cmp.is_ge(Z.compare32(D.value(xs,i,7n),0n))),S.bit(False{})),
          S.bind(D.seed(xs,j,10n),+s => attempt(ys,S.word(D.value(xs,i,10n)),s,i,v)),S.word(i)) ==
        L.step(False{},True{},Nat.is_eq(D.wide(D.value(xs,i,2n)),45n),Cmp.is_lt(Z.compare32(D.value(xs,i,7n),0n)),
          Nat.is_lt(j,S.rows(xs)),i,L.types(ys,D.value(xs,i,10n),D.value(xs,j,10n),i,_)) : S.Value}
      positive(xs,ys,i,v)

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

def safe(+dn: Bool, +sn: Bool, +di: Bool, +si: Bool, +a: Bool, +b: Bool, +wide: Bool, +i: Nat, +v: S.Value,
         dst: A.Truth(Bool.or(dn,di)), src: A.Truth(Bool.or(sn,si)), more: H.Total(True{},v)) ->
  H.Total(True{},L.decide(dn,sn,di,si,a,b,wide,i,v)):
  match dn sn di si a b wide:
    case True{} _ _ _ _ _ _: (S.Word{i},{==})
    case False{} True{} _ _ _ _ _: (S.Word{i},{==})
    case False{} False{} False{} _ _ _ _: match dst:
    case False{} False{} True{} False{} _ _ _: match src:
    case False{} False{} True{} True{} False{} _ _: (S.Word{i},{==})
    case False{} False{} True{} True{} True{} False{} _: (S.Word{i},{==})
    case False{} False{} True{} True{} True{} True{} False{}: (S.Word{i},{==})
    case False{} False{} True{} True{} True{} True{} True{}: more

def descend(+cast: Bool, +neg: Bool, +inside: Bool, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +src: Nat, +i: Nat, +v: S.Value,
            allow: A.Truth(U.known(ys,dst)), ok: A.Truth(Bool.or(neg,Bool.and(inside,U.known(ys,src)))),
            more: H.Total(True{},v)) ->
  H.Total(True{},L.step(False{},True{},cast,neg,inside,i,L.types(ys,dst,src,i,v))):
  match cast neg inside:
    case False{} _ _: (S.Word{i},{==})
    case True{} True{} _: (S.Word{i},{==})
    case True{} False{} False{}: match ok:
    case True{} False{} True{}:
      +d = D.wide(dst)
      +s = D.wide(src)
      safe(Cmp.is_lt(Z.compare32(dst,0n)),Cmp.is_lt(Z.compare32(src,0n)),Nat.is_lt(d,S.rows(ys)),Nat.is_lt(s,S.rows(ys)),
        Nat.is_eq(D.value(ys,d,0n),3n),Nat.is_eq(D.value(ys,s,0n),3n),L.cast(ys,d,s),i,v,allow,ok,more)

def advance(+neg: Bool, +inside: Bool, +typed: Bool, +rest: Bool, +i: Nat, +v: S.Value,
            ok: A.Truth(Bool.or(neg,Bool.and(inside,Bool.and(typed,rest)))),
            go: A.Truth(typed) -> A.Truth(rest) -> A.Truth(rest) -> H.Total(True{},v)) ->
  H.Total(True{},Bool.pick(S.Value,neg,S.word(i),S.within(inside,v))):
  match neg inside typed:
    case True{} _ _: (S.Word{i},{==})
    case False{} False{} _: match ok:
    case False{} True{} False{}: match ok:
    case False{} True{} True{}: U.fork(rest,H.Total(True{},v),ok,go(Unit{}))

def finite(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, ok: A.Truth(U.valid(n,xs,ys,i))) ->
  H.Total(True{},L.scan(n,xs,ys,i)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +left = D.value(xs,i,7n)
      +j = D.wide(left)
      +dst = D.value(xs,i,10n)
      +src = D.value(xs,j,10n)
      +typed = S.child_valid(S.DirectChild{},ys,D.wide(dst))
      +cast = Nat.is_eq(D.wide(D.value(xs,i,2n)),45n)
      +neg = Cmp.is_lt(Z.compare32(left,0n))
      +child = Nat.is_lt(j,S.rows(xs))
      +v = L.scan(k,xs,ys,j)
      advance(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),typed,U.valid(k,xs,ys,j),i,
        L.step(False{},True{},cast,neg,child,i,L.types(ys,dst,src,i,v)),ok,
        allow => path => tail => descend(cast,neg,child,ys,dst,src,i,v,U.typed(ys,dst,allow),
          U.child(k,xs,ys,left,path),finite(k,xs,ys,j,tail)))
