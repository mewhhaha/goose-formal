import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as Bit
import ./Cursor32.bend as D
import ./Guard.bend as G
import ./Model.bend as M
import ./WideCast.bend as L
import ./IndexKey.bend as K
import ./IndexKeySource.bend as P

# Both loops return a word or a fault. A binding of the result then
# has the same meaning as the continuation in the specification.
def Shape(v: S.Value) -> Type:
  match v:
    case S.Fault{}: Unit
    case S.Good{S.Word{_}}: Unit
    case _: Empty

def pick(b: Bool, +x: S.Value, +y: S.Value, p: Shape(x), q: Shape(y)) -> Shape(Bool.pick(S.Value,b,x,y)):
  match b:
    case True{}: p
    case False{}: q

def within(b: Bool, +x: S.Value, p: Shape(x)) -> Shape(S.within(b,x)):
  match b:
    case True{}: p
    case False{}: Unit{}

def decided(+dn: Bool, +sn: Bool, +di: Bool, +si: Bool, +a: Bool, +b: Bool, +w: Bool, +i: Nat, +v: S.Value, p: Shape(v)) ->
  Shape(L.decide(dn,sn,di,si,a,b,w,i,v)):
  +x3 = Bool.pick(S.Value,Bool.and(b,w),v,S.word(i))
  +x2 = S.within(si,x3)
  +x1 = Bool.pick(S.Value,a,x2,S.word(i))
  pick(Bool.or(dn,sn),S.word(i),S.within(di,x1),Unit{},within(di,x1,pick(a,x2,S.word(i),
    within(si,x3,pick(Bool.and(b,w),v,S.word(i),p,Unit{})),Unit{})))

def cast(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> Shape(L.scan(n,xs,ys,i)):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      +j = L.link(xs,i)
      +dst = D.value(xs,i,10n)
      +src = D.value(xs,j,10n)
      +d = D.wide(dst)
      +s = D.wide(src)
      +v = L.types(ys,dst,src,i,L.scan(k,xs,ys,j))
      +inner = S.within(Nat.is_lt(j,S.rows(xs)),v)
      +go = Bool.and(Nat.is_eq(D.wide(D.value(xs,i,2n)),45n),Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,i,7n),0n))))
      +row = Bool.pick(S.Value,go,inner,S.word(i))
      pick(Cmp.is_lt(Z.compare(i,0n)),S.word(i),S.within(Nat.is_lt(i,S.rows(xs)),row),Unit{},
        within(Nat.is_lt(i,S.rows(xs)),row,pick(go,inner,S.word(i),within(Nat.is_lt(j,S.rows(xs)),v,
          decided(Cmp.is_lt(Z.compare32(dst,0n)),Cmp.is_lt(Z.compare32(src,0n)),
            Nat.is_lt(d,S.rows(ys)),Nat.is_lt(s,S.rows(ys)),Nat.is_eq(D.value(ys,d,0n),3n),Nat.is_eq(D.value(ys,s,0n),3n),
            L.cast(ys,d,s),i,L.scan(k,xs,ys,j),cast(k,xs,ys,j))),Unit{})))

def deref(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> Shape(K.unwrap(n,xs,i)):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      +go = Bool.and(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Nat.is_eq(D.value(xs,i,0n),23n))
      +v = K.unwrap(k,xs,L.link(xs,i))
      +row = Bool.pick(S.Value,go,v,S.word(i))
      pick(Cmp.is_lt(Z.compare(i,0n)),S.word(i),S.within(Nat.is_lt(i,S.rows(xs)),row),Unit{},
        within(Nat.is_lt(i,S.rows(xs)),row,pick(go,v,S.word(i),deref(k,xs,L.link(xs,i)),Unit{})))

def bound(v: S.Value, f: @+v:S.Value -> S.Value, g: @+i:Nat -> S.Value, p: Shape(v),
          ok: @+i:Nat -> {f(S.word(i)) == g(i) : S.Value}) -> {S.bind(v,f) == K.then(v,g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Word{i}}: ok(i)
    case S.Good{S.Bit{_}}: match p:
    case S.Good{S.Limit{_,_}}: match p:
    case S.Good{S.Power{_}}: match p:
    case S.Good{S.Flags{_}}: match p:
    case S.Good{S.Int{_,_}}: match p:
    case S.Good{S.Float{_,_}}: match p:
    case S.Good{S.View{_,_,_}}: match p:
    case S.Good{S.Pair{_,_}}: match p:
    case S.Good{S.Buffer{_,_}}: match p:
    case S.Good{S.Table{_}}: match p:
    case S.Good{S.Row{_}}: match p:
    case S.Good{S.PendingRow{_}}: match p:
    case S.Good{S.EmptyRecord{}}: match p:
    case S.Good{S.Field{_,_,_}}: match p:

def missed(b: S.Value) -> S.Value:
  S.bind(S.update(S.boundary(True{},0n),b,41n),+v => S.apply(~S.pair,S.bit(False{}),v))

def found(key: S.Value, field: S.Value, ref: S.Value, b: S.Value) -> S.Value:
  S.bind(S.update(key,b,41n),+u => S.bind(S.update(field,u,42n),+v => S.bind(S.update(ref,v,43n),+w =>
    S.apply(~S.pair,S.bit(True{}),w))))

def state(a: Nat, b: Nat, c: Bool) -> S.Value:
  K.record(S.word(a),S.word(b),S.bit(c))

def kinded(+sign: Cmp, +inside: Bool, +kind: Nat, +a: Nat, +b: Nat, +c: Bool, +s: Nat, +f: Nat) ->
  {found(S.word(s),S.word(f),S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(sign)),
      S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(kind)),S.word(7n))),state(a,b,c)) ==
   K.reference(Cmp.is_lt(sign),inside,Nat.is_eq(kind,7n),s,f) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case EQ{} True{}: {==}
    case GT{} False{}: {==}
    case GT{} True{}: {==}

def chosen(+b: Bool, +x: S.Value, +y: S.Value) ->
  {S.choose(S.bit(b),x,y) == Bool.pick(S.Value,b,x,y) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

# A key that opt_index_safe accepts has rows in both tables.
def owned(+lo: Cmp, +hi: Cmp, +a: Bool, +sf: Bool, +last: Cmp, +b: Bool, +ff: Nat, +stable: Bool, +ty: Nat,
          go: @+v:S.Value -> S.Value, +miss: S.Value, p: G.Covered(a,lo,hi), q: G.Covered(b,lo,last)) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.bit(K.accepted(Cmp.is_lt(lo),Cmp.is_ge(hi),sf,Cmp.is_lt(last),stable)),
      S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{32n},S.Exact{},S.within(b,S.word(ff)),S.word(2n)),S.word(0n))),
      S.bind(S.within(a,S.word(ty)),go),miss) ==
   Bool.pick(S.Value,Bool.and(K.accepted(Cmp.is_lt(lo),Cmp.is_ge(hi),sf,Cmp.is_lt(last),stable),K.clear(32n,ff,2n)),go(S.word(ty)),miss) : S.Value}:
  match lo hi a sf last b stable:
    case LT{} _ _ _ _ _ _: {==}
    case EQ{} EQ{} _ _ _ _ _: {==}
    case EQ{} GT{} _ _ _ _ _: {==}
    case EQ{} LT{} False{} _ _ _ _: match p:
    case EQ{} LT{} True{} False{} _ _ _: {==}
    case EQ{} LT{} True{} True{} EQ{} _ _: {==}
    case EQ{} LT{} True{} True{} GT{} _ _: {==}
    case EQ{} LT{} True{} True{} LT{} False{} _: match q:
    case EQ{} LT{} True{} True{} LT{} True{} False{}: {==}
    case EQ{} LT{} True{} True{} LT{} True{} True{}: chosen(K.clear(32n,ff,2n),go(S.word(ty)),miss)
    case GT{} EQ{} _ _ _ _ _: {==}
    case GT{} GT{} _ _ _ _ _: {==}
    case GT{} LT{} False{} _ _ _ _: match p:
    case GT{} LT{} True{} False{} _ _ _: {==}
    case GT{} LT{} True{} True{} EQ{} _ _: {==}
    case GT{} LT{} True{} True{} GT{} _ _: {==}
    case GT{} LT{} True{} True{} LT{} False{} _: match q:
    case GT{} LT{} True{} True{} LT{} True{} False{}: {==}
    case GT{} LT{} True{} True{} LT{} True{} True{}: chosen(K.clear(32n,ff,2n),go(S.word(ty)),miss)

def refs(+ys: List<&2,List<&2,Nat>>, u: S.Value) -> S.Value:
  +u = u
  S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},u,S.word(0n)),
    S.binary(S.Eq{},S.Exact{},S.apply(~S.column,S.table(ys),S.apply(~S.pair,u,S.word(0n))),S.word(7n)))

# The body of the last successful return, with its test already read.
def root(safe: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
         +a: Nat, +b: Nat, +c: Bool, +f: Nat, +s: Nat) -> S.Value:
  S.choose(S.binary(S.And{},S.Exact{},safe,
      S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{32n},S.Exact{},D.seed(fs,s,0n),S.word(2n)),S.word(0n))),
    S.bind(D.seed(zs,s,1n),+u => found(S.word(s),S.word(f),refs(ys,u),state(a,b,c))),missed(state(a,b,c)))

def rooted(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
           +a: Nat, +b: Nat, +c: Bool, +f: Nat, +s: Nat) ->
  {root(M.callee1(P.program(xs,ys,zs),P.facts(fs),S.word(s)),xs,ys,zs,fs,a,b,c,f,s) ==
   Bool.pick(S.Value,Bool.and(K.safe(zs,fs,s),K.clear(32n,D.value(fs,s,0n),2n)),K.typed(ys,D.value(zs,s,1n),s,f),K.miss(b,c)) : S.Value}:
  +u = D.value(zs,s,1n)
  %Equal.sym(S.Value,M.callee1(P.program(xs,ys,zs),P.facts(fs),S.word(s)),S.bit(K.safe(zs,fs,s)),P.symbol(xs,ys,zs,fs,s)) :
    {root(_,xs,ys,zs,fs,a,b,c,f,s) ==
     Bool.pick(S.Value,Bool.and(K.safe(zs,fs,s),K.clear(32n,D.value(fs,s,0n),2n)),K.typed(ys,u,s,f),K.miss(b,c)) : S.Value}
  %kinded(Z.compare(u,0n),Nat.is_lt(u,S.rows(ys)),D.value(ys,u,0n),a,b,c,s,f) :
    {root(S.bit(K.safe(zs,fs,s)),xs,ys,zs,fs,a,b,c,f,s) ==
     Bool.pick(S.Value,Bool.and(K.safe(zs,fs,s),K.clear(32n,D.value(fs,s,0n),2n)),_,K.miss(b,c)) : S.Value}
  owned(Z.compare(s,0n),Z.compare(s,S.rows(zs)),Nat.is_lt(s,S.rows(zs)),K.clear(64n,D.value(zs,s,5n),130n),
    Z.compare(s,S.rows(fs)),Nat.is_lt(s,S.rows(fs)),D.value(fs,s,0n),K.clear(32n,D.value(fs,s,0n),4n),u,
    +v => found(S.word(s),S.word(f),refs(ys,v),state(a,b,c)),K.miss(b,c),
    G.covered(s,S.rows(zs)),G.covered(s,S.rows(fs)))

def named(+kind: Bool, +sym: Cmp, +fixed: Bool, +go: S.Value, +hit: S.Value, +miss: S.Value,
          ok: {go == Bool.pick(S.Value,fixed,hit,miss) : S.Value}) ->
  {S.choose(S.choose(S.bit(kind),S.bit(Cmp.is_ge(sym)),S.bit(False{})),go,miss) ==
   Bool.pick(S.Value,Bool.and(Bool.and(kind,Bool.not(Cmp.is_lt(sym))),fixed),hit,miss) : S.Value}:
  match kind sym:
    case False{} _: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: ok
    case True{} GT{}: ok

# A member base is read three times, once for each condition.
def reached(+sign: Cmp, +inside: Bool, +kind: Nat, +sym: Nat, +fixed: Bool, go: @+v:S.Value -> S.Value, +hit: S.Value, +miss: S.Value,
            ok: {go(S.word(sym)) == Bool.pick(S.Value,fixed,hit,miss) : S.Value}) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(sign)),S.binary(S.Eq{},S.Exact{},S.widen32(S.within(inside,S.word(kind))),S.word(17n))),
      S.binary(S.SignedGe32{},S.Exact{},S.within(inside,S.word(sym)),S.word(0n))),S.bind(S.within(inside,S.word(sym)),go),miss) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),miss,S.within(inside,
     Bool.pick(S.Value,Bool.and(Bool.and(Nat.is_eq(D.wide(kind),17n),Bool.not(Cmp.is_lt(Z.compare32(sym,0n)))),fixed),hit,miss))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: named(Nat.is_eq(D.wide(kind),17n),Z.compare32(sym,0n),fixed,go(S.word(sym)),hit,miss,ok)
    case GT{} True{}: named(Nat.is_eq(D.wide(kind),17n),Z.compare32(sym,0n),fixed,go(S.word(sym)),hit,miss,ok)

# The code after a base name binds its symbol.
def stem(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
         +a: Nat, +b: Nat, +c: Bool, +f: S.Value, +u: S.Value) -> S.Value:
  +p = P.program(xs,ys,zs)
  S.choose(S.binary(S.And{},S.Exact{},M.callee1(p,P.facts(fs),S.widen32(u)),
      S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{32n},S.Exact{},S.apply(~S.column,S.table(fs),S.apply(~S.pair,S.widen32(u),S.word(0n))),S.word(2n)),S.word(0n))),
    S.bind(S.apply(~S.column,S.table(zs),S.apply(~S.pair,S.widen32(u),S.word(1n))),+w =>
      found(S.widen32(u),f,refs(ys,w),state(a,b,c))),missed(state(a,b,c)))

# The expression evaluated after the second loop returns node t.
def leaf(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
         +a: Nat, +b: Nat, +c: Bool, +f: S.Value, +t: S.Value) -> S.Value:
  +p = P.program(xs,ys,zs)
  S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},t,S.word(0n)),
      S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.column,S.table(xs),S.apply(~S.pair,t,S.word(2n)))),S.word(17n))),
      S.binary(S.SignedGe32{},S.Exact{},S.apply(~S.column,S.table(xs),S.apply(~S.pair,t,S.word(11n))),S.word(0n))),
    S.bind(S.apply(~S.column,S.table(xs),S.apply(~S.pair,t,S.word(11n))),+u => stem(xs,ys,zs,fs,a,b,c,f,u)),missed(state(a,b,c)))

def leaves(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
           +a: Nat, +b: Nat, +c: Bool, +f: Nat, +t: Nat) ->
  {leaf(xs,ys,zs,fs,a,b,c,S.word(f),S.word(t)) == K.base(xs,ys,zs,fs,b,c,f,t) : S.Value}:
  +sym = D.value(xs,t,11n)
  +s = D.wide(sym)
  reached(Z.compare(t,0n),Nat.is_lt(t,S.rows(xs)),D.value(xs,t,2n),sym,
    Bool.and(K.safe(zs,fs,s),K.clear(32n,D.value(fs,s,0n),2n)),
    +u => stem(xs,ys,zs,fs,a,b,c,S.word(f),u),
    K.typed(ys,D.value(zs,s,1n),s,f),K.miss(b,c),rooted(xs,ys,zs,fs,a,b,c,f,s))

# A name and a member test the same node. Their arms cannot both run.
def tests(+a: Bool, +b: Bool, +sym: Cmp, +child: Cmp, +safe: Bool, +hit: S.Value, +go: S.Value, +out: S.Value, +miss: S.Value,
          ok: {go == out : S.Value}) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(a),S.bit(Cmp.is_ge(sym))),S.bit(safe)),hit,
      S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(b),S.bit(Cmp.is_ge(sym))),S.bit(Cmp.is_ge(child))),go,miss)) ==
   Bool.pick(S.Value,Bool.and(a,Bool.and(Bool.not(Cmp.is_lt(sym)),safe)),hit,
     Bool.pick(S.Value,Bool.and(b,Bool.and(Bool.not(Cmp.is_lt(sym)),Bool.not(Cmp.is_lt(child)))),out,miss)) : S.Value}:
  match a b sym child safe:
    case False{} False{} _ _ _: {==}
    case True{} _ LT{} _ _: {==}
    case False{} True{} LT{} _ _: {==}
    case True{} _ EQ{} _ True{}: {==}
    case True{} False{} EQ{} _ False{}: {==}
    case True{} True{} EQ{} LT{} False{}: {==}
    case True{} True{} EQ{} EQ{} False{}: ok
    case True{} True{} EQ{} GT{} False{}: ok
    case False{} True{} EQ{} LT{} _: {==}
    case False{} True{} EQ{} EQ{} _: ok
    case False{} True{} EQ{} GT{} _: ok
    case True{} _ GT{} _ True{}: {==}
    case True{} False{} GT{} _ False{}: {==}
    case True{} True{} GT{} LT{} False{}: {==}
    case True{} True{} GT{} EQ{} False{}: ok
    case True{} True{} GT{} GT{} False{}: ok
    case False{} True{} GT{} LT{} _: {==}
    case False{} True{} GT{} EQ{} _: ok
    case False{} True{} GT{} GT{} _: ok

def tail(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
         +a: Nat, +b: Nat, +c: Bool, +t: S.Value) -> S.Value:
  +p = P.program(xs,ys,zs)
  S.choose(S.binary(S.SignedLt{},S.Exact{},t,S.word(0n)),missed(state(a,b,c)),
    S.bind(S.apply(~S.column,S.table(xs),S.apply(~S.pair,t,S.word(2n))),+k =>
    S.bind(S.apply(~S.column,S.table(xs),S.apply(~S.pair,t,S.word(11n))),+u =>
      S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.widen32(k),S.word(17n)),
          S.binary(S.SignedGe32{},S.Exact{},u,S.word(0n))),M.callee1(p,P.facts(fs),S.widen32(u))),
        found(S.widen32(u),S.boundary(True{},0n),S.bit(False{}),state(a,b,c)),
        S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.widen32(k),S.word(21n)),
            S.binary(S.SignedGe32{},S.Exact{},u,S.word(0n))),
            S.binary(S.SignedGe32{},S.Exact{},S.apply(~S.column,S.table(xs),S.apply(~S.pair,t,S.word(7n))),S.word(0n))),
          S.bind(M.callee2(p,S.widen32(S.apply(~S.column,S.table(xs),S.apply(~S.pair,t,S.word(7n))))),+v =>
            leaf(xs,ys,zs,fs,a,b,c,S.widen32(u),v)),missed(state(a,b,c)))))))

def opened(+sign: Cmp, +inside: Bool, +xs: List<&2,List<&2,Nat>>, +j: Nat, go: @+k:S.Value -> @+u:S.Value -> @+l:S.Value -> S.Value,
           +out: S.Value, +miss: S.Value, ok: {go(S.word(D.value(xs,j,2n)),S.word(D.value(xs,j,11n)),S.word(D.value(xs,j,7n))) == out : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(sign)),miss,S.bind(S.within(inside,S.word(D.value(xs,j,2n))),+k =>
      S.bind(S.within(inside,S.word(D.value(xs,j,11n))),+u => go(k,u,S.within(inside,S.word(D.value(xs,j,7n))))))) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),miss,S.within(inside,out)) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: ok
    case GT{} True{}: ok

# The value of the tail once the kind, symbol and left link are read.
def row(safe: S.Value, walk: S.Value, +xs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +a: Nat, +j: Nat) -> S.Value:
  +kind = Nat.is_eq(D.wide(D.value(xs,j,2n)),17n)
  +sym = D.value(xs,j,11n)
  +ge = S.bit(Cmp.is_ge(Z.compare32(sym,0n)))
  S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(kind),ge),safe),
      found(S.word(D.wide(sym)),S.boundary(True{},0n),S.bit(False{}),state(a,b,c)),
    S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(Nat.is_eq(D.wide(D.value(xs,j,2n)),21n)),ge),
        S.bit(Cmp.is_ge(Z.compare32(D.value(xs,j,7n),0n)))),walk,missed(state(a,b,c))))

def inner(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +j: Nat) ->
  {row(M.callee1(P.program(xs,ys,zs),P.facts(fs),S.word(D.wide(D.value(xs,j,11n)))),
      S.bind(M.callee2(P.program(xs,ys,zs),S.word(L.link(xs,j))),+v => leaf(xs,ys,zs,fs,a,b,c,S.word(D.wide(D.value(xs,j,11n))),v)),
      xs,b,c,a,j) ==
   Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(D.value(xs,j,2n)),17n),Bool.and(Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,11n),0n))),
       K.safe(zs,fs,D.wide(D.value(xs,j,11n))))),K.hit(D.wide(D.value(xs,j,11n)),S.boundary(True{},0n),S.bit(False{})),
     Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(D.value(xs,j,2n)),21n),Bool.and(Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,11n),0n))),
         Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,7n),0n))))),
       K.then(K.unwrap(1n+S.rows(xs),xs,L.link(xs,j)),+t => K.base(xs,ys,zs,fs,b,c,D.wide(D.value(xs,j,11n)),t)),K.miss(b,c))) : S.Value}:
  +sym = D.value(xs,j,11n)
  +s = D.wide(sym)
  +t = L.link(xs,j)
  +k = S.visits(S.table(xs))
  +safe = K.safe(zs,fs,s)
  +walk = S.bind(K.unwrap(k,xs,t),+v => leaf(xs,ys,zs,fs,a,b,c,S.word(s),v))
  +out = K.then(K.unwrap(k,xs,t),+u => K.base(xs,ys,zs,fs,b,c,s,u))
  +goal = Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(D.value(xs,j,2n)),17n),Bool.and(Bool.not(Cmp.is_lt(Z.compare32(sym,0n))),safe)),
      K.hit(s,S.boundary(True{},0n),S.bit(False{})),
     Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(D.value(xs,j,2n)),21n),Bool.and(Bool.not(Cmp.is_lt(Z.compare32(sym,0n))),
         Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,7n),0n))))),out,K.miss(b,c)))
  %Equal.sym(S.Value,M.callee1(P.program(xs,ys,zs),P.facts(fs),S.word(s)),S.bit(safe),P.symbol(xs,ys,zs,fs,s)) :
    {row(_,S.bind(M.callee2(P.program(xs,ys,zs),S.word(t)),+v => leaf(xs,ys,zs,fs,a,b,c,S.word(s),v)),xs,b,c,a,j) == goal : S.Value}
  %Equal.sym(S.Value,M.walk1(k,P.program(xs,ys,zs),S.word(t),S.word(t)),K.unwrap(k,xs,t),P.derefs(k,xs,ys,zs,t,t)) :
    {row(S.bit(safe),S.bind(_,+v => leaf(xs,ys,zs,fs,a,b,c,S.word(s),v)),xs,b,c,a,j) == goal : S.Value}
  tests(Nat.is_eq(D.wide(D.value(xs,j,2n)),17n),Nat.is_eq(D.wide(D.value(xs,j,2n)),21n),Z.compare32(sym,0n),Z.compare32(D.value(xs,j,7n),0n),
    safe,K.hit(s,S.boundary(True{},0n),S.bit(False{})),walk,out,K.miss(b,c),
    bound(K.unwrap(k,xs,t),+v => leaf(xs,ys,zs,fs,a,b,c,S.word(s),v),+u => K.base(xs,ys,zs,fs,b,c,s,u),deref(k,xs,t),
      +u => leaves(xs,ys,zs,fs,a,b,c,s,u)))

def keyed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +a: Nat, +b: Nat, +c: Bool, +j: Nat) ->
  {tail(xs,ys,zs,fs,a,b,c,S.word(j)) == K.key(xs,ys,zs,fs,b,c,j) : S.Value}:
  opened(Z.compare(j,0n),Nat.is_lt(j,S.rows(xs)),xs,j,
    +k => +u => +l =>
      S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.widen32(k),S.word(17n)),
          S.binary(S.SignedGe32{},S.Exact{},u,S.word(0n))),M.callee1(P.program(xs,ys,zs),P.facts(fs),S.widen32(u))),
        found(S.widen32(u),S.boundary(True{},0n),S.bit(False{}),state(a,b,c)),
        S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.widen32(k),S.word(21n)),
            S.binary(S.SignedGe32{},S.Exact{},u,S.word(0n))),S.binary(S.SignedGe32{},S.Exact{},l,S.word(0n))),
          S.bind(M.callee2(P.program(xs,ys,zs),S.widen32(l)),+v => leaf(xs,ys,zs,fs,a,b,c,S.widen32(u),v)),missed(state(a,b,c)))),
    Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(D.value(xs,j,2n)),17n),Bool.and(Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,11n),0n))),
       K.safe(zs,fs,D.wide(D.value(xs,j,11n))))),K.hit(D.wide(D.value(xs,j,11n)),S.boundary(True{},0n),S.bit(False{})),
     Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(D.value(xs,j,2n)),21n),Bool.and(Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,11n),0n))),
         Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,7n),0n))))),
       K.then(K.unwrap(1n+S.rows(xs),xs,L.link(xs,j)),+t => K.base(xs,ys,zs,fs,b,c,D.wide(D.value(xs,j,11n)),t)),K.miss(b,c))),
    K.miss(b,c),inner(xs,ys,zs,fs,a,b,c,j))

def joined(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
           +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {S.bind(L.scan(S.visits(S.table(xs)),xs,ys,i),+v => tail(xs,ys,zs,fs,a,b,c,v)) == K.result(xs,ys,zs,fs,b,c,i) : S.Value}:
  +n = S.visits(S.table(xs))
  bound(L.scan(n,xs,ys,i),+v => tail(xs,ys,zs,fs,a,b,c,v),+j => K.key(xs,ys,zs,fs,b,c,j),cast(n,xs,ys,i),
    +j => keyed(xs,ys,zs,fs,a,b,c,j))

def agreement(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
              +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {M.run(xs,ys,zs,fs,a,b,c,i) == K.result(xs,ys,zs,fs,b,c,i) : S.Value}:
  +n = S.visits(S.table(xs))
  %Equal.sym(S.Value,M.walk3(n,P.program(xs,ys,zs),S.word(i),S.word(i)),L.scan(n,xs,ys,i),P.casts(n,xs,ys,zs,i,i)) :
    {S.bind(_,+v => tail(xs,ys,zs,fs,a,b,c,v)) == K.result(xs,ys,zs,fs,b,c,i) : S.Value}
  joined(xs,ys,zs,fs,a,b,c,i)
