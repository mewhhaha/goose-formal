import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Model.bend as M
import ./WideCast.bend as L
import ./IndexKey.bend as K
import ./Unwrap.bend as U
import ./ArrayPath.bend as A

def program(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.put(11n,S.table(zs),S.blank())))

def facts(fs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(0n,S.table(fs),S.blank())

def state(a: Nat, b: Nat, c: Bool) -> S.Value:
  A.record(S.word(a),S.word(b),S.bit(c))

def derefs(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +original: Nat, +i: Nat) ->
  {M.walk1(n,program(xs,ys,zs),S.word(original),S.word(i)) == K.unwrap(n,xs,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +j = L.link(xs,i)
      U.visit(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),D.value(xs,i,2n),D.value(xs,i,0n),D.value(xs,i,7n),i,
        +v => M.walk1(k,program(xs,ys,zs),S.word(original),v),K.unwrap(k,xs,j),derefs(k,xs,ys,zs,original,j))

def missed(v: S.Value) -> S.Value:
  S.bind(S.update(S.boundary(True{},0n),v,36n),+w => S.apply(~S.pair,S.bit(False{}),w))

def found(sym: S.Value, field: S.Value, imm: S.Value, v: S.Value) -> S.Value:
  S.bind(S.update(sym,v,36n),+u => S.bind(S.update(field,u,37n),+w => S.bind(S.update(imm,w,38n),+x =>
    S.apply(~S.pair,S.bit(True{}),x))))

def both(x: S.Value, y: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},x,y)

def zero64(x: S.Value, +mask: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},x,S.word(mask)),S.word(0n))

def zero32(x: S.Value, +mask: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{32n},S.Exact{},x,S.word(mask)),S.word(0n))

# The last field is a conjunction of five tests. Reads after a failed
# test are not evaluated.
def constant(+slice: Bool, +below: Bool, +fact: Bool, +ff: Nat, +s: Nat, +a: Nat, +b: Nat, +c: Bool) ->
  {found(S.word(s),S.boundary(True{},0n),both(both(S.bit(slice),S.bit(below)),zero32(S.within(fact,S.word(ff)),6n)),state(a,b,c)) ==
   A.constant(slice,below,fact,K.clear(32n,ff,6n),s) : S.Value}:
  match slice below fact:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def typed(+fixed: Bool, +sign: Cmp, +inside: Bool, +ty: Nat, +below: Bool, +fact: Bool, +ff: Nat, +s: Nat, +a: Nat, +b: Nat, +c: Bool) ->
  {found(S.word(s),S.boundary(True{},0n),both(both(both(both(S.bit(fixed),S.bit(Cmp.is_ge(sign))),
      S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(ty)),S.word(6n))),S.bit(below)),zero32(S.within(fact,S.word(ff)),6n)),state(a,b,c)) ==
   A.typed(fixed,Cmp.is_lt(sign),inside,Nat.is_eq(ty,6n),below,fact,K.clear(32n,ff,6n),s) : S.Value}:
  match fixed sign inside:
    case False{} _ _: {==}
    case True{} LT{} _: {==}
    case True{} EQ{} False{}: {==}
    case True{} GT{} False{}: {==}
    case True{} EQ{} True{}: constant(Nat.is_eq(ty,6n),below,fact,ff,s,a,b,c)
    case True{} GT{} True{}: constant(Nat.is_eq(ty,6n),below,fact,ff,s,a,b,c)

def col(+t: List<&2,List<&2,Nat>>, +i: S.Value, +k: Nat) -> S.Value:
  S.apply(~S.column,S.table(t),S.apply(~S.pair,i,S.word(k)))

def naming(+ys: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +s: Nat, +a: Nat, +b: Nat, +c: Bool, fl: S.Value, ty: S.Value) -> S.Value:
  S.bind(fl,+x => S.bind(ty,+u => found(S.word(s),S.boundary(True{},0n),
    both(both(both(both(zero64(x,10n),S.binary(S.SignedGe{},S.Exact{},u,S.word(0n))),
      S.binary(S.Eq{},S.Exact{},col(ys,u,0n),S.word(6n))),S.binary(S.SignedLt{},S.Exact{},S.word(s),S.length(S.table(fs)))),
      zero32(col(fs,S.word(s),0n),6n)),state(a,b,c))))

def reads(+inside: Bool, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +s: Nat, +a: Nat, +b: Nat, +c: Bool) ->
  {naming(ys,fs,s,a,b,c,S.within(inside,S.word(D.value(zs,s,5n))),S.within(inside,S.word(D.value(zs,s,1n)))) ==
   S.within(inside,A.typed(K.clear(64n,D.value(zs,s,5n),10n),Cmp.is_lt(Z.compare(D.value(zs,s,1n),0n)),Nat.is_lt(D.value(zs,s,1n),S.rows(ys)),
     Nat.is_eq(D.value(ys,D.value(zs,s,1n),0n),6n),Cmp.is_lt(Z.compare(s,S.rows(fs))),Nat.is_lt(s,S.rows(fs)),K.clear(32n,D.value(fs,s,0n),6n),s)) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +u = D.value(zs,s,1n)
      typed(K.clear(64n,D.value(zs,s,5n),10n),Z.compare(u,0n),Nat.is_lt(u,S.rows(ys)),D.value(ys,u,0n),
        Cmp.is_lt(Z.compare(s,S.rows(fs))),Nat.is_lt(s,S.rows(fs)),D.value(fs,s,0n),s,a,b,c)

# The base symbol of a member.
def last(+local: Bool, +sign: Cmp, +s: Nat, +f: Nat, +a: Nat, +b: Nat, +c: Bool) ->
  {S.choose(both(S.bit(local),S.bit(Cmp.is_ge(sign))),found(S.word(s),S.word(f),S.bit(False{}),state(a,b,c)),missed(state(a,b,c))) ==
   A.owned(local,Cmp.is_lt(sign),s,f,b,c) : S.Value}:
  match local sign:
    case False{} _: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

def middle(+stable: Bool, +inside: Bool, +sf: Nat, +ty: Nat, +s: Nat, +f: Nat, +a: Nat, +b: Nat, +c: Bool) ->
  {S.choose(both(both(S.bit(stable),zero64(S.within(inside,S.word(sf)),2n)),
      S.binary(S.SignedGe{},S.Exact{},S.within(inside,S.word(ty)),S.word(0n))),found(S.word(s),S.word(f),S.bit(False{}),state(a,b,c)),missed(state(a,b,c))) ==
   Bool.pick(S.Value,stable,S.within(inside,A.owned(K.clear(64n,sf,2n),Cmp.is_lt(Z.compare(ty,0n)),s,f,b,c)),A.miss(b,c)) : S.Value}:
  match stable inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: last(K.clear(64n,sf,2n),Z.compare(ty,0n),s,f,a,b,c)

def first(+below: Bool, +fact: Bool, +ff: Nat, +inside: Bool, +sf: Nat, +ty: Nat, +s: Nat, +f: Nat, +a: Nat, +b: Nat, +c: Bool) ->
  {S.choose(both(both(both(S.bit(below),zero32(S.within(fact,S.word(ff)),6n)),zero64(S.within(inside,S.word(sf)),2n)),
      S.binary(S.SignedGe{},S.Exact{},S.within(inside,S.word(ty)),S.word(0n))),found(S.word(s),S.word(f),S.bit(False{}),state(a,b,c)),missed(state(a,b,c))) ==
   A.owner(below,fact,K.clear(32n,ff,6n),inside,K.clear(64n,sf,2n),Cmp.is_lt(Z.compare(ty,0n)),s,f,b,c) : S.Value}:
  match below fact:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: middle(K.clear(32n,ff,6n),inside,sf,ty,s,f,a,b,c)

def tested(+k: Bool, +sym: Cmp, +x: S.Value, +y: S.Value, +miss: S.Value, ok: {x == y : S.Value}) ->
  {S.choose(both(S.bit(k),S.bit(Cmp.is_ge(sym))),x,miss) == Bool.pick(S.Value,A.named(k,sym),y,miss) : S.Value}:
  match k sym:
    case False{} _: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: ok
    case True{} GT{}: ok

# A member base is read three times, once for each condition.
def reached(+sign: Cmp, +inside: Bool, +kind: Nat, +sym: Nat, go: @+v:S.Value -> S.Value, +out: S.Value, +miss: S.Value,
            ok: {go(S.word(sym)) == out : S.Value}) ->
  {S.choose(both(both(S.bit(Cmp.is_ge(sign)),S.binary(S.Eq{},S.Exact{},S.widen32(S.within(inside,S.word(kind))),S.word(17n))),
      S.binary(S.SignedGe32{},S.Exact{},S.within(inside,S.word(sym)),S.word(0n))),S.bind(S.within(inside,S.word(sym)),go),miss) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),miss,S.within(inside,
     Bool.pick(S.Value,A.named(Nat.is_eq(D.wide(kind),17n),Z.compare32(sym,0n)),out,miss))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: tested(Nat.is_eq(D.wide(kind),17n),Z.compare32(sym,0n),go(S.word(sym)),out,miss,ok)
    case GT{} True{}: tested(Nat.is_eq(D.wide(kind),17n),Z.compare32(sym,0n),go(S.word(sym)),out,miss,ok)

def stem(+zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +f: S.Value, +a: Nat, +b: Nat, +c: Bool, +u: S.Value) -> S.Value:
  S.choose(both(both(both(S.binary(S.SignedLt{},S.Exact{},S.widen32(u),S.length(S.table(fs))),zero32(col(fs,S.widen32(u),0n),6n)),
      zero64(col(zs,S.widen32(u),5n),2n)),S.binary(S.SignedGe{},S.Exact{},col(zs,S.widen32(u),1n),S.word(0n))),
    found(S.widen32(u),f,S.bit(False{}),state(a,b,c)),missed(state(a,b,c)))

# The expression evaluated after the second loop returns node t.
def leaf(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +f: S.Value, +a: Nat, +b: Nat, +c: Bool, +t: S.Value) -> S.Value:
  S.choose(both(both(S.binary(S.SignedGe{},S.Exact{},t,S.word(0n)),S.binary(S.Eq{},S.Exact{},S.widen32(col(xs,t,2n)),S.word(17n))),
      S.binary(S.SignedGe32{},S.Exact{},col(xs,t,11n),S.word(0n))),S.bind(col(xs,t,11n),+u => stem(zs,fs,f,a,b,c,u)),missed(state(a,b,c)))

def leaves(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +f: Nat, +a: Nat, +b: Nat, +c: Bool, +t: Nat) ->
  {leaf(xs,zs,fs,S.word(f),a,b,c,S.word(t)) == A.base(xs,zs,fs,f,b,c,t) : S.Value}:
  +sym = D.value(xs,t,11n)
  +s = D.wide(sym)
  reached(Z.compare(t,0n),Nat.is_lt(t,S.rows(xs)),D.value(xs,t,2n),sym,+u => stem(zs,fs,S.word(f),a,b,c,u),
    A.symbol(zs,fs,s,f,b,c),A.miss(b,c),
    first(Cmp.is_lt(Z.compare(s,S.rows(fs))),Nat.is_lt(s,S.rows(fs)),D.value(fs,s,0n),Nat.is_lt(s,S.rows(zs)),D.value(zs,s,5n),D.value(zs,s,1n),s,f,a,b,c))

# A name and a member test the same node. Their arms cannot both run.
def tests(+p: Bool, +q: Bool, +sym: Cmp, +child: Cmp, +x: S.Value, +y: S.Value, +go: S.Value, +out: S.Value, +miss: S.Value,
          one: {x == y : S.Value}, two: {go == out : S.Value}) ->
  {S.choose(both(S.bit(p),S.bit(Cmp.is_ge(sym))),x,S.choose(both(both(S.bit(q),S.bit(Cmp.is_ge(sym))),S.bit(Cmp.is_ge(child))),go,miss)) ==
   Bool.pick(S.Value,A.named(p,sym),y,Bool.pick(S.Value,Bool.and(A.named(q,sym),Bool.not(Cmp.is_lt(child))),out,miss)) : S.Value}:
  match p q sym child:
    case True{} _ EQ{} _: one
    case True{} _ GT{} _: one
    case True{} True{} LT{} _: {==}
    case True{} False{} LT{} _: {==}
    case False{} False{} _ _: {==}
    case False{} True{} LT{} _: {==}
    case False{} True{} EQ{} LT{}: {==}
    case False{} True{} EQ{} EQ{}: two
    case False{} True{} EQ{} GT{}: two
    case False{} True{} GT{} LT{}: {==}
    case False{} True{} GT{} EQ{}: two
    case False{} True{} GT{} GT{}: two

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

# The code after the first loop, for any result of that loop.
def body(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +k: S.Value, +u: S.Value, +l: S.Value) -> S.Value:
  S.choose(both(S.binary(S.Eq{},S.Exact{},S.widen32(k),S.word(17n)),S.binary(S.SignedGe32{},S.Exact{},u,S.word(0n))),
    S.bind(col(zs,S.widen32(u),5n),+x => S.bind(col(zs,S.widen32(u),1n),+w => found(S.widen32(u),S.boundary(True{},0n),
      both(both(both(both(zero64(x,10n),S.binary(S.SignedGe{},S.Exact{},w,S.word(0n))),
        S.binary(S.Eq{},S.Exact{},col(ys,w,0n),S.word(6n))),S.binary(S.SignedLt{},S.Exact{},S.widen32(u),S.length(S.table(fs)))),
        zero32(col(fs,S.widen32(u),0n),6n)),state(a,b,c)))),
    S.choose(both(both(S.binary(S.Eq{},S.Exact{},S.widen32(k),S.word(21n)),S.binary(S.SignedGe32{},S.Exact{},u,S.word(0n))),
        S.binary(S.SignedGe32{},S.Exact{},l,S.word(0n))),
      S.bind(M.callee0(program(xs,ys,zs),S.widen32(l)),+v => leaf(xs,zs,fs,S.widen32(u),a,b,c,v)),missed(state(a,b,c))))

def tail(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +t: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},t,S.word(0n)),missed(state(a,b,c)),
    S.bind(col(xs,t,2n),+k => S.bind(col(xs,t,11n),+u => body(xs,ys,zs,fs,a,b,c,k,u,col(xs,t,7n)))))

def inner(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +j: Nat) ->
  {body(xs,ys,zs,fs,a,b,c,S.word(D.value(xs,j,2n)),S.word(D.value(xs,j,11n)),S.word(D.value(xs,j,7n))) ==
   Bool.pick(S.Value,A.named(Nat.is_eq(D.wide(D.value(xs,j,2n)),17n),Z.compare32(D.value(xs,j,11n),0n)),A.name(ys,zs,fs,D.wide(D.value(xs,j,11n))),
     Bool.pick(S.Value,Bool.and(A.named(Nat.is_eq(D.wide(D.value(xs,j,2n)),21n),Z.compare32(D.value(xs,j,11n),0n)),Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,7n),0n)))),
       K.then(K.unwrap(1n+S.rows(xs),xs,L.link(xs,j)),+t => A.base(xs,zs,fs,D.wide(D.value(xs,j,11n)),b,c,t)),A.miss(b,c))) : S.Value}:
  +s = D.wide(D.value(xs,j,11n))
  +t = L.link(xs,j)
  +n = S.visits(S.table(xs))
  +go = S.bind(K.unwrap(n,xs,t),+v => leaf(xs,zs,fs,S.word(s),a,b,c,v))
  +raw = S.bind(M.callee0(program(xs,ys,zs),S.word(t)),+v => leaf(xs,zs,fs,S.word(s),a,b,c,v))
  +out = K.then(K.unwrap(n,xs,t),+u => A.base(xs,zs,fs,s,b,c,u))
  tests(Nat.is_eq(D.wide(D.value(xs,j,2n)),17n),Nat.is_eq(D.wide(D.value(xs,j,2n)),21n),Z.compare32(D.value(xs,j,11n),0n),Z.compare32(D.value(xs,j,7n),0n),
    naming(ys,fs,s,a,b,c,D.seed(zs,s,5n),D.seed(zs,s,1n)),A.name(ys,zs,fs,s),raw,out,A.miss(b,c),
    reads(Nat.is_lt(s,S.rows(zs)),ys,zs,fs,s,a,b,c),
    Equal.trans(S.Value,raw,go,out,
      %Equal.sym(S.Value,M.walk1(n,program(xs,ys,zs),S.word(t),S.word(t)),K.unwrap(n,xs,t),derefs(n,xs,ys,zs,t,t)) :
        {S.bind(_,+v => leaf(xs,zs,fs,S.word(s),a,b,c,v)) == go : S.Value} {==},
      U.bound(K.unwrap(n,xs,t),+v => leaf(xs,zs,fs,S.word(s),a,b,c,v),+u => A.base(xs,zs,fs,s,b,c,u),U.deref(n,xs,t),+u => leaves(xs,zs,fs,s,a,b,c,u))))

def pathed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +j: Nat) ->
  {tail(xs,ys,zs,fs,a,b,c,S.word(j)) == A.path(xs,ys,zs,fs,b,c,j) : S.Value}:
  +kind = D.wide(D.value(xs,j,2n))
  +sym = Z.compare32(D.value(xs,j,11n),0n)
  +s = D.wide(D.value(xs,j,11n))
  opened(Z.compare(j,0n),Nat.is_lt(j,S.rows(xs)),xs,j,+k => +u => +l => body(xs,ys,zs,fs,a,b,c,k,u,l),
    Bool.pick(S.Value,A.named(Nat.is_eq(kind,17n),sym),A.name(ys,zs,fs,s),
      Bool.pick(S.Value,Bool.and(A.named(Nat.is_eq(kind,21n),sym),Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,7n),0n)))),
        K.then(K.unwrap(1n+S.rows(xs),xs,L.link(xs,j)),+t => A.base(xs,zs,fs,s,b,c,t)),A.miss(b,c))),
    A.miss(b,c),inner(xs,ys,zs,fs,a,b,c,j))

def joined(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {S.bind(K.unwrap(S.visits(S.table(xs)),xs,i),+v => tail(xs,ys,zs,fs,a,b,c,v)) == A.result(xs,ys,zs,fs,b,c,i) : S.Value}:
  +n = S.visits(S.table(xs))
  U.bound(K.unwrap(n,xs,i),+v => tail(xs,ys,zs,fs,a,b,c,v),+j => A.path(xs,ys,zs,fs,b,c,j),U.deref(n,xs,i),+j => pathed(xs,ys,zs,fs,a,b,c,j))

def agreement(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {M.run(xs,ys,zs,fs,a,b,c,i) == A.result(xs,ys,zs,fs,b,c,i) : S.Value}:
  +n = S.visits(S.table(xs))
  %Equal.sym(S.Value,M.walk1(n,program(xs,ys,zs),S.word(i),S.word(i)),K.unwrap(n,xs,i),derefs(n,xs,ys,zs,i,i)) :
    {S.bind(_,+v => tail(xs,ys,zs,fs,a,b,c,v)) == A.result(xs,ys,zs,fs,b,c,i) : S.Value}
  joined(xs,ys,zs,fs,a,b,c,i)
