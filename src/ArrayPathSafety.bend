import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z
import ./Bounds.bend as B
import ./Cursor32.bend as D
import ./Guard.bend as Guard
import ./LinkedGuard.bend as J
import ./WideCast.bend as L
import ./IndexKey.bend as K
import ./Unwrap.bend as U
import ./Token.bend as T
import ./Capture.bend as C
import ./Requires.bend as R
import ./ArrayPath.bend as A

def Total(v: S.Value) -> Type:
  &answer:S.Atom -> {v == S.Good{answer} : S.Value}

def Holds(v: S.Value) -> Type:
  {v == S.bit(True{}) : S.Value}

def gate() -> S.Gate:
  S.Both{S.TagIs{2n,True{},18n},S.TagIs{0n,False{},23n}}

# The endpoint in the entry condition is the node where a walk stops.
def follow(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> {S.follow(n,xs,7n,True{},gate(),i) == K.unwrap(n,xs,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +j = L.link(xs,i)
      %follow(k,xs,j) :
        {S.follow(1n+k,xs,7n,True{},gate(),i) == Bool.pick(S.Value,Cmp.is_lt(Z.compare(i,0n)),S.word(i),S.within(Nat.is_lt(i,S.rows(xs)),
          Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Nat.is_eq(D.value(xs,i,0n),23n)),_,S.word(i)))) : S.Value}
      {==}

def missed(+b: Nat, +c: Bool) -> Total(A.miss(b,c)):
  (S.Pair{S.Bit{False{}},S.Field{36n,S.Limit{True{},0n},S.Field{37n,S.Word{b},S.Field{38n,S.Bit{c},S.EmptyRecord{}}}}},{==})

def named(+s: Nat, +imm: Bool) -> Total(A.whole(s,imm)):
  (S.Pair{S.Bit{True{}},S.Field{36n,S.Word{s},S.Field{37n,S.Limit{True{},0n},S.Field{38n,S.Bit{imm},S.EmptyRecord{}}}}},{==})

def member(+s: Nat, +f: Nat) -> Total(A.hit(s,S.word(f),False{})):
  (S.Pair{S.Bit{True{}},S.Field{36n,S.Word{s},S.Field{37n,S.Word{f},S.Field{38n,S.Bit{False{}},S.EmptyRecord{}}}}},{==})

def fault(+v: S.Value, ok: {S.Fault{} == S.bit(True{}) : S.Value}) -> Total(v):
  Empty.absurd(Total(v),T.yes(S.Fault{},ok))

def no(+v: S.Value, ok: {S.bit(False{}) == S.bit(True{}) : S.Value}) -> Total(v):
  Empty.absurd(Total(v),D.truth(False{},ok))

# A nonnegative 32-bit symbol below the length has a fact.
def fit(+lo: Cmp, +hi: Cmp, +inside: Bool, pos: B.Truth(Bool.not(Cmp.is_lt(lo))), cov: Guard.Covered(inside,lo,hi)) ->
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

def counted(+sym: Nat, +limit: Nat, pos: B.Truth(Bool.not(Cmp.is_lt(Z.compare32(sym,0n))))) ->
  B.Truth(Bool.or(Bool.not(Cmp.is_lt(Z.compare(D.wide(sym),limit))),Nat.is_lt(D.wide(sym),limit))):
  +s = D.wide(sym)
  fit(Z.compare(s,0n),Z.compare(s,limit),Nat.is_lt(s,limit),
    (%J.zero(sym) : B.Truth(Bool.not(Cmp.is_lt(_))) pos),Guard.covered(s,limit))

def constant(+slice: Bool, +below: Bool, +fact: Bool, +stable: Bool, +s: Nat, ok: B.Truth(Bool.or(Bool.not(below),fact))) ->
  Total(A.constant(slice,below,fact,stable,s)):
  match slice below fact:
    case False{} _ _: named(s,False{})
    case True{} False{} _: named(s,False{})
    case True{} True{} False{}: match ok:
    case True{} True{} True{}: named(s,stable)

def both(x: S.Value, y: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},x,y)

def within(+fixed: Bool, +sign: Cmp, +inside: Bool, +slice: Bool, +below: Bool, +fact: Bool, +stable: Bool, +s: Nat,
           fine: B.Truth(Bool.or(Bool.not(below),fact)),
           ok: Holds(S.choose(both(S.bit(fixed),S.bit(Cmp.is_ge(sign))),S.bit(inside),S.bit(True{})))) ->
  Total(A.typed(fixed,Cmp.is_lt(sign),inside,slice,below,fact,stable,s)):
  match fixed sign inside:
    case False{} _ _: named(s,False{})
    case True{} LT{} _: named(s,False{})
    case True{} EQ{} False{}: no(S.Fault{},ok)
    case True{} GT{} False{}: no(S.Fault{},ok)
    case True{} EQ{} True{}: constant(slice,below,fact,stable,s,fine)
    case True{} GT{} True{}: constant(slice,below,fact,stable,s,fine)

def zero(+width: Nat, x: S.Value, +mask: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{width},S.Exact{},x,S.word(mask)),S.word(0n))

def name(+inside: Bool, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +s: Nat, +slice: Bool, +below: Bool, +fact: Bool, +stable: Bool,
         fine: B.Truth(Bool.or(Bool.not(below),fact)),
         ok: Holds(both(S.bit(inside),S.choose(both(zero(64n,S.within(inside,S.word(D.value(zs,s,5n))),10n),
             S.binary(S.SignedGe{},S.Exact{},S.within(inside,S.word(D.value(zs,s,1n))),S.word(0n))),
           S.binary(S.Lt{},S.Exact{},S.within(inside,S.word(D.value(zs,s,1n))),S.length(S.table(ys))),S.bit(True{}))))) ->
  Total(S.within(inside,A.typed(K.clear(64n,D.value(zs,s,5n),10n),Cmp.is_lt(Z.compare(D.value(zs,s,1n),0n)),
    Nat.is_lt(D.value(zs,s,1n),S.rows(ys)),slice,below,fact,stable,s))):
  match inside:
    case False{}: no(S.Fault{},ok)
    case True{}: within(K.clear(64n,D.value(zs,s,5n),10n),Z.compare(D.value(zs,s,1n),0n),Nat.is_lt(D.value(zs,s,1n),S.rows(ys)),
      slice,below,fact,stable,s,fine,ok)

def owned(+local: Bool, +neg: Bool, +s: Nat, +f: Nat, +b: Nat, +c: Bool) -> Total(A.owned(local,neg,s,f,b,c)):
  match local neg:
    case False{} _: missed(b,c)
    case True{} True{}: missed(b,c)
    case True{} False{}: member(s,f)

def inside(+stable: Bool, +inside: Bool, +local: Bool, +neg: Bool, +s: Nat, +f: Nat, +b: Nat, +c: Bool,
           ok: Holds(S.choose(S.bit(stable),S.bit(inside),S.bit(True{})))) ->
  Total(Bool.pick(S.Value,stable,S.within(inside,A.owned(local,neg,s,f,b,c)),A.miss(b,c))):
  match stable inside:
    case False{} _: missed(b,c)
    case True{} False{}: no(S.Fault{},ok)
    case True{} True{}: owned(local,neg,s,f,b,c)

def owner(+below: Bool, +fact: Bool, +ff: Nat, +row: Bool, +local: Bool, +neg: Bool, +s: Nat, +f: Nat, +b: Nat, +c: Bool,
          ok: Holds(S.choose(both(S.bit(below),zero(32n,S.within(fact,S.word(ff)),6n)),S.bit(row),S.bit(True{})))) ->
  Total(A.owner(below,fact,K.clear(32n,ff,6n),row,local,neg,s,f,b,c)):
  match below fact:
    case False{} _: missed(b,c)
    case True{} False{}: fault(S.Fault{},ok)
    case True{} True{}: inside(K.clear(32n,ff,6n),row,local,neg,s,f,b,c,ok)

# Follow the entry condition through one row of the node table.
def tested(+k: Bool, +sym: Cmp, +x: S.Value, +y: S.Value, +v: S.Value, +w: S.Value,
           ok: Holds(S.choose(both(S.bit(k),S.bit(Cmp.is_ge(sym))),x,y)),
           one: B.Truth(Bool.not(Cmp.is_lt(sym))) -> Holds(x) -> Total(v), two: Holds(y) -> Total(w)) ->
  Total(Bool.pick(S.Value,A.named(k,sym),v,w)):
  match k sym:
    case False{} _: two(ok)
    case True{} LT{}: two(ok)
    case True{} EQ{}: one(Unit{},ok)
    case True{} GT{}: one(Unit{},ok)

def child(+k: Bool, +sym: Cmp, +left: Cmp, +x: S.Value, +v: S.Value, +w: S.Value,
          ok: Holds(S.choose(both(both(S.bit(k),S.bit(Cmp.is_ge(sym))),S.bit(Cmp.is_ge(left))),x,S.bit(True{}))),
          one: Holds(x) -> Total(v), two: Total(w)) ->
  Total(Bool.pick(S.Value,Bool.and(A.named(k,sym),Bool.not(Cmp.is_lt(left))),v,w)):
  match k sym left:
    case False{} _ _: two
    case True{} LT{} _: two
    case True{} EQ{} LT{}: two
    case True{} EQ{} EQ{}: one(ok)
    case True{} EQ{} GT{}: one(ok)
    case True{} GT{} LT{}: two
    case True{} GT{} EQ{}: one(ok)
    case True{} GT{} GT{}: one(ok)

def col(+t: List<&2,List<&2,Nat>>, +i: S.Value, +k: Nat) -> S.Value:
  S.apply(~S.column,S.table(t),S.apply(~S.pair,i,S.word(k)))

def kinded(+xs: List<&2,List<&2,Nat>>, +t: S.Value, +k: Nat) -> S.Value:
  both(S.binary(S.Eq{},S.Exact{},S.widen32(col(xs,t,2n)),S.word(k)),S.binary(S.SignedGe32{},S.Exact{},col(xs,t,11n),S.word(0n)))

def rooted(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +t: S.Value) -> S.Value:
  +s = S.widen32(col(xs,t,11n))
  S.choose(S.binary(S.SignedLt{},S.Exact{},t,S.word(0n)),S.bit(True{}),S.choose(kinded(xs,t,17n),
    S.choose(both(S.binary(S.SignedLt{},S.Exact{},s,S.length(S.table(fs))),zero(32n,col(fs,s,0n),6n)),
      S.binary(S.Lt{},S.Exact{},s,S.length(S.table(zs))),S.bit(True{})),S.bit(True{})))

def walked(+xs: List<&2,List<&2,Nat>>, i: S.Value) -> S.Value:
  S.path_end(i,S.table(xs),7n,True{},gate())

def pathed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +t: S.Value) -> S.Value:
  +s = S.widen32(col(xs,t,11n))
  S.choose(S.binary(S.SignedLt{},S.Exact{},t,S.word(0n)),S.bit(True{}),S.choose(kinded(xs,t,17n),
    both(S.binary(S.Lt{},S.Exact{},s,S.length(S.table(zs))),
      S.choose(both(zero(64n,col(zs,s,5n),10n),S.binary(S.SignedGe{},S.Exact{},col(zs,s,1n),S.word(0n))),
        S.binary(S.Lt{},S.Exact{},col(zs,s,1n),S.length(S.table(ys))),S.bit(True{}))),
    S.choose(both(kinded(xs,t,21n),S.binary(S.SignedGe32{},S.Exact{},col(xs,t,7n),S.word(0n))),
      rooted(xs,zs,fs,walked(xs,S.widen32(col(xs,t,7n)))),S.bit(True{}))))

def condition(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {G.eval(R.entry(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}) == pathed(xs,ys,zs,fs,walked(xs,S.word(i))) : S.Value}:
  {==}

# Both tables of conditions, once the row is known to exist.
def ending(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +f: Nat, +b: Nat, +c: Bool, +t: Nat,
           ok: Holds(S.choose(both(S.bit(Nat.is_eq(D.wide(D.value(xs,t,2n)),17n)),S.bit(Cmp.is_ge(Z.compare32(D.value(xs,t,11n),0n)))),
             S.choose(both(S.bit(Cmp.is_lt(Z.compare(D.wide(D.value(xs,t,11n)),S.rows(fs)))),zero(32n,D.seed(fs,D.wide(D.value(xs,t,11n)),0n),6n)),
               S.bit(Nat.is_lt(D.wide(D.value(xs,t,11n)),S.rows(zs))),S.bit(True{})),S.bit(True{})))) ->
  Total(Bool.pick(S.Value,A.named(Nat.is_eq(D.wide(D.value(xs,t,2n)),17n),Z.compare32(D.value(xs,t,11n),0n)),
    A.symbol(zs,fs,D.wide(D.value(xs,t,11n)),f,b,c),A.miss(b,c))):
  +s = D.wide(D.value(xs,t,11n))
  tested(Nat.is_eq(D.wide(D.value(xs,t,2n)),17n),Z.compare32(D.value(xs,t,11n),0n),
    S.choose(both(S.bit(Cmp.is_lt(Z.compare(s,S.rows(fs)))),zero(32n,D.seed(fs,s,0n),6n)),S.bit(Nat.is_lt(s,S.rows(zs))),S.bit(True{})),
    S.bit(True{}),A.symbol(zs,fs,s,f,b,c),A.miss(b,c),ok,
    pos => yes => owner(Cmp.is_lt(Z.compare(s,S.rows(fs))),Nat.is_lt(s,S.rows(fs)),D.value(fs,s,0n),Nat.is_lt(s,S.rows(zs)),
      K.clear(64n,D.value(zs,s,5n),2n),Cmp.is_lt(Z.compare(D.value(zs,s,1n),0n)),s,f,b,c,yes),yes => missed(b,c))

# A condition that reads a missing row faults, so it does not hold.
def read(+sign: Cmp, +row: Bool, +kind: Nat, +sym: Nat, +left: Nat, test: @+k:S.Value -> @+u:S.Value -> @+l:S.Value -> S.Value, +b: Nat, +c: Bool, +out: S.Value,
         none: {test(S.Fault{},S.Fault{},S.Fault{}) == S.Fault{} : S.Value},
         ok: Holds(S.choose(S.bit(Cmp.is_lt(sign)),S.bit(True{}),test(S.within(row,S.word(kind)),S.within(row,S.word(sym)),S.within(row,S.word(left))))),
         go: Holds(test(S.word(kind),S.word(sym),S.word(left))) -> Total(out)) ->
  Total(Bool.pick(S.Value,Cmp.is_lt(sign),A.miss(b,c),S.within(row,out))):
  match sign row:
    case LT{} _: missed(b,c)
    case EQ{} False{}: fault(S.Fault{},Equal.trans(S.Value,S.Fault{},test(S.Fault{},S.Fault{},S.Fault{}),S.bit(True{}),Equal.sym(S.Value,test(S.Fault{},S.Fault{},S.Fault{}),S.Fault{},none),ok))
    case GT{} False{}: fault(S.Fault{},Equal.trans(S.Value,S.Fault{},test(S.Fault{},S.Fault{},S.Fault{}),S.bit(True{}),Equal.sym(S.Value,test(S.Fault{},S.Fault{},S.Fault{}),S.Fault{},none),ok))
    case EQ{} True{}: go(ok)
    case GT{} True{}: go(ok)

def kinds(+k: S.Value, +u: S.Value, +tag: Nat) -> S.Value:
  both(S.binary(S.Eq{},S.Exact{},S.widen32(k),S.word(tag)),S.binary(S.SignedGe32{},S.Exact{},u,S.word(0n)))

def base(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +f: Nat, +b: Nat, +c: Bool, +t: Nat, ok: Holds(rooted(xs,zs,fs,S.word(t)))) -> Total(A.base(xs,zs,fs,f,b,c,t)):
  read(Z.compare(t,0n),Nat.is_lt(t,S.rows(xs)),D.value(xs,t,2n),D.value(xs,t,11n),0n,
    +k => +u => +l => S.choose(kinds(k,u,17n),
      S.choose(both(S.binary(S.SignedLt{},S.Exact{},S.widen32(u),S.length(S.table(fs))),zero(32n,col(fs,S.widen32(u),0n),6n)),
        S.binary(S.Lt{},S.Exact{},S.widen32(u),S.length(S.table(zs))),S.bit(True{})),S.bit(True{})),b,c,
    Bool.pick(S.Value,A.named(Nat.is_eq(D.wide(D.value(xs,t,2n)),17n),Z.compare32(D.value(xs,t,11n),0n)),A.symbol(zs,fs,D.wide(D.value(xs,t,11n)),f,b,c),A.miss(b,c)),
    {==},ok,yes => ending(xs,zs,fs,f,b,c,t,yes))

# The condition also holds at the endpoint of the walk.
def after(v: S.Value, test: @+v:S.Value -> S.Value, g: @+i:Nat -> S.Value, shape: U.Shape(v), none: {test(S.Fault{}) == S.Fault{} : S.Value},
          ok: Holds(test(v)), p: @+i:Nat -> Holds(test(S.word(i))) -> Total(g(i))) -> Total(K.then(v,g)):
  match v:
    case S.Fault{}: fault(S.Fault{},Equal.trans(S.Value,S.Fault{},test(S.Fault{}),S.bit(True{}),Equal.sym(S.Value,test(S.Fault{}),S.Fault{},none),ok))
    case S.Good{S.Word{j}}: p(j,ok)
    case S.Good{S.Bit{_}}: match shape:
    case S.Good{S.Limit{_,_}}: match shape:
    case S.Good{S.Power{_}}: match shape:
    case S.Good{S.Flags{_}}: match shape:
    case S.Good{S.Int{_,_}}: match shape:
    case S.Good{S.Float{_,_}}: match shape:
    case S.Good{S.View{_,_,_}}: match shape:
    case S.Good{S.Pair{_,_}}: match shape:
    case S.Good{S.Buffer{_,_}}: match shape:
    case S.Good{S.Table{_}}: match shape:
    case S.Good{S.Row{_}}: match shape:
    case S.Good{S.PendingRow{_}}: match shape:
    case S.Good{S.EmptyRecord{}}: match shape:
    case S.Good{S.Field{_,_,_}}: match shape:

def climbed(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +f: Nat, +b: Nat, +c: Bool, +t: Nat, ok: Holds(rooted(xs,zs,fs,walked(xs,S.word(t))))) ->
  Total(K.then(K.unwrap(1n+S.rows(xs),xs,t),+u => A.base(xs,zs,fs,f,b,c,u))):
  +n = S.visits(S.table(xs))
  after(K.unwrap(n,xs,t),+v => rooted(xs,zs,fs,v),+u => A.base(xs,zs,fs,f,b,c,u),U.deref(n,xs,t),{==},
    (%follow(n,xs,t) : Holds(rooted(xs,zs,fs,_)) ok),+u => yes => base(xs,zs,fs,f,b,c,u,yes))

def naming(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +u: S.Value) -> S.Value:
  +s = S.widen32(u)
  both(S.binary(S.Lt{},S.Exact{},s,S.length(S.table(zs))),
    S.choose(both(zero(64n,col(zs,s,5n),10n),S.binary(S.SignedGe{},S.Exact{},col(zs,s,1n),S.word(0n))),
      S.binary(S.Lt{},S.Exact{},col(zs,s,1n),S.length(S.table(ys))),S.bit(True{})))

def climbing(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +k: S.Value, +u: S.Value, +l: S.Value) -> S.Value:
  S.choose(both(kinds(k,u,21n),S.binary(S.SignedGe32{},S.Exact{},l,S.word(0n))),rooted(xs,zs,fs,walked(xs,S.widen32(l))),S.bit(True{}))

def visited(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +j: Nat,
            ok: Holds(S.choose(kinds(S.word(D.value(xs,j,2n)),S.word(D.value(xs,j,11n)),17n),naming(xs,ys,zs,fs,b,c,S.word(D.value(xs,j,11n))),
              climbing(xs,zs,fs,S.word(D.value(xs,j,2n)),S.word(D.value(xs,j,11n)),S.word(D.value(xs,j,7n)))))) ->
  Total(Bool.pick(S.Value,A.named(Nat.is_eq(D.wide(D.value(xs,j,2n)),17n),Z.compare32(D.value(xs,j,11n),0n)),A.name(ys,zs,fs,D.wide(D.value(xs,j,11n))),
    Bool.pick(S.Value,Bool.and(A.named(Nat.is_eq(D.wide(D.value(xs,j,2n)),21n),Z.compare32(D.value(xs,j,11n),0n)),Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,7n),0n)))),
      K.then(K.unwrap(1n+S.rows(xs),xs,L.link(xs,j)),+t => A.base(xs,zs,fs,D.wide(D.value(xs,j,11n)),b,c,t)),A.miss(b,c)))):
  +sym = D.value(xs,j,11n)
  +s = D.wide(sym)
  +kind = D.wide(D.value(xs,j,2n))
  +left = Z.compare32(D.value(xs,j,7n),0n)
  +walk = K.then(K.unwrap(1n+S.rows(xs),xs,L.link(xs,j)),+t => A.base(xs,zs,fs,s,b,c,t))
  tested(Nat.is_eq(kind,17n),Z.compare32(sym,0n),naming(xs,ys,zs,fs,b,c,S.word(sym)),
    climbing(xs,zs,fs,S.word(D.value(xs,j,2n)),S.word(sym),S.word(D.value(xs,j,7n))),A.name(ys,zs,fs,s),
    Bool.pick(S.Value,Bool.and(A.named(Nat.is_eq(kind,21n),Z.compare32(sym,0n)),Bool.not(Cmp.is_lt(left))),walk,A.miss(b,c)),ok,
    pos => yes => name(Nat.is_lt(s,S.rows(zs)),ys,zs,s,Nat.is_eq(D.value(ys,D.value(zs,s,1n),0n),6n),Cmp.is_lt(Z.compare(s,S.rows(fs))),
      Nat.is_lt(s,S.rows(fs)),K.clear(32n,D.value(fs,s,0n),6n),counted(sym,S.rows(fs),pos),yes),
    yes => child(Nat.is_eq(kind,21n),Z.compare32(sym,0n),left,rooted(xs,zs,fs,walked(xs,S.word(L.link(xs,j)))),walk,A.miss(b,c),yes,
      more => climbed(xs,zs,fs,s,b,c,L.link(xs,j),more),missed(b,c)))

def path(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +j: Nat, ok: Holds(pathed(xs,ys,zs,fs,S.word(j)))) -> Total(A.path(xs,ys,zs,fs,b,c,j)):
  read(Z.compare(j,0n),Nat.is_lt(j,S.rows(xs)),D.value(xs,j,2n),D.value(xs,j,11n),D.value(xs,j,7n),
    +k => +u => +l => S.choose(kinds(k,u,17n),naming(xs,ys,zs,fs,b,c,u),climbing(xs,zs,fs,k,u,l)),b,c,
    Bool.pick(S.Value,A.named(Nat.is_eq(D.wide(D.value(xs,j,2n)),17n),Z.compare32(D.value(xs,j,11n),0n)),A.name(ys,zs,fs,D.wide(D.value(xs,j,11n))),
      Bool.pick(S.Value,Bool.and(A.named(Nat.is_eq(D.wide(D.value(xs,j,2n)),21n),Z.compare32(D.value(xs,j,11n),0n)),Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,7n),0n)))),
        K.then(K.unwrap(1n+S.rows(xs),xs,L.link(xs,j)),+t => A.base(xs,zs,fs,D.wide(D.value(xs,j,11n)),b,c,t)),A.miss(b,c))),
    {==},ok,yes => visited(xs,ys,zs,fs,b,c,j,yes))

def total(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat,
          ok: Holds(G.eval(R.entry(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}))) -> Total(A.result(xs,ys,zs,fs,b,c,i)):
  +n = S.visits(S.table(xs))
  +fine = Equal.trans(S.Value,pathed(xs,ys,zs,fs,walked(xs,S.word(i))),G.eval(R.entry(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}),S.bit(True{}),
    Equal.sym(S.Value,G.eval(R.entry(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}),pathed(xs,ys,zs,fs,walked(xs,S.word(i))),condition(xs,ys,zs,fs,a,b,c,i)),ok)
  after(K.unwrap(n,xs,i),+v => pathed(xs,ys,zs,fs,v),+j => A.path(xs,ys,zs,fs,b,c,j),U.deref(n,xs,i),{==},
    (%follow(n,xs,i) : Holds(pathed(xs,ys,zs,fs,_)) fine),+j => yes => path(xs,ys,zs,fs,b,c,j,yes))

# A negative node satisfies the condition even with empty tables.
def stopped(+i: Nat, sign: {Z.compare(i,0n) == LT{} : Cmp}) -> {walked(Nil{},S.word(i)) == S.word(i) : S.Value}:
  %Equal.sym(Cmp,Z.compare(i,0n),LT{},sign) :
    {Bool.pick(S.Value,Cmp.is_lt(_),S.word(i),S.within(Nat.is_lt(i,0n),Bool.pick(S.Value,S.follows(gate(),i,S.row_at(Nil{},i)),S.Fault{},S.word(i)))) == S.word(i) : S.Value}
  {==}

def lower(sign: Cmp, rest: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),S.bit(True{}),rest)

def absent(+i: Nat, +sign: {Z.compare(i,0n) == LT{} : Cmp}) -> Holds(G.eval(R.entry(),C.inputs(Nil{},Nil{},Nil{},Nil{},0n,0n,False{},i),S.Exact{})):
  +t = S.word(i)
  +rest = S.choose(kinded(Nil{},t,17n),naming(Nil{},Nil{},Nil{},Nil{},0n,False{},col(Nil{},t,11n)),climbing(Nil{},Nil{},Nil{},col(Nil{},t,2n),col(Nil{},t,11n),col(Nil{},t,7n)))
  Equal.trans(S.Value,G.eval(R.entry(),C.inputs(Nil{},Nil{},Nil{},Nil{},0n,0n,False{},i),S.Exact{}),pathed(Nil{},Nil{},Nil{},Nil{},walked(Nil{},t)),S.bit(True{}),
    condition(Nil{},Nil{},Nil{},Nil{},0n,0n,False{},i),
    %Equal.sym(S.Value,walked(Nil{},t),t,stopped(i,sign)) : Holds(pathed(Nil{},Nil{},Nil{},Nil{},_))
    %Equal.sym(Cmp,Z.compare(i,0n),LT{},sign) : Holds(lower(_,rest))
    {==})

def satisfiable() -> (&i: Nat -> Holds(G.eval(R.entry(),C.inputs(Nil{},Nil{},Nil{},Nil{},0n,0n,False{},i),S.Exact{}))):
  +j = Z.weight(31n)
  (D.wide(j),absent(D.wide(j),D.negative(j,D.high(31n))))
