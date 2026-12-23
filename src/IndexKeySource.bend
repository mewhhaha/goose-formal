import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as Bit
import ./Cursor32.bend as D
import ./Guard.bend as G
import ./Goose.bend as E
import ./Capture.bend as C
import ./Model.bend as M
import ./VisitAgreement.bend as V
import ./WideCast.bend as L
import ./WideCastDecision.bend as N
import ./IndexKey.bend as K

def program(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.put(11n,S.table(zs),S.blank())))

def facts(fs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(0n,S.table(fs),S.blank())

# opt_index_safe checks both bounds as signed words. Each accepted
# index therefore reads an actual row of both tables.
def masks(+a: Bool, +below: Bool, +b: Bool) ->
  {S.choose(S.bit(Bool.not(a)),S.bit(False{}),S.choose(S.bit(below),S.bit(b),S.bit(False{}))) ==
   S.bit(Bool.and(a,Bool.and(below,b))) : S.Value}:
  match a below:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def tested(neg: Bool, past: Bool, a: Bool, +sf: Nat, below: Bool, b: Bool, +ff: Nat) -> S.Value:
  global = S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.within(a,S.word(sf)),S.word(130n)),S.word(0n))
  fixed = S.binary(S.Eq{},S.Exact{},S.binary(S.BitAnd{32n},S.Exact{},S.within(b,S.word(ff)),S.word(4n)),S.word(0n))
  S.choose(S.choose(S.bit(neg),S.bit(True{}),S.bit(past)),S.bit(False{}),
    S.choose(global,S.bit(False{}),S.choose(S.bit(below),fixed,S.bit(False{}))))

def allowed(+lo: Cmp, +hi: Cmp, +a: Bool, +sf: Nat, +last: Cmp, +b: Bool, +ff: Nat,
            p: G.Covered(a,lo,hi), q: G.Covered(b,lo,last)) ->
  {tested(Cmp.is_lt(lo),Cmp.is_ge(hi),a,sf,Cmp.is_lt(last),b,ff) ==
   S.bit(K.accepted(Cmp.is_lt(lo),Cmp.is_ge(hi),K.clear(64n,sf,130n),Cmp.is_lt(last),K.clear(32n,ff,4n))) : S.Value}:
  match lo hi a last b:
    case LT{} _ _ _ _: {==}
    case EQ{} EQ{} _ _ _: {==}
    case EQ{} GT{} _ _ _: {==}
    case EQ{} LT{} False{} _ _: match p:
    case EQ{} LT{} True{} EQ{} _: masks(K.clear(64n,sf,130n),False{},K.clear(32n,ff,4n))
    case EQ{} LT{} True{} GT{} _: masks(K.clear(64n,sf,130n),False{},K.clear(32n,ff,4n))
    case EQ{} LT{} True{} LT{} False{}: match q:
    case EQ{} LT{} True{} LT{} True{}: masks(K.clear(64n,sf,130n),True{},K.clear(32n,ff,4n))
    case GT{} EQ{} _ _ _: {==}
    case GT{} GT{} _ _ _: {==}
    case GT{} LT{} False{} _ _: match p:
    case GT{} LT{} True{} EQ{} _: masks(K.clear(64n,sf,130n),False{},K.clear(32n,ff,4n))
    case GT{} LT{} True{} GT{} _: masks(K.clear(64n,sf,130n),False{},K.clear(32n,ff,4n))
    case GT{} LT{} True{} LT{} False{}: match q:
    case GT{} LT{} True{} LT{} True{}: masks(K.clear(64n,sf,130n),True{},K.clear(32n,ff,4n))

def symbol(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +s: Nat) ->
  {M.callee1(program(xs,ys,zs),facts(fs),S.word(s)) == S.bit(K.safe(zs,fs,s)) : S.Value}:
  allowed(Z.compare(s,0n),Z.compare(s,S.rows(zs)),Nat.is_lt(s,S.rows(zs)),D.value(zs,s,5n),
    Z.compare(s,S.rows(fs)),Nat.is_lt(s,S.rows(fs)),D.value(fs,s,0n),G.covered(s,S.rows(zs)),G.covered(s,S.rows(fs)))

# The cast walk takes one step per row on its left links.
def casts(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +original: Nat, +i: Nat) ->
  {M.walk3(n,program(xs,ys,zs),S.word(original),S.word(i)) == L.scan(n,xs,ys,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +j = L.link(xs,i)
      N.read(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),xs,ys,i,
        +v => M.walk3(k,program(xs,ys,zs),S.word(original),v),L.scan(k,xs,ys,j),casts(k,xs,ys,zs,original,j))

def taken(+a: Bool, +b: Bool, +i: Nat, +x: S.Value, +y: S.Value, ok: {x == y : S.Value}) ->
  {S.choose(S.choose(S.bit(a),S.bit(b),S.bit(False{})),x,S.word(i)) == Bool.pick(S.Value,Bool.and(a,b),y,S.word(i)) : S.Value}:
  match a b:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: ok

def deref(+sign: Cmp, +inside: Bool, +kind: Nat, +op: Nat, +left: Nat, +i: Nat, f: @+v:S.Value -> S.Value, +out: S.Value, ok: {f(S.word(D.wide(left))) == out : S.Value}) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(sign)),
      S.binary(S.Eq{},S.Exact{},S.widen32(S.within(inside,S.word(kind))),S.word(18n))),
      S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(op)),S.word(23n))),
    S.bind(S.widen32(S.within(inside,S.word(left))),f),S.word(i)) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),S.word(i),S.within(inside,
     Bool.pick(S.Value,Bool.and(Nat.is_eq(D.wide(kind),18n),Nat.is_eq(op,23n)),out,S.word(i)))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: taken(Nat.is_eq(D.wide(kind),18n),Nat.is_eq(op,23n),i,f(S.word(D.wide(left))),out,ok)
    case GT{} True{}: taken(Nat.is_eq(D.wide(kind),18n),Nat.is_eq(op,23n),i,f(S.word(D.wide(left))),out,ok)

def derefs(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +original: Nat, +i: Nat) ->
  {M.walk1(n,program(xs,ys,zs),S.word(original),S.word(i)) == K.unwrap(n,xs,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +j = L.link(xs,i)
      deref(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),D.value(xs,i,2n),D.value(xs,i,0n),D.value(xs,i,7n),i,
        +v => M.walk1(k,program(xs,ys,zs),S.word(original),v),K.unwrap(k,xs,j),derefs(k,xs,ys,zs,original,j))
