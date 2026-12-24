import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as Target

def both(lo: Bool, hi: Bool) -> S.Value:
  S.choose(S.bit(lo),S.bit(hi),S.bit(False{}))

# The machine first asks whether the constant is a u64, the source asks
# whether it is a u64 with its top bit set. Here q compares the type of
# the constant with u64 and o compares the constant with zero.
def order(q: Cmp, o: Cmp, lo: Bool, +hi: Bool) ->
  {S.choose(S.bit(Bool.not(Cmp.is_eq(q))),both(lo,hi),S.choose(S.bit(Cmp.is_ge(o)),both(lo,hi),S.bit(False{}))) ==
    S.choose(S.choose(S.bit(Cmp.is_eq(q)),S.bit(Cmp.is_lt(o)),S.bit(False{})),S.bit(False{}),both(lo,hi)) : S.Value}:
  match q o lo:
    case LT{} _ True{}: {==}
    case LT{} _ False{}: {==}
    case GT{} _ True{}: {==}
    case GT{} _ False{}: {==}
    case EQ{} LT{} _: {==}
    case EQ{} EQ{} True{}: {==}
    case EQ{} EQ{} False{}: {==}
    case EQ{} GT{} True{}: {==}
    case EQ{} GT{} False{}: {==}

# Every u64 fits in u64, and so does any number that is not negative.
def large(q: Cmp, o: Cmp) ->
  {S.choose(S.bit(Bool.not(Cmp.is_eq(q))),both(Cmp.is_ge(o),True{}),
      S.choose(S.bit(Cmp.is_ge(o)),both(Cmp.is_ge(o),True{}),S.bit(True{}))) ==
    S.choose(S.choose(S.bit(Cmp.is_eq(q)),S.bit(Cmp.is_lt(o)),S.bit(False{})),S.bit(True{}),
      both(Cmp.is_ge(o),True{})) : S.Value}:
  match q o:
    case LT{} _: {==}
    case GT{} _: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}

def Runs(+v: Nat, +own: Nat, +ty: Nat, +record: Nat, +m: Nat) -> Type:
  {W.run(Target.code(),Target.inputs(v,own,ty,record),m) == G.eval(C.tree(),C.inputs(v,own,ty),S.Modulo{m}) : S.Value}

def small(+v: Nat, +own: Nat, +k: Nat, +hi: Bool) ->
  {S.choose(S.bit(Bool.not(Nat.is_eq(own,9n))),both(S.lower_bound(k,v),hi),
      S.choose(S.bit(Cmp.is_ge(Z.compare(v,0n))),both(S.lower_bound(k,v),hi),S.bit(False{}))) ==
    S.choose(S.choose(S.bit(Nat.is_eq(own,9n)),S.bit(Cmp.is_lt(Z.compare(v,0n))),S.bit(False{})),
      S.bit(False{}),both(S.lower_bound(k,v),hi)) : S.Value}:
  order(Nat.cmp(own,9n),Z.compare(v,0n),S.lower_bound(k,v),hi)

def natural(+v: Nat, +own: Nat, +hi: Bool) ->
  {S.choose(S.bit(Bool.not(Nat.is_eq(own,9n))),both(Cmp.is_ge(Z.compare(v,0n)),hi),
      S.choose(S.bit(Cmp.is_ge(Z.compare(v,0n))),both(Cmp.is_ge(Z.compare(v,0n)),hi),S.bit(False{}))) ==
    S.choose(S.choose(S.bit(Nat.is_eq(own,9n)),S.bit(Cmp.is_lt(Z.compare(v,0n))),S.bit(False{})),
      S.bit(False{}),both(Cmp.is_ge(Z.compare(v,0n)),hi)) : S.Value}:
  order(Nat.cmp(own,9n),Z.compare(v,0n),Cmp.is_ge(Z.compare(v,0n)),hi)

def runs(+v: Nat, +own: Nat, +ty: Nat, +record: Nat, +m: Nat) -> Runs(v,own,ty,record,m):
  match ty:
    case 0n: small(v,own,63n,Z.fits(63n,v))
    case 1n: small(v,own,63n,Z.fits(63n,v))
    case 2n: small(v,own,7n,Cmp.is_le(Z.compare(v,127n)))
    case 3n: small(v,own,15n,Z.fits(15n,v))
    case 4n: small(v,own,31n,Z.fits(31n,v))
    case 5n: small(v,own,63n,Z.fits(63n,v))
    case 6n: natural(v,own,Cmp.is_le(Z.compare(v,255n)))
    case 7n: natural(v,own,Z.fits(16n,v))
    case 8n: natural(v,own,Z.fits(32n,v))
    case 9n: large(Nat.cmp(own,9n),Z.compare(v,0n))
    case 10n: small(v,own,63n,Z.fits(63n,v))
    case 11n: small(v,own,63n,Z.fits(63n,v))
    case 12n+rest: small(v,own,63n,Z.fits(63n,v))

def Target.execution(p0, p1, p2, record, m):
  runs(p0,p1,p2,record,m)
