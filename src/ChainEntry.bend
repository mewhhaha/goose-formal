import Base
import ./ByteBound.bend as B
import ./ByteTests.bend as T
import ./FrameOwnerSafety.bend as F
import ./Revision.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z

# Steps shared by the entry conditions that follow tail types.
def test(+sign: Cmp,+size: Cmp,+here: Bool,+kind: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(sign)),S.binary(S.And{},S.Exact{},S.bit(Cmp.is_lt(size)),
    S.binary(S.Eq{},S.Exact{},S.within(here,S.word(kind)),S.word(8n))))

def same(+sign: Cmp,+size: Cmp,+here: Bool,+kind: Nat) ->
  {test(sign,size,here,kind) == S.binary(S.Eq{},S.Exact{},
    S.choose(S.choose(S.bit(Cmp.is_lt(sign)),S.bit(True{}),S.bit(Cmp.is_ge(size))),S.word(0n),S.within(here,S.word(kind))),S.word(8n)) : S.Value}:
  match sign size here:
    case LT{} _ _: {==}
    case EQ{} LT{} True{}: {==}
    case EQ{} LT{} False{}: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} LT{} True{}: {==}
    case GT{} LT{} False{}: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}

# The requirement of the call is one bit, also when it does not hold.
def live(+neg: Bool,+below: Bool,+path: Bool) ->
  {S.binary(S.And{},S.Exact{},S.choose(S.bit(neg),S.bit(True{}),S.bit(below)),S.bit(path)) ==
   S.bit(Bool.and(Bool.or(neg,below),path)) : S.Value}:
  match neg below:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def bits(+early: Bool,+here: Bool,+safe: Bool,+d: Nat,+first: Nat,+xs: List<&2,List<&2,Nat>>) ->
  {B.condition(early,here,safe,d,first,xs) ==
   S.bit(Bool.or(early,Bool.and(here,Bool.and(safe,Bool.and(B.decl(d,S.rows(xs)),B.path(xs,first)))))) : S.Value}:
  match early here safe:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: live(Cmp.is_lt(Z.compare(d,0n)),Nat.is_lt(d,S.rows(xs)),B.path(xs,first))

def stop(allowed: S.Value,+here: Bool,+t: Nat,n: Nat) -> S.Value:
  +at = S.within(here,S.word(t))
  S.invert(S.binary(S.And{},S.Exact{},allowed,S.binary(S.Or{},S.Exact{},
    S.binary(S.SignedLt{},S.Exact{},at,S.word(0n)),S.binary(S.Lt{},S.Exact{},at,S.word(n)))))

def step(+xs: List<&2,List<&2,Nat>>,+here: Bool,+t: Nat) -> S.Value:
  +at = S.within(here,S.word(t))
  S.choose(S.binary(S.SignedLt{},S.Exact{},at,S.word(0n)),at,S.widen32(T.fetch(S.table(xs),at,10n)))

def decided(-P: Type,+e: Bool,+neg: Bool,+at: Bool,+t: Nat,+c: Nat,-next: @+v:S.Value -> S.Value,
            ok: {S.choose(S.invert(S.binary(S.And{},S.Exact{},S.bit(e),S.choose(S.bit(neg),S.bit(True{}),S.bit(at)))),S.bit(False{}),
              S.bind(S.choose(S.bit(neg),S.word(t),S.widen32(S.within(at,S.word(c)))),next)) == S.bit(True{}) : S.Value},
            leaf: {e == True{} : Bool} -> {neg == True{} : Bool} -> P,
            more: {e == True{} : Bool} -> {at == True{} : Bool} -> {next(S.word(S.link(True{},c))) == S.bit(True{}) : S.Value} -> P) -> P:
  match e neg at:
    case False{} _ _: F.impossible(P,E.bound(False{},ok))
    case True{} True{} _: leaf({==},{==})
    case True{} False{} False{}: F.impossible(P,E.bound(False{},ok))
    case True{} False{} True{}: more({==},{==},ok)

def either(+a: Bool,+b: Bool,+c: Bool,x: {b == True{} : Bool},y: {c == True{} : Bool}) -> {Bool.or(a,Bool.and(b,c)) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}:
      %Equal.sym(Bool,b,True{},x) : {Bool.and(_,c) == True{} : Bool}
      y

def first(+a: Bool,+b: Bool,x: {a == True{} : Bool}) -> {Bool.or(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},x) : {Bool.or(_,b) == True{} : Bool}
  {==}

def admitted(+r: Bool,-P: Type,-v: S.Value,ok: {S.choose(S.bit(r),v,S.bit(True{})) == S.bit(True{}) : S.Value},
             no: {r == False{} : Bool} -> P,yes: {r == True{} : Bool} -> {v == S.bit(True{}) : S.Value} -> P) -> P:
  match r:
    case True{}: yes({==},ok)
    case False{}: no({==})

def Flagged(v: S.Value) -> Type:
  match v:
    case S.Fault{}: Unit
    case S.Good{_}: Empty

def faulted(ok: {S.Fault{} == S.bit(True{}) : S.Value}) -> {False{} == True{} : Bool}:
  F.never({False{} == True{} : Bool},%ok : Flagged(_) Unit{})

