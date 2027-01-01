import Base
import ./BINDINGS.bend as Site
import ./BucketIndex.bend as I
import ./Capture.bend as A
import ./Goose.bend as G
import ./ListCapacity.bend as C
import ./ListSpare.bend as D
import ./ListWindow.bend as W
import ./RehashBounds.bend as Q
import ./Requires.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O

def Allow(old: W.Rows(), c: Nat) -> Data:
  {G.eval(E.entry(),A.inputs(old,c),S.Exact{}) == S.bit(True{}) : S.Value}

def either(+a: Bool, +b: Bool,
           ok: {S.choose(S.bit(a),S.bit(True{}),S.bit(b)) == S.bit(True{}) : S.Value}) ->
  {Bool.or(a,b) == True{} : Bool}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: Empty.absurd({False{} == True{} : Bool},I.impossible(ok))

def split(sign: Bool, active: Bool, +a: Bool, +b: Bool,
          ok: {S.choose(S.bit(Bool.not(sign)),
            S.choose(S.bit(active),S.choose(S.bit(a),S.bit(True{}),S.bit(b)),S.bit(False{})),S.bit(False{})) ==
            S.bit(True{}) : S.Value}) ->
  {sign == False{} : Bool} & {active == True{} : Bool} & {Bool.or(a,b) == True{} : Bool}:
  match sign active:
    case True{} +x:
      Empty.absurd({True{} == False{} : Bool} & {x == True{} : Bool} & {Bool.or(a,b) == True{} : Bool},I.impossible(ok))
    case False{} False{}:
      Empty.absurd({False{} == False{} : Bool} & {False{} == True{} : Bool} & {Bool.or(a,b) == True{} : Bool},I.impossible(ok))
    case False{} True{}: ({==},{==},either(a,b,ok))

def short(a: Bool, +v: S.Value, ok: {S.choose(S.bit(a),v,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {a == True{} : Bool} & {v == S.bit(True{}) : S.Value}:
  match a:
    case False{}: Empty.absurd({False{} == True{} : Bool} & {v == S.bit(True{}) : S.Value},I.impossible(ok))
    case True{}: ({==},ok)

def fits(b: Bool, clear: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Equal.sym(Bool,False{},True{},clear)

# An active row needs a slot. The disjunction in the contract
# supplies the maximum of the two lower bounds from the sizing loop.
def convert(+old: W.Rows(), +c: Nat, +t: Nat, amount: {t == Z.twice(1n+c) : Nat},
           good: {Bool.or(Nat.is_le(S.rows(old),Nat.add(S.negative_rows(old,Site.marker()),Site.base())),
                          Nat.is_le(S.rows(old),Nat.add(S.negative_rows(old,Site.marker()),t))) == True{} : Bool}) ->
  C.Scope(D.live(old),c):
  +a = Nat.is_le(S.rows(old),Nat.add(S.negative_rows(old,Site.marker()),Site.base()))
  %amount : {Bool.or(Nat.is_le(D.live(old),Site.base()),Nat.is_le(D.live(old),_)) == True{} : Bool}
  %D.reduce(old,Site.base()) : {Bool.or(_,Nat.is_le(D.live(old),t)) == True{} : Bool}
  %D.reduce(old,t) : {Bool.or(a,_) == True{} : Bool}
  good

def checked(+old: W.Rows(), +c: Nat) -> S.Value:
  +n = S.rows(old)
  +neg = S.negative_rows(old,Site.marker())
  S.choose(S.bit(Bool.not(Z.high(32n,n))),
    S.choose(S.bit(Nat.is_le(c,n)),
      S.choose(S.bit(Nat.is_le(n,Nat.add(neg,Site.base()))),S.bit(True{}),
        S.bit(Nat.is_le(n,Nat.add(neg,Nat.add(1n+c,1n+c))))),S.bit(False{})),S.bit(False{}))

def Conditions(+old: W.Rows(), +c: Nat) -> Type:
  C.Fit(c) & Q.Small(S.rows(old)) & {Nat.is_le(c,S.rows(old)) == True{} : Bool} & C.Scope(D.live(old),c)

def combine(+old: W.Rows(), +c: Nat, amount: {Bool.not(Z.high(30n,1n+c)) == True{} : Bool},
            info: Q.Small(S.rows(old)) & {Nat.is_le(c,S.rows(old)) == True{} : Bool} &
                   {Bool.or(Nat.is_le(S.rows(old),Nat.add(S.negative_rows(old,Site.marker()),Site.base())),
                     Nat.is_le(S.rows(old),Nat.add(S.negative_rows(old,Site.marker()),Nat.add(1n+c,1n+c)))) == True{} : Bool}) ->
  Conditions(old,c):
  (small,bounded,space) = info
  (fits(Z.high(30n,1n+c),amount),small,bounded,convert(old,c,Nat.add(1n+c,1n+c),O.double(1n+c),space))

def take(+old: W.Rows(), +c: Nat, data: {Bool.not(Z.high(30n,1n+c)) == True{} : Bool} &
         {checked(old,c) == S.bit(True{}) : S.Value}) -> Conditions(old,c):
  (amount,ok) = data
  +n = S.rows(old)
  +neg = S.negative_rows(old,Site.marker())
  combine(old,c,amount,split(Z.high(32n,n),Nat.is_le(c,n),Nat.is_le(n,Nat.add(neg,Site.base())),
    Nat.is_le(n,Nat.add(neg,Nat.add(1n+c,1n+c))),ok))
