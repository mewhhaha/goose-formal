import Base
import ./BucketIndex.bend as I
import ./Enlarge.bend as E
import ./ListSpare.bend as D
import ./RehashBounds.bend as Q
import ./Signed.bend as Z
import ./TypeSyncResult.bend as R
import ./TypeSyncSize.bend as T
import ./Capture.bend as Capture
import ./Goose.bend as Goose
import ./LAWS.bend as L
import ./ListCapacity.bend as C
import ./ListGuard.bend as G
import ./ListProbe.bend as P
import ./ListResult.bend as Build
import ./ListVacancy.bend as V
import ./ListWindow.bend as W
import ./LoopAgreement.bend as Agreement
import ./Model.bend as M
import ./Safety.bend as Safety
import ./Semantics.bend as S

def replace(+old: W.Rows(), +c: Nat) -> S.Value:
  Build.dispatch(old,c,V.cells(),L.size(old,c))

def starts(+old: W.Rows(), +c: Nat, +few: C.Fit(c), small: Q.Small(S.rows(old))) ->
  {M.run(old,c) == S.choose(S.bit(L.spare(S.rows(old),c)),P.record(old,c),replace(old,c)) : S.Value}:
  +r = P.record(old,c)
  +n = S.rows(old)
  +t = Z.twice(1n+c)
  %T.unsigned(n,t,E.above(31n,32n,n,small),E.above(32n,31n,t,T.doubled(30n,1n+c,few))) :
    {M.run(old,c) == S.choose(S.bit(Cmp.is_gt(_)),r,replace(old,c)) : S.Value}
  %C.exact(r,c,{==},few) :
    {M.run(old,c) == S.choose(S.binary(S.SignedGt{},S.Exact{},S.word(n),_),r,replace(old,c)) : S.Value}
  {==}

def at_most(order: Cmp, no: {Cmp.is_gt(order) == False{} : Bool}) -> {Cmp.is_le(order) == True{} : Bool}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: Equal.sym(Bool,True{},False{},no)

def include(first: Bool, +second: Bool, ok: {second == True{} : Bool}) -> {Bool.or(first,second) == True{} : Bool}:
  match first:
    case True{}: {==}
    case False{}: ok

# A rebuild is reached only if the whole old array fits below the
# threshold. This supplies room even if every old row is occupied.
def space(+old: W.Rows(), +t: Nat, full: {Cmp.is_gt(Nat.cmp(S.rows(old),t)) == False{} : Bool}) ->
  {Nat.is_le(D.live(old),t) == True{} : Bool}:
  +n = S.rows(old)
  +extra = S.negative_rows(old,1n)
  +ok = R.negated(Nat.is_lt(t,n),%E.reversed(n,t) : {_ == True{} : Bool} at_most(Nat.cmp(n,t),full))
  %D.reduce(old,t) : {_ == True{} : Bool}
  %Equal.sym(Bool,Nat.is_le(n,Nat.add(extra,t)),Bool.not(Nat.is_lt(Nat.add(extra,t),n)),E.reversed(n,Nat.add(extra,t))) :
    {_ == True{} : Bool}
  %Equal.sym(Bool,Nat.is_lt(Nat.add(extra,t),n),False{},T.beyond(extra,t,n,ok)) : {Bool.not(_) == True{} : Bool}
  {==}

def choose(+old: W.Rows(), +c: Nat, enough: Bool, +v: S.Value,
           +few: C.Fit(c), +small: Q.Small(S.rows(old)), bounded: {Nat.is_le(c,S.rows(old)) == True{} : Bool},
           room: {L.spare(S.rows(old),c) == enough : Bool},
           same: {v == S.choose(S.bit(enough),P.record(old,c),replace(old,c)) : S.Value}) ->
  L.Reserved(old,c,enough,v):
  match enough:
    case True{}: same
    case False{}:
      +t = Z.twice(1n+c)
      +within = include(Nat.is_le(D.live(old),2048n),Nat.is_le(D.live(old),t),space(old,t,room))
      Build.finish(old,c,L.size(old,c),v,same,within,small,
        C.begin(P.record(old,c),S.rows(old),c,{==},few,bounded))

def bit(b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool},I.impossible(ok))

def bounded(+old: W.Rows(), +c: Nat, +few: C.Fit(c),
            rest: {Bool.not(Z.high(32n,S.rows(old))) == True{} : Bool} &
                  {S.bit(Nat.is_le(c,S.rows(old))) == S.bit(True{}) : S.Value}) ->
  L.Reserved(old,c,L.spare(S.rows(old),c),M.run(old,c)):
  (b,last) = rest
  +n = S.rows(old)
  +small = G.fits(Z.high(32n,n),b)
  choose(old,c,L.spare(n,c),M.run(old,c),few,small,bit(Nat.is_le(c,n),last),{==},starts(old,c,few,small))

def measured(+n: Nat, +c: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(Z.high(32n,n))),S.bit(Nat.is_le(c,n)),S.bit(False{}))

def accepted(+old: W.Rows(), +c: Nat,
             data: {Bool.not(Z.high(30n,1n+c)) == True{} : Bool} &
                   {measured(S.rows(old),c) == S.bit(True{}) : S.Value}) ->
  L.Reserved(old,c,L.spare(S.rows(old),c),M.run(old,c)):
  (a,rest) = data
  +n = S.rows(old)
  bounded(old,c,G.fits(Z.high(30n,1n+c),a),G.short(Bool.not(Z.high(32n,n)),S.bit(Nat.is_le(c,n)),rest))

def L.rebuild(old,c,ok):
  +old = old
  +c = c
  accepted(old,c,G.short(Bool.not(Z.high(30n,1n+c)),measured(S.rows(old),c),ok))

def total(+old: W.Rows(), +c: Nat, enough: Bool, +v: S.Value, result: L.Reserved(old,c,enough,v)) ->
  (&answer:S.Atom -> {v == S.Good{answer} : S.Value}):
  match enough:
    case True{}: (S.Field{35n,S.Table{old},S.Field{36n,S.Word{c},S.EmptyRecord{}}},result)
    case False{}: Build.total(old,c,L.size(old,c),v,result)

def Safety.total(p0,p1,allowed):
  +p0 = p0
  +p1 = p1
  total(p0,p1,L.spare(S.rows(p0),p1),M.run(p0,p1),L.rebuild(p0,p1,allowed))

def Safety.satisfiable():
  ([[0n,0n,1n]],1n,{==})

def translation(+old: W.Rows(), +c: Nat) ->
  {M.run(old,c) == Goose.eval(Capture.tree(),Capture.inputs(old,c),S.Exact{}) : S.Value}:
  Agreement.translation(old,c)
