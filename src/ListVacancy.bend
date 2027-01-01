import Base
import ./BINDINGS.bend as Site
import ./Enlarge.bend as E
import ./ListWindow.bend as W
import ./MemoRows.bend as M
import ./Residue.bend as N
import ./RootTables.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedGroups.bend as G
import ./Threshold.bend as H
import ./TypeSyncResult.bend as R

def cells() -> List<&2,S.Cell>:
  Site.first(31n) <> Site.rest(31n)

def negative(+x: Nat, on: {Z.high(31n,x) == True{} : Bool}) ->
  {Cmp.is_ge(Z.compare32(x,0n)) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(31n,x),True{},on) : {Cmp.is_ge(Z.order(_,False{},x,0n)) == False{} : Bool}
  {==}

def sentinel(+w: Nat, sign: {Z.high(31n,Z.mask(1n+w)) == True{} : Bool}) ->
  {W.present(S.materialize(Site.first(w) <> Site.rest(w))) == False{} : Bool}:
  negative(Z.mask(1n+w),sign)

def signed(+w: Nat, eq: {w == 31n : Nat}) -> {Z.high(31n,Z.mask(1n+w)) == True{} : Bool}:
  %eq : {Z.high(_,Z.mask(1n+w)) == True{} : Bool}
  G.highest(w)

def filled(+m: Nat, +i: Nat, +fill: List<&2,S.Cell>, p: W.Less(i,1n+m),
           off: {W.present(S.materialize(fill)) == False{} : Bool}) ->
  {W.present(S.row_at(S.repeated_cells(1n+m,fill),i)) == False{} : Bool}:
  %Equal.sym(List<&2,Nat>,S.row_at(S.repeated_cells(1n+m,fill),i),S.materialize(fill),T.copied(1n+m,i,fill,p)) :
    {W.present(_) == False{} : Bool}
  off

def none(n: Nat, +m: Nat, +i: Nat, +p: W.Less(i,1n+m), +fill: List<&2,S.Cell>,
         +off: {W.present(S.materialize(fill)) == False{} : Bool}) ->
  {W.score(n,m,i,S.repeated_cells(1n+m,fill)) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %Equal.sym(Bool,W.present(S.row_at(S.repeated_cells(1n+m,fill),i)),False{},filled(m,i,fill,p,off)) :
        {W.bump(_,W.score(k,m,N.tick(m,i),S.repeated_cells(1n+m,fill))) == 0n : Nat}
      none(k,m,N.tick(m,i),W.inside(m,i,p),fill,off)

# Any cyclic interval of at most one revolution has at most one live
# entry per previously visited row. Empty input rows cost no writes.
def Budget(+m: Nat, xs: W.Rows(), +seen: Nat) -> Type:
  @+n: Nat -> @+i: Nat -> @+p: W.Less(i,1n+m) -> @+short: W.Less(n,2n+m) ->
  W.Less(W.score(n,m,i,xs),1n+seen)

def clear(+m: Nat, +fill: List<&2,S.Cell>, +off: {W.present(S.materialize(fill)) == False{} : Bool}) ->
  Budget(m,S.repeated_cells(1n+m,fill),0n):
  +n => +i => +p => +short =>
    %Equal.sym(Nat,W.score(n,m,i,S.repeated_cells(1n+m,fill)),0n,none(n,m,i,p,fill,off)) : W.Less(_,1n)
    {==}

def through(+x: Nat, +y: Nat, +z: Nat, a: W.Less(x,y), b: W.Less(y,1n+z)) -> W.Less(x,z):
  N.smaller(x,z,H.grow(x,y,z,W.bound(x,y,a),W.bound(y,1n+z,b)))

def added(+m: Nat, +xs: W.Rows(), +seen: Nat, +j: Nat, +r: List<&2,Nat>, prior: Budget(m,xs,seen)) ->
  Budget(m,W.update(xs,j,r),1n+seen):
  +n => +i => +p => +short =>
    through(W.score(n,m,i,W.update(xs,j,r)),2n+W.score(n,m,i,xs),2n+seen,
      W.change(n,m,i,j,xs,r,p,short),prior(n,i,p,short))

def size(+xs: W.Rows(), +j: Nat, +r: List<&2,Nat>) -> {S.rows(W.update(xs,j,r)) == S.rows(xs) : Nat}:
  +a = S.replaced(xs,j,0n,S.cell(r,0n))
  +b = S.replaced(a,j,1n,S.cell(r,1n))
  %M.length(xs,j,0n,S.cell(r,0n)) : {S.rows(W.update(xs,j,r)) == _ : Nat}
  %M.length(a,j,1n,S.cell(r,1n)) : {S.rows(W.update(xs,j,r)) == _ : Nat}
  M.length(b,j,2n,S.cell(r,2n))

# The journal records which old slot was visited and whether it wrote.
# depth counts the visits, used counts writes, and table replays the
# writes over a fresh array. The proofs below relate all three views.
type Journal is Data:
  Start{}
  Skip{earlier: Journal}
  Write{earlier: Journal, slot: Nat, row: List<&2,Nat>}

def depth(h: Journal) -> Nat:
  match h:
    case Start{}: 0n
    case Skip{prior}: 1n+depth(prior)
    case Write{prior,j,r}: 1n+depth(prior)

def used(h: Journal) -> Nat:
  match h:
    case Start{}: 0n
    case Skip{prior}: used(prior)
    case Write{prior,j,r}: 1n+used(prior)

def bound(h: Journal) -> W.Less(used(h),1n+depth(h)):
  match h:
    case Start{}: {==}
    case Skip{+pre}: R.later(used(pre),1n+depth(pre),bound(pre))
    case Write{pre,j,r}: bound(pre)

def table(h: Journal, +m: Nat, +fill: List<&2,S.Cell>) -> W.Rows():
  match h:
    case Start{}: S.repeated_cells(1n+m,fill)
    case Skip{prior}: table(prior,m,fill)
    case Write{prior,j,r}: W.update(table(prior,m,fill),j,r)

def budget(h: Journal, +m: Nat, +fill: List<&2,S.Cell>, off: {W.present(S.materialize(fill)) == False{} : Bool}) ->
  Budget(m,table(h,m,fill),used(h)):
  match h:
    case Start{}: clear(m,fill,off)
    case Skip{pre}: budget(pre,m,fill,off)
    case Write{+pre,+j,+r}: added(m,table(pre,m,fill),used(pre),j,r,budget(pre,m,fill,off))

def length(h: Journal, +m: Nat, +fill: List<&2,S.Cell>) -> {S.rows(table(h,m,fill)) == 1n+m : Nat}:
  match h:
    case Start{}: E.repeated(1n+m,fill)
    case Skip{pre}: length(pre,m,fill)
    case Write{+pre,+j,+r}:
      %length(pre,m,fill) : {S.rows(W.update(table(pre,m,fill),j,r)) == _ : Nat}
      size(table(pre,m,fill),j,r)
