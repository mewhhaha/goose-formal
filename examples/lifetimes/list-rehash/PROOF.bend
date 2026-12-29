import Base
import ./Capture.bend as Capture
import ./Goose.bend as Goose
import ./LAWS.bend as L
import ./ListCapacity.bend as C
import ./ListCopy.bend as Copy
import ./ListGuard.bend as G
import ./ListProbe.bend as P
import ./ListResult.bend as R
import ./ListSpare.bend as Spare
import ./ListVacancy.bend as V
import ./ListWindow.bend as W
import ./LoopAgreement.bend as Agreement
import ./Model.bend as M
import ./RehashBounds.bend as Q
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def starts(+old: W.Rows(), +c: Nat) ->
  {M.run(old,c) == R.dispatch(old,c,V.cells(),C.loop(1n+S.rows(old),P.record(old,c),1024n)) : S.Value}:
  {==}

def linked(+old: W.Rows(), +c: Nat, +n: Nat, +fill: List<&2,S.Cell>, +v: S.Value, +size: S.Value, +out: S.Value,
           same: {v == R.dispatch(old,c,fill,size) : S.Value}, picked: {size == S.word(n) : S.Value},
           ready: {R.allocated(old,c,fill,S.word(n)) == out : S.Value}) -> {v == out : S.Value}:
  %Equal.sym(S.Value,v,R.dispatch(old,c,fill,size),same) : {_ == out : S.Value}
  %Equal.sym(S.Value,size,S.word(n),picked) : {R.dispatch(old,c,fill,_) == out : S.Value}
  ready

def typed(+old: W.Rows(), +c: Nat, +k: Nat, +w: Nat, eq: {w == 31n : Nat},
          cells: {[S.Ones{64n},S.Ones{1n+w},S.Scalar{0n}] == V.cells() : List<&2,S.Cell>},
          clear: Q.Small(Z.weight(k)), short: W.Less(Spare.live(old),1n+Z.weight(k)), old_size: Q.Small(S.rows(old))) ->
  {R.allocated(old,c,V.cells(),S.word(Z.weight(k))) == P.record(Copy.rebuilt(k,old,V.cells()),c) : S.Value}:
  %cells : {R.allocated(old,c,_,S.word(Z.weight(k))) == P.record(Copy.rebuilt(k,old,_),c) : S.Value}
  R.specialized(old,c,k,w,eq,clear,short,old_size)

def choose(+old: W.Rows(), +c: Nat, +size: S.Value, +v: S.Value,
           same: {v == R.dispatch(old,c,V.cells(),size) : S.Value}, guard: C.Scope(Spare.live(old),c),
           old_size: Q.Small(S.rows(old)),
           +k: Nat, +picked: {size == S.word(Z.weight(k)) : S.Value}, +low: Q.Small(Z.weight(k)),
           +floor: W.Less(1024n,1n+Z.weight(k)), +large: W.Less(Z.twice(1n+c),Z.weight(k))) -> L.Rebuilt(old,c,size,v):
  +short = C.enough(Spare.live(old),c,Z.weight(k),guard,floor,large)
  (k,picked,low,floor,large,short,
    linked(old,c,Z.weight(k),V.cells(),v,size,P.record(Copy.rebuilt(k,old,V.cells()),c),same,picked,
      typed(old,c,k,31n,{==},{==},low,short,old_size)))

def finish(+old: W.Rows(), +c: Nat, +size: S.Value, +v: S.Value,
           same: {v == R.dispatch(old,c,V.cells(),size) : S.Value}, guard: C.Scope(Spare.live(old),c),
           old_size: Q.Small(S.rows(old)),
           width: C.Sized(1024n,c,size)) -> L.Rebuilt(old,c,size,v):
  (k,picked,low,floor,large) = width
  choose(old,c,size,v,same,guard,old_size,k,picked,low,floor,large)

def prepared(+old: W.Rows(), +c: Nat, conditions: G.Conditions(old,c)) -> L.Rebuilt(old,c,C.loop(1n+S.rows(old),P.record(old,c),1024n),M.run(old,c)):
  (few,old_size,bounded,within) = conditions
  +r = P.record(old,c)
  finish(old,c,C.loop(1n+S.rows(old),r,1024n),M.run(old,c),starts(old,c),within,old_size,
    C.begin(r,S.rows(old),c,{==},few,bounded))

def L.rebuild(old,c,ok):
  prepared(old,c,G.guard(old,c,ok))

def total(+old: W.Rows(), +c: Nat, +size: S.Value, +v: S.Value, rebuilt: L.Rebuilt(old,c,size,v)) ->
  (&answer:S.Atom -> {v == S.Good{answer} : S.Value}):
  (+k,picked,low,min,large,short,done) = rebuilt
  (S.Field{57n,S.Table{Copy.rebuilt(k,old,V.cells())},S.Field{58n,S.Word{c},S.EmptyRecord{}}},done)

def Safety.total(p0,p1,allowed):
  +p0 = p0
  +p1 = p1
  total(p0,p1,C.loop(1n+S.rows(p0),P.record(p0,p1),1024n),M.run(p0,p1),L.rebuild(p0,p1,allowed))

def Safety.satisfiable():
  ([[0n,0n,1n]],1n,{==})

def translation(+old: W.Rows(), +c: Nat) ->
  {M.run(old,c) == Goose.eval(Capture.tree(),Capture.inputs(old,c),S.Exact{}) : S.Value}:
  Agreement.translation(old,c)
