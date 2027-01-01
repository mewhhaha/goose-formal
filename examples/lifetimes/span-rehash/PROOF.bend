import Base
import ./ListCalls.bend as Calls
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
import ./Signed.bend as Z

def starts(+old: W.Rows(), +c: Nat) ->
  {M.run(old,c) == Build.dispatch(old,c,V.cells(),C.loop(1n+S.rows(old),P.record(old,c),256n)) : S.Value}:
  {==}

def prepared(+old: W.Rows(), +c: Nat, conditions: G.Conditions(old,c)) -> L.Rebuilt(old,c,C.loop(1n+S.rows(old),P.record(old,c),256n),M.run(old,c)):
  (few,old_size,bounded,within) = conditions
  +r = P.record(old,c)
  Build.finish(old,c,C.loop(1n+S.rows(old),r,256n),M.run(old,c),starts(old,c),within,old_size,
    C.begin(r,S.rows(old),c,{==},few,bounded))

def L.rebuild(old,c,ok):
  prepared(old,c,G.take(old,c,G.short(Bool.not(Z.high(30n,1n+c)),G.checked(old,c),ok)))

def Safety.total(p0,p1,allowed):
  +p0 = p0
  +p1 = p1
  Build.total(p0,p1,C.loop(1n+S.rows(p0),P.record(p0,p1),256n),M.run(p0,p1),L.rebuild(p0,p1,allowed))

def Safety.calls(p0,p1,allowed):
  +p0 = p0
  +p1 = p1
  Calls.calls(p0,p1,M.run(p0,p1),L.rebuild(p0,p1,allowed))

def Safety.satisfiable():
  ([[0n,0n,1n]],1n,{==})

def translation(+old: W.Rows(), +c: Nat) ->
  {M.run(old,c) == Goose.eval(Capture.tree(),Capture.inputs(old,c),S.Exact{}) : S.Value}:
  Agreement.translation(old,c)
