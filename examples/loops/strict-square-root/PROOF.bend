import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LoopAgreement.bend as Agreement
import ./FloatFold.bend as F
import ./IntervalTotal.bend as I
import ./SquareSearch.bend as Q
import ./SquareWidth.bend as W
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Model.bend as M

def allowed(+u: Nat) -> {S.allowed(63n,S.word(u)) == 65n : Nat}:
  match u:
    case 0n: {==}
    case 1n+i: {==}

def bounded(+u: Nat,+f: Nat,eq: {f == Q.fuel(11n,53n) : Nat}) ->
  L.Answer(u,Q.run(f,u,0n,Nat.add(0n,1025n))):
  %Equal.sym(Nat,f,Q.fuel(11n,53n),eq) : L.Answer(u,Q.run(_,u,0n,Nat.add(0n,1025n)))
  Q.search(11n,53n,u,0n,1025n,W.initial(),I.inside(1025n,1026n,F.self(1025n)),{==},{==})

def observed(+u: Nat) -> L.Answer(u,Q.run(S.allowed(63n,S.word(u)),u,0n,1025n)):
  bounded(u,S.allowed(63n,S.word(u)),allowed(u))

def L.rounded(ub):
  observed(S.bits64(ub))

def result(+u: Nat,+v: S.Value,proof: L.Answer(u,v)) ->
  (&answer:S.Atom -> {v == S.Good{answer} : S.Value}):
  (x,eq,cap,low,high) = proof
  (S.Word{x},eq)

def Safety.total(ub):
  +ub = ub
  result(S.bits64(ub),M.run(ub),L.rounded(ub))

def translation(+u: Nat) ->
  {M.run(u) == G.eval(C.tree(),C.inputs(u),S.Exact{}) : S.Value}:
  Agreement.translation(u)
