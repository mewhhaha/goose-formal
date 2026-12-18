import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Model.bend as M
import ./SpanInput.bend as F
import ./SpanWords.bend as Words

def cursor() -> Nat:
  2n

def bound() -> Nat:
  0n

def input(+e: G.Env) -> F.Input:
  F.Words{G.lookup(e,0n),G.lookup(e,1n)}

def scan(n: Nat, +e: G.Env, v: S.Value) -> S.Value:
  M.scan(n,G.lookup(e,0n),G.lookup(e,1n),v)

type Slices is Data:
  Slices{left: List<&2,List<&2,Nat>>, right: List<&2,List<&2,Nat>>}

def task(pair: Slices, at: Nat) -> F.Task:
  match pair:
    case Slices{a,b}: F.Specs{a,b}

def answer() -> Nat:
  2n

law compare:
  for +a: List<&2,List<&2,Nat>>
  for +b: List<&2,List<&2,Nat>>
  {M.run(a,b) == Some{Words.result(a,b)} : Maybe<&2,Bool>}

law elements:
  for +a: List<&2,List<&2,Nat>>
  for +b: List<&2,List<&2,Nat>>
  for fits: {Z.high(63n,S.rows(a)) == False{} : Bool}
  {M.run(a,b) == Some{Bool.and(Nat.is_eq(S.rows(a),S.rows(b)),F.all(S.rows(a),0n,F.Specs{a,b}))} : Maybe<&2,Bool>}
