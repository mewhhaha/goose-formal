import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./SpanInput.bend as F
import ./SpanWindow.bend as Window

def cursor() -> Nat:
  4n

def bound() -> Nat:
  3n

def input(+e: G.Env) -> F.Input:
  F.Bytes{G.lookup(e,0n),G.lookup(e,1n),G.lookup(e,3n)}

def scan(n: Nat, +e: G.Env, v: S.Value) -> S.Value:
  M.scan(n,G.lookup(e,0n),G.lookup(e,1n),G.lookup(e,2n),G.lookup(e,3n),v)

type Slices is Data:
  Slices{left: List<&2,Nat>, right: List<&2,Nat>}

def task(pair: Slices, at: Nat) -> F.Task:
  match pair:
    case Slices{a,b}: F.Pattern{a,at,b}

def answer() -> Nat:
  4n

law compare:
  for +buf: List<&2,Nat>
  for +at: Nat
  for +to: Nat
  for +pat: List<&2,Nat>
  for ok: {G.eval(Req.entry(),C.inputs(buf,at,to,pat),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(buf,at,to,pat) == Some{Window.result(buf,S.bits64(at),S.bits64(to),pat)} : Maybe<&2,Bool>}
