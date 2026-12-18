import Base
import ./Semantics.bend as S
import ./Bounds.bend as A
import ./Token.bend as T
import ./TokenMachine.bend as TM
import ./Model.bend as M
import ./Wasm.bend as W
import ./KeyLoop.bend as Loop
import ./KeySource.bend as Src
import ./Window.bend as Win

# Factor out the bounds tests from the inlined bytes_hash. The
# checked region here is the same one used by token_text.
def call(v: S.Value) -> S.Value:
  Src.masked(M.callee0(v))

def pack(+a: Win.Range, p: Nat, m: Nat, ls: W.Locals) -> S.Value:
  S.choose(S.bit(Win.fits(a)),Loop.first(a,p,m,ls),S.Fault{})

def bounds(ok: Bool, +v: S.Value, +out: S.Value, proof: A.Truth(ok) -> {out == call(v) : S.Value}) ->
  {S.choose(S.bit(ok),out,S.Fault{}) == call(S.choose(S.bit(ok),v,S.Fault{})) : S.Value}:
  match ok:
    case True{}: proof(Unit{})
    case False{}: {==}

def guard(bad: Bool, +out: S.Value, +v: S.Value, eq: {out == call(v) : S.Value}) ->
  {S.choose(S.bit(bad),S.Fault{},out) == call(S.choose(S.bit(bad),S.Fault{},v)) : S.Value}:
  match bad:
    case True{}: {==}
    case False{}: eq

def wasm(+data: List<&2,Nat>, +lo: Nat, +hi: Nat, p: Nat, m: Nat, ls: W.Locals) -> S.Value:
  TM.test(W.greater(lo,hi),W.greater(hi,S.count(data)),
    pack(Win.Part{lo,S.difference(64n,hi,lo),data},p,m,ls))

def agree(+data: List<&2,Nat>, +row: List<&2,Nat>, +p: Nat, +m: Nat, +ls: W.Locals) ->
  {wasm(data,T.start(row),T.stop(row),p,m,ls) == call(Src.view(data,row)) : S.Value}:
  +lo = T.start(row)
  +hi = T.stop(row)
  +n = S.difference(64n,hi,lo)
  +a : Win.Range = Win.Part{lo,n,data}
  %TM.slice(data,lo,hi) : {wasm(data,lo,hi,p,m,ls) == call(_) : S.Value}
    guard(Bool.or(W.greater(lo,hi),W.greater(hi,S.count(data))),pack(a,p,m,ls),TM.region(lo,n,S.count(data),data),
      bounds(Win.fits(a),Win.view(a),Loop.first(a,p,m,ls),ok => Loop.run(a,p,m,ls,ok)))
