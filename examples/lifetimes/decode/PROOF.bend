import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./FormalAdmit.bend as A
import ./FormalComplete.bend as I
import ./FormalEntry.bend as E
import ./FormalSource.bend as U
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as M
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./SymbolThreshold.bend as H

def translation(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat) ->
  {M.run(xs,s,f,e) == G.eval(C.tree(),C.inputs(xs,s,f,e),S.Exact{}) : S.Value}:
  U.translation(xs,s,f,e)

def L.decode(xs,s,f,e,allowed):
  +xs = xs
  +s = s
  +f = f
  +e = e
  E.exact(xs,s,f,e,A.accepted(xs,s,f,e,allowed))

def result(-model: S.Value,+v: Nat,ok: {model == S.word(v) : S.Value}) ->
  (&answer:S.Atom -> {model == S.Good{answer} : S.Value}):
  (S.Word{v},ok)

def Safety.total(xs,s,f,e,allowed):
  +xs = xs
  +s = s
  +f = f
  +e = e
  result(M.run(xs,s,f,e),E.expected(xs,s,f,e,B.value(B.expand(H.groups(),64n))),
    L.decode(xs,s,f,e,allowed))

def direct(q: Nat) -> E.allowed([],0n,0n,0n,q):
  Unit{}

def Safety.satisfiable():
  ([],0n,0n,0n,I.accepts([],0n,0n,0n,direct(B.value(B.expand(H.groups(),64n)))))
