import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./SpanInput.bend as F
import ./SpanWalk.bend as X
import ./SpanWindow.bend as Window

def raw(+buf: List<&2,Nat>, +at: Nat, +to: Nat, +pat: List<&2,Nat>,+p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(buf,at,to,pat),p) == F.matches(buf,S.bits64(at),S.bits64(to),pat,p) : S.Value}:
  %X.walk(True{},1n+S.count(pat),C.inputs(buf,at,to,pat),S.word(0n),p) :
    {G.eval(C.tree(),C.inputs(buf,at,to,pat),p) ==
     S.choose(F.guard(p,S.bits64(at),S.count(pat),S.bits64(to)),S.bit(False{}),_) : S.Value}
  {==}

def model(+buf: List<&2,Nat>, +at: Nat, +to: Nat, +pat: List<&2,Nat>) ->
  {M.run(buf,at,to,pat) == S.predicate(F.matches(buf,S.bits64(at),S.bits64(to),pat,S.Exact{})) : Maybe<&2,Bool>}:
  %X.walk(False{},1n+S.count(pat),C.inputs(buf,at,to,pat),S.word(0n),S.Exact{}) :
    {M.run(buf,at,to,pat) == S.predicate(S.choose(F.guard(S.Exact{},S.bits64(at),S.count(pat),S.bits64(to)),S.bit(False{}),_)) : Maybe<&2,Bool>}
  {==}

def translation(+buf: List<&2,Nat>, +at: Nat, +to: Nat, +pat: List<&2,Nat>) ->
  {M.run(buf,at,to,pat) == S.predicate(G.eval(C.tree(),C.inputs(buf,at,to,pat),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(buf,at,to,pat),S.Exact{}),F.matches(buf,S.bits64(at),S.bits64(to),pat,S.Exact{}),
     raw(buf,at,to,pat,S.Exact{})) : {M.run(buf,at,to,pat) == S.predicate(_) : Maybe<&2,Bool>}
  model(buf,at,to,pat)

def L.compare(buf,at,to,pat,ok):
  +buf = buf
  +at = at
  +to = to
  +pat = pat
  %Window.compare(buf,S.bits64(at),S.bits64(to),pat,ok) : {M.run(buf,at,to,pat) == S.predicate(_) : Maybe<&2,Bool>}
  model(buf,at,to,pat)

def Safety.total(buf,at,to,pat,ok):
  +buf = buf
  +at = at
  +to = to
  +pat = pat
  (Window.result(buf,S.bits64(at),S.bits64(to),pat),L.compare(buf,at,to,pat,ok))

def Safety.satisfiable():
  ([],0n,0n,[],{==})
