import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./SpanInput.bend as F
import ./SpanWalk.bend as X
import ./SpanWords.bend as Words

def raw(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>,+p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(a,b),p) == F.same(a,b,p) : S.Value}:
  %X.walk(True{},1n+S.rows(a),C.inputs(a,b),S.word(0n),p) :
    {G.eval(C.tree(),C.inputs(a,b),p) ==
     S.choose(S.bit(Nat.is_ne(S.rows(a),S.rows(b))),S.bit(False{}),_) : S.Value}
  {==}

def model(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>) ->
  {M.run(a,b) == S.predicate(F.same(a,b,S.Exact{})) : Maybe<&2,Bool>}:
  %X.walk(False{},1n+S.rows(a),C.inputs(a,b),S.word(0n),S.Exact{}) :
    {M.run(a,b) == S.predicate(S.choose(S.bit(Nat.is_ne(S.rows(a),S.rows(b))),S.bit(False{}),_)) : Maybe<&2,Bool>}
  {==}

def translation(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>) ->
  {M.run(a,b) == S.predicate(G.eval(C.tree(),C.inputs(a,b),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(a,b),S.Exact{}),F.same(a,b,S.Exact{}),
     raw(a,b,S.Exact{})) : {M.run(a,b) == S.predicate(_) : Maybe<&2,Bool>}
  model(a,b)

def L.compare(a,b):
  +a = a
  +b = b
  %Words.compare(a,b) : {M.run(a,b) == S.predicate(_) : Maybe<&2,Bool>}
  model(a,b)

def Safety.total(a,b):
  +a = a
  +b = b
  (Words.result(a,b),L.compare(a,b))

def L.elements(a,b,fits):
  +a = a
  +b = b
  +pairs = F.all(S.rows(a),0n,F.Specs{a,b})
  %fits : {M.run(a,b) == Some{Bool.and(Nat.is_eq(S.rows(a),S.rows(b)),Bool.or(_,pairs))} : Maybe<&2,Bool>}
  L.compare(a,b)
