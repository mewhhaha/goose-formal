import Base
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./ImageTypeRule.bend as X
import ./ImageTypeExpr.bend as E
import ./ImageTypeCache.bend as K
import ./ImageTypeTotal.bend as T
import ./SizeGraph.bend as A
import ./ImageGraph.bend as H
import ./SizeDecision.bend as D
import ./Token.bend as V

def Allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Data:
  {G.eval(Q.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}

def both(+a: Bool,+b: Bool) ->
  {S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def contract(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(Q.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(T.allowed(xs,ys,S.bits64(i))) : S.Value}:
  +j = S.bits64(i)
  +a = A.allowed(xs,ys,j)
  +b = H.allowed(xs,ys,j)
  +v = S.bit(T.allowed(xs,ys,j))
  %Equal.sym(S.Value,E.guard(j,ys),S.bit(X.outside(j,ys)),K.guard(j,ys)) :
    {E.either(_,S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b))) == v : S.Value}
  %Equal.sym(S.Value,S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)),S.bit(Bool.and(a,b)),both(a,b)) :
    {E.either(S.bit(X.outside(j,ys)),_) == v : S.Value}
  D.either(X.outside(j,ys),Bool.and(a,b))

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: Allowed(xs,ys,i)) ->
  {T.allowed(xs,ys,S.bits64(i)) == True{} : Bool}:
  +b = T.allowed(xs,ys,S.bits64(i))
  V.enabled(True{},b,V.yes(S.bit(b),(%contract(xs,ys,i) : {_ == S.bit(True{}) : S.Value} ok)))
