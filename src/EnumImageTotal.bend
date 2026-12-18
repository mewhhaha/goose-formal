import Base
import ./Semantics.bend as S
import ./ImageTypeRule.bend as X
import ./ImageTypeExpr.bend as E
import ./ImageTypeCache.bend as K
import ./ImageTypeTotal.bend as V
import ./ImageTypeDispatch.bend as U
import ./ImageGraph.bend as H
import ./SizeGraph.bend as L
import ./Token.bend as Token
import ./Goose.bend as G
import ./Contracts.bend as Contracts
import ./Requires.bend as Q
import ./Capture.bend as C
import ./Model.bend as M
import ./EnumImageSource.bend as Z

def Allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) -> Data:
  {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}

def both(+a: Bool,+b: Bool) ->
  {S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def ranked(a: Bool,b: Bool) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b))

def check(out: S.Value,+inside: Bool,k: Nat,a: Bool,b: Bool) -> S.Value:
  E.either(out,S.binary(S.And{},S.Exact{},S.bit(inside),
    E.either(S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(k)),S.word(9n)),ranked(a,b))))

def test(out: S.Value,inside: Bool,k: Nat) -> S.Value:
  E.eq(S.choose(out,S.word(0n),S.within(inside,S.word(k))),9n)

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,ok: Allowed(xs,ys,id)) ->
  Token.Active(check(S.bit(X.outside(S.bits64(id),ys)),Nat.is_lt(S.bits64(id),S.rows(ys)),U.key(ys,S.bits64(id)),
    L.allowed(xs,ys,S.bits64(id)),H.allowed(xs,ys,S.bits64(id)))):
  +i = S.bits64(id)
  %K.guard(i,ys) :
    Token.Active(check(_,Nat.is_lt(i,S.rows(ys)),U.key(ys,i),L.allowed(xs,ys,i),H.allowed(xs,ys,i)))
  Token.yes(G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}),ok)

def select(-T: Type,+en: Bool,+a: Bool,+b: Bool,
           ok: Token.Active(E.either(S.bit(Bool.not(en)),ranked(a,b))),
           no: {S.bit(en) == S.bit(False{}) : S.Value} -> T,
           yes: {S.bit(en) == S.bit(True{}) : S.Value} -> {Bool.and(a,b) == True{} : Bool} -> T) -> T:
  match en:
    case False{}: no({==})
    case True{}:
      yes({==},Token.enabled(a,b,ok))

def split(-T: Type,+out: Bool,+inside: Bool,+k: Nat,+a: Bool,+b: Bool,
          ok: Token.Active(check(S.bit(out),inside,k,a,b)),
          no: {test(S.bit(out),inside,k) == S.bit(False{}) : S.Value} -> T,
          yes: {test(S.bit(out),inside,k) == S.bit(True{}) : S.Value} ->
               {Bool.or(out,Bool.and(a,b)) == True{} : Bool} -> T) -> T:
  match out inside:
    case True{} _: no({==})
    case False{} False{}: match ok:
    case False{} True{}: select(T,Nat.is_eq(k,9n),a,b,ok,no,yes)

def branch(-T: Type,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,ok: Allowed(xs,ys,id),
           no: {E.eq(E.kind(ys,S.bits64(id)),9n) == S.bit(False{}) : S.Value} -> T,
           yes: {E.eq(E.kind(ys,S.bits64(id)),9n) == S.bit(True{}) : S.Value} ->
                {V.allowed(xs,ys,S.bits64(id)) == True{} : Bool} -> T) -> T:
  +i = S.bits64(id)
  +in_range = Nat.is_lt(i,S.rows(ys))
  +k = U.key(ys,i)
  split(T,X.outside(i,ys),in_range,k,L.allowed(xs,ys,i),H.allowed(xs,ys,i),checked(xs,ys,id,ok),
    h => no((%Equal.sym(S.Value,E.guard(i,ys),S.bit(X.outside(i,ys)),K.guard(i,ys)) :
      {test(_,in_range,k) == S.bit(False{}) : S.Value} h)),
    h => yes((%Equal.sym(S.Value,E.guard(i,ys),S.bit(X.outside(i,ys)),K.guard(i,ys)) :
      {test(_,in_range,k) == S.bit(True{}) : S.Value} h)))

def selected(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+b: Bool,
             test: {E.eq(E.kind(ys,S.bits64(id)),9n) == S.bit(b) : S.Value}) ->
  {M.run(xs,ys,id) == S.choose(S.bit(b),X.result(S.Exact{},xs,ys,S.bits64(id)),X.value(xs,X.Flagged{False{},ys})) : S.Value}:
  %test : {M.run(xs,ys,id) == S.choose(_,X.result(S.Exact{},xs,ys,S.bits64(id)),X.value(xs,X.Flagged{False{},ys})) : S.Value}
  Z.classified(xs,ys,id)

def outside(+ys: List<&2,List<&2,Nat>>,+i: Nat,out: {X.outside(i,ys) == True{} : Bool}) ->
  {E.eq(E.kind(ys,i),9n) == S.bit(False{}) : S.Value}:
  %Equal.sym(S.Value,E.guard(i,ys),S.bit(X.outside(i,ys)),K.guard(i,ys)) :
    {E.eq(S.choose(_,S.word(0n),E.column(ys,i,0n)),9n) == S.bit(False{}) : S.Value}
  %Equal.sym(Bool,X.outside(i,ys),True{},out) :
    {E.eq(S.choose(S.bit(_),S.word(0n),E.column(ys,i,0n)),9n) == S.bit(False{}) : S.Value}
  {==}

def tag(+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,out: {X.outside(i,ys) == False{} : Bool},
        inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},en: {Nat.is_eq(U.key(ys,i),9n) == b : Bool}) ->
  {E.eq(E.kind(ys,i),9n) == S.bit(b) : S.Value}:
  %Equal.sym(S.Value,E.kind(ys,i),S.word(U.key(ys,i)),U.kind(ys,i,out,inside)) :
    {E.eq(_,9n) == S.bit(b) : S.Value}
  %en : {S.bit(Nat.is_eq(U.key(ys,i),9n)) == S.bit(_) : S.Value} {==}

def total(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,ok: Allowed(xs,ys,id)) ->
  V.Output(xs,M.run(xs,ys,id)):
  +i = S.bits64(id)
  branch(V.Output(xs,M.run(xs,ys,id)),xs,ys,id,ok,
    skip => (False{},ys,selected(xs,ys,id,False{},skip)),
    hit => allowed => V.observe(xs,M.run(xs,ys,id),X.run(S.Exact{},xs,ys,i),V.total(xs,ys,i,allowed),
      selected(xs,ys,id,True{},hit)))
