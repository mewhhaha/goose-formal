import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Signed.bend as Z
import ./ImageTypeRule.bend as X
import ./ImageGraph.bend as H
import ./SizeClass.bend as D
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeGraph.bend as A
import ./Token.bend as V

def either(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def combined(+a: Bool,+b: Bool) ->
  {either(S.bit(a),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case False{}: {==}
    case True{}: {==}

def Allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) -> Data:
  {G.eval(Q.entry(),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}

def rest(e: G.Expr) -> G.Expr:
  match e:
    case G.Binary{S.Or{},_,G.Binary{S.And{},_,x}}: x
    case _: G.Abort{}

def extra(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,id: Nat) -> S.Value:
  G.execute(rest(Q.entry()),C.inputs(xs,ys,id),S.Exact{})

def requirements(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
                 ok: Allowed(xs,ys,id),out: {X.outside(S.bits64(id),ys) == False{} : Bool}) ->
  {S.choose(S.bit(A.allowed(xs,ys,S.bits64(id))),extra(xs,ys,id),S.bit(False{})) == S.bit(True{}) : S.Value}:
  +i = S.bits64(id)
  +v = S.choose(S.bit(A.allowed(xs,ys,i)),extra(xs,ys,id),S.bit(False{}))
  %out : {either(S.bit(_),v) == S.bit(True{}) : S.Value}
  %combined(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys)))) : {either(_,v) == S.bit(True{}) : S.Value}
  ok

def first(+a: Bool,+v: S.Value,ok: {S.choose(S.bit(a),v,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: V.enabled(True{},False{},V.yes(S.bit(False{}),ok))

def layout(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
           ok: Allowed(xs,ys,id),out: {X.outside(S.bits64(id),ys) == False{} : Bool}) ->
  {A.allowed(xs,ys,S.bits64(id)) == True{} : Bool}:
  first(A.allowed(xs,ys,S.bits64(id)),extra(xs,ys,id),requirements(xs,ys,id,ok,out))

def bounds(xs: List<&2,List<&2,Nat>>,+d: Nat) -> Bool:
  Bool.and(D.nonnegative(d),Nat.is_lt(d,S.rows(xs)))

def contract(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.and(bounds(xs,S.cell(S.row_at(ys,i),3n)),H.allowed(xs,ys,i))

def both(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def check(+live: Bool,k: Nat,+d: Nat,size: Nat,graph: Bool) -> S.Value:
  +v = S.within(live,S.word(d))
  +tag = S.within(live,S.word(k))
  either(S.invert(S.binary(S.Eq{},S.Exact{},tag,S.word(8n))),both(both(
    S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),S.binary(S.Lt{},S.Exact{},v,S.word(size))),S.bit(graph)))

def accepted(+a: Bool,+b: Bool,+c: Bool) ->
  {both(both(S.bit(a),S.bit(b)),S.bit(c)) == S.bit(Bool.and(Bool.and(a,b),c)) : S.Value}:
  match a b:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def guarded(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
            inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
            kind: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool}) ->
  {extra(xs,ys,id) == S.bit(contract(xs,ys,S.bits64(id))) : S.Value}:
  +i = S.bits64(id)
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +g = H.allowed(xs,ys,i)
  +a = D.nonnegative(d)
  +b = Nat.is_lt(d,S.rows(xs))
  +goal = S.bit(contract(xs,ys,i))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) : {check(_,k,d,S.rows(xs),g) == goal : S.Value}
  %Equal.sym(Bool,Nat.is_eq(k,8n),True{},kind) :
    {either(S.invert(S.bit(_)),both(both(S.bit(a),S.bit(b)),S.bit(g))) == goal : S.Value}
  accepted(a,b,g)

def structure(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
              +ok: Allowed(xs,ys,id),+out: {X.outside(S.bits64(id),ys) == False{} : Bool},
              inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
              kind: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool}) ->
  {contract(xs,ys,S.bits64(id)) == True{} : Bool}:
  +i = S.bits64(id)
  +v = S.bit(contract(xs,ys,i))
  V.enabled(True{},contract(xs,ys,i),V.yes(v,
    %guarded(xs,ys,id,inside,kind) : {_ == S.bit(True{}) : S.Value}
    %layout(xs,ys,id,ok,out) : {S.choose(S.bit(_),extra(xs,ys,id),S.bit(False{})) == S.bit(True{}) : S.Value}
    requirements(xs,ys,id,ok,out)))
