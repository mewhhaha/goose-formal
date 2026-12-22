import Base
import ./Signed.bend as Z
import ./ImageTypeRule.bend as X
import ./ImageGraph.bend as H
import ./SizeClass.bend as D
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

# The caller passes a table cell directly. Only a public ABI input
# receives bits64, so nested calls and their checks use an unmodified i.
def extra(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  +r = S.row_at(ys,i)
  check(Nat.is_lt(i,S.rows(ys)),S.cell(r,0n),S.cell(r,3n),S.rows(xs),H.allowed(xs,ys,i))

def require(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  +out = either(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(Cmp.is_ge(Z.compare(i,S.rows(ys)))))
  either(out,both(S.bit(A.allowed(xs,ys,i)),extra(xs,ys,i)))

def Raw(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> Data:
  {require(xs,ys,i) == S.bit(True{}) : S.Value}

def Allowed(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,id: Nat) -> Data:
  Raw(xs,ys,S.bits64(id))

def requirements(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
                 ok: Raw(xs,ys,i),out: {X.outside(i,ys) == False{} : Bool}) ->
  {S.choose(S.bit(A.allowed(xs,ys,i)),extra(xs,ys,i),S.bit(False{})) == S.bit(True{}) : S.Value}:
  +v = S.choose(S.bit(A.allowed(xs,ys,i)),extra(xs,ys,i),S.bit(False{}))
  %out : {either(S.bit(_),v) == S.bit(True{}) : S.Value}
  %combined(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys)))) : {either(_,v) == S.bit(True{}) : S.Value}
  ok

def first(+a: Bool,+v: S.Value,ok: {S.choose(S.bit(a),v,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: V.enabled(True{},False{},V.yes(S.bit(False{}),ok))

def raw_layout(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
               ok: Raw(xs,ys,i),out: {X.outside(i,ys) == False{} : Bool}) ->
  {A.allowed(xs,ys,i) == True{} : Bool}:
  first(A.allowed(xs,ys,i),extra(xs,ys,i),requirements(xs,ys,i,ok,out))

def guarded(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
            kind: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool}) ->
  {extra(xs,ys,i) == S.bit(contract(xs,ys,i)) : S.Value}:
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

def structure(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              +ok: Raw(xs,ys,i),+out: {X.outside(i,ys) == False{} : Bool},
              inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
              kind: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool}) ->
  {contract(xs,ys,i) == True{} : Bool}:
  +v = S.bit(contract(xs,ys,i))
  V.enabled(True{},contract(xs,ys,i),V.yes(v,
    %guarded(xs,ys,i,inside,kind) : {_ == S.bit(True{}) : S.Value}
    %raw_layout(xs,ys,i,ok,out) : {S.choose(S.bit(_),extra(xs,ys,i),S.bit(False{})) == S.bit(True{}) : S.Value}
    requirements(xs,ys,i,ok,out)))

def layout(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
           ok: Allowed(xs,ys,id),out: {X.outside(S.bits64(id),ys) == False{} : Bool}) ->
  {A.allowed(xs,ys,S.bits64(id)) == True{} : Bool}:
  raw_layout(xs,ys,S.bits64(id),ok,out)
