import Base
import ./Bounds.bend as A
import ./ByteScan.bend as E
import ./Names.bend as N
import ./Semantics.bend as S
import ./Token.bend as T
import ./Signed.bend as Z
import ./TokenCompare.bend as K
import ./TokenMachine.bend as P
import ./TokenWindow.bend as X
import ./Window.bend as V

# Interpret the exits of one token lookup under any continuation
# that propagates faults. Its normal continuation may assume a valid
# interval. Both empty exits receive precisely the empty text.
def interval(+data: List<&2,Nat>, +r: List<&2,Nat>, hit: S.Value) -> S.Value:
  K.guarded(K.reject(data,r),V.fits(K.part(data,r)),hit)

def guarded(+bad: Bool, +ok: Bool, +v: S.Value, +hit: S.Value, f: @+v:S.Value -> S.Value,
            abort: {S.Fault{} == f(S.Fault{}) : S.Value},
            good: A.Truth(ok) -> {hit == f(v) : S.Value}) ->
  {K.guarded(bad,ok,hit) == f(K.guarded(bad,ok,v)) : S.Value}:
  match bad ok:
    case True{} _:
      abort
    case False{} False{}:
      abort
    case False{} True{}:
      good(Unit{})

def use(+data: List<&2,Nat>, +r: List<&2,Nat>, +hit: S.Value, f: @+v:S.Value -> S.Value,
        abort: {S.Fault{} == f(S.Fault{}) : S.Value},
        good: V.Valid(K.part(data,r)) -> {hit == f(V.view(K.part(data,r))) : S.Value}) ->
  {interval(data,r,hit) == f(T.read(data,r,True{})) : S.Value}:
  +a = K.part(data,r)
  %P.slice(data,T.start(r),T.stop(r)) : {interval(data,r,hit) == f(_) : S.Value}
  guarded(K.reject(data,r),V.fits(a),V.view(a),hit,f,abort,good)

def route(neg: Bool, past: Bool, order: Cmp, data: List<&2,Nat>, r: List<&2,Nat>,
          x: S.Value, y: S.Value, z: S.Value) -> S.Value:
  S.choose(S.bit(neg),x,S.choose(S.bit(Bool.not(past)),K.checked(order,interval(data,r,z)),y))

def lookup(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, x: S.Value, y: S.Value, z: S.Value) -> S.Value:
  +a = N.load(rows,id)
  route(N.neg(a),N.past(a),Nat.cmp(id,S.rows(rows)),data,N.row(a),x,y,z)

def get(+neg: Bool, +past: Bool, +order: Cmp, +data: List<&2,Nat>, +r: List<&2,Nat>,
        +x: S.Value, +y: S.Value, +z: S.Value, f: @+v:S.Value -> S.Value,
        abort: {S.Fault{} == f(S.Fault{}) : S.Value},
        low: {x == f(S.view(Nil{})) : S.Value}, high: {y == f(S.view(Nil{})) : S.Value},
        good: A.Truth(Bool.not(Bool.or(neg,past))) -> V.Valid(K.part(data,r)) ->
          {z == f(V.view(K.part(data,r))) : S.Value}) ->
  {route(neg,past,order,data,r,x,y,z) ==
   f(S.choose(T.logic(neg,past),S.view(Nil{}),T.read(data,r,Cmp.is_lt(order)))) : S.Value}:
  match neg past order:
    case True{} _ _:
      low
    case False{} True{} _:
      high
    case False{} False{} EQ{}:
      abort
    case False{} False{} GT{}:
      abort
    case False{} False{} LT{}:
      use(data,r,z,f,abort,good(Unit{}))

def read(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +x: S.Value, +y: S.Value, +z: S.Value,
         f: @+v:S.Value -> S.Value, abort: {S.Fault{} == f(S.Fault{}) : S.Value},
         low: {x == f(S.view(Nil{})) : S.Value}, high: {y == f(S.view(Nil{})) : S.Value},
         good: A.Truth(Bool.not(N.missing(N.load(rows,id)))) -> V.Valid(K.part(data,S.row_at(rows,id))) ->
           {z == f(V.view(K.part(data,S.row_at(rows,id)))) : S.Value}) ->
  {lookup(data,rows,id,x,y,z) == f(N.text(data,N.load(rows,id))) : S.Value}:
  +a = N.load(rows,id)
  get(N.neg(a),N.past(a),Nat.cmp(id,S.rows(rows)),data,S.row_at(rows,id),x,y,z,f,abort,low,high,good)

def impossible(+a: Bool, +b: Bool, missing: A.Truth(Bool.or(a,b)),
               left: A.Truth(Bool.not(a)), right: A.Truth(Bool.not(b))) -> Empty:
  match a b:
    case True{} _:
      match left:
    case False{} True{}:
      match right:
    case False{} False{}:
      match missing:

# The emitted guard leaves the block at the first non-identifier
# or nonpositive key. Only the fallthrough returns key equality.
def tests(a: Bool, b: Bool, c: Bool, d: Bool, equal: S.Value, +slow: S.Value) -> S.Value:
  S.choose(S.bit(a),slow,S.choose(S.bit(b),slow,S.choose(S.bit(c),slow,S.choose(S.bit(d),slow,equal))))

def interned(+a: N.Ref, +b: N.Ref, slow: S.Value) -> S.Value:
  tests(Nat.is_ne(N.kind(a),1n),Nat.is_ne(N.kind(b),1n),Cmp.is_le(Z.compare32(N.key(a),0n)),
    Cmp.is_le(Z.compare32(N.key(b),0n)),S.bit(Nat.is_eq(N.key(a),N.key(b))),slow)

def normal(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, cmp: S.Value) -> S.Value:
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  K.checked(Nat.cmp(i,S.rows(rows)),K.checked(Nat.cmp(j,S.rows(rows)),interned(a,b,
    interval(data,N.row(a),interval(data,N.row(b),cmp)))))

def exits(+x: Bool, +y: Bool, +a: Cmp, +b: Cmp, +same: S.Value, +slow: S.Value) ->
  {tests(Bool.not(x),Bool.not(y),Cmp.is_le(a),Cmp.is_le(b),same,slow) ==
   S.choose(S.bit(N.both(x,y,Cmp.is_gt(a),Cmp.is_gt(b))),same,slow) : S.Value}:
  match x y a b:
    case False{} _ _ _:
      {==}
    case True{} False{} _ _:
      {==}
    case True{} True{} LT{} _:
      {==}
    case True{} True{} EQ{} _:
      {==}
    case True{} True{} GT{} LT{}:
      {==}
    case True{} True{} GT{} EQ{}:
      {==}
    case True{} True{} GT{} GT{}:
      {==}

def witnesses(+a: V.Range, +b: V.Range, +hit: S.Value, left: V.Valid(a), right: V.Valid(b),
              checked: V.Valid(a) -> V.Valid(b) -> {hit == S.bit(V.same(a,b)) : S.Value}) ->
  {hit == E.plain(V.view(a),V.view(b)) : S.Value}:
  V.again(V.fits(a),{hit == E.plain(V.view(a),V.view(b)) : S.Value},left,x => u =>
    V.again(V.fits(b),{hit == E.plain(V.view(a),V.view(b)) : S.Value},right,y => v =>
      Equal.trans(S.Value,hit,S.bit(V.same(a,b)),E.plain(V.view(a),V.view(b)),checked(x)(y),
        Equal.sym(S.Value,E.plain(V.view(a),V.view(b)),S.bit(V.same(a,b)),V.compare(a,b,u,v)))))

def Checked(+data: List<&2,Nat>, +r: List<&2,Nat>, +s: List<&2,Nat>, hit: S.Value) -> Type:
  V.Valid(K.part(data,r)) -> V.Valid(K.part(data,s)) ->
    {hit == S.bit(V.same(K.part(data,r),K.part(data,s))) : S.Value}

def windows(+data: List<&2,Nat>, +r: List<&2,Nat>, +s: List<&2,Nat>, +hit: S.Value, checked: Checked(data,r,s,hit)) ->
  {interval(data,r,interval(data,s,hit)) == E.plain(T.read(data,r,True{}),T.read(data,s,True{})) : S.Value}:
  +a = K.part(data,r)
  +b = K.part(data,s)
  use(data,r,interval(data,s,hit),+x => E.plain(x,T.read(data,s,True{})),{==},u =>
    use(data,s,hit,+y => E.plain(V.view(a),y),{==},v => witnesses(a,b,hit,u,v,checked)))

def key(+a: N.Ref, +b: N.Ref, +hit: S.Value, +slow: S.Value, fallback: {hit == slow : S.Value}) ->
  {interned(a,b,hit) == S.choose(N.guard(S.Good{S.Row{N.row(a)}},S.Good{S.Row{N.row(b)}}),
    S.bit(Nat.is_eq(N.key(a),N.key(b))),slow) : S.Value}:
  +x = Nat.is_eq(N.kind(a),1n)
  +y = Nat.is_eq(N.kind(b),1n)
  +p = Z.compare32(N.key(a),0n)
  +q = Z.compare32(N.key(b),0n)
  +eq = S.bit(Nat.is_eq(N.key(a),N.key(b)))
  +g = N.guard(S.Good{S.Row{N.row(a)}},S.Good{S.Row{N.row(b)}})
  %fallback : {interned(a,b,hit) == S.choose(g,eq,_) : S.Value}
  %Equal.sym(S.Value,g,S.bit(N.coded(a,b)),N.folded(x,y,Cmp.is_gt(p),Cmp.is_gt(q))) :
    {interned(a,b,hit) == S.choose(_,eq,hit) : S.Value}
  exits(x,y,p,q,eq,hit)

def present(+data: List<&2,Nat>, +x: S.Value, +y: S.Value) -> S.Value:
  S.seq(x,S.seq(y,S.choose(N.guard(x,y),N.fixed(x,y),E.plain(X.take(data,x),X.take(data,y)))))

def access(+p: Cmp, +q: Cmp, +data: List<&2,Nat>, +a: N.Ref, +b: N.Ref, +hit: S.Value,
           proof: Checked(data,N.row(a),N.row(b),hit)) ->
  {K.checked(p,K.checked(q,interned(a,b,interval(data,N.row(a),interval(data,N.row(b),hit))))) ==
   present(data,X.row(Cmp.is_lt(p),N.row(a)),X.row(Cmp.is_lt(q),N.row(b))) : S.Value}:
  match p q:
    case EQ{} _:
      {==}
    case GT{} _:
      {==}
    case LT{} EQ{}:
      {==}
    case LT{} GT{}:
      {==}
    case LT{} LT{}:
      +r = N.row(a)
      +s = N.row(b)
      key(a,b,interval(data,r,interval(data,s,hit)),E.plain(T.read(data,r,True{}),T.read(data,s,True{})),
        windows(data,r,s,hit,proof))

def correct(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +hit: S.Value,
            proof: Checked(data,S.row_at(rows,i),S.row_at(rows,j),hit)) ->
  {normal(data,rows,i,j,hit) == present(data,X.token(rows,i),X.token(rows,j)) : S.Value}:
  access(Nat.cmp(i,S.rows(rows)),Nat.cmp(j,S.rows(rows)),data,N.load(rows,i),N.load(rows,j),hit,proof)
