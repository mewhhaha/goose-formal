import Base
import ./Bounds.bend as A
import ./ByteScan.bend as E
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./Token.bend as T
import ./TokenMachine.bend as P
import ./TokenWindow.bend as X
import ./Wasm.bend as W
import ./Window.bend as V

def part(data: List<&2,Nat>, +r: List<&2,Nat>) -> V.Range:
  V.Part{T.start(r),S.difference(64n,T.stop(r),T.start(r)),data}

def reject(+data: List<&2,Nat>, +r: List<&2,Nat>) -> Bool:
  Bool.or(W.greater(T.start(r),T.stop(r)),W.greater(T.stop(r),S.count(data)))

def guarded(bad: Bool, valid: Bool, hit: S.Value) -> S.Value:
  S.choose(S.bit(bad),S.Fault{},S.choose(S.bit(valid),hit,S.Fault{}))

# Continuations may use a slice only after both emitted checks.
def continue(+bad: Bool, +ok: Bool, +a: V.Range, +ys: List<&2,Nat>, +hit: S.Value,
             pass: A.Truth(ok) -> V.Valid(a), body: V.Valid(a) -> {hit == S.bit(V.same(a,V.whole(ys))) : S.Value}) ->
  {guarded(bad,ok,hit) == E.plain(guarded(bad,ok,V.view(a)),S.view(ys)) : S.Value}:
  match bad ok:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      V.again(V.fits(a),{hit == E.plain(V.view(a),S.view(ys)) : S.Value},pass(Unit{}),u => v =>
        Equal.trans(S.Value,hit,S.bit(V.same(a,V.whole(ys))),E.plain(V.view(a),S.view(ys)),
          body(u),Equal.sym(S.Value,E.plain(V.view(a),S.view(ys)),S.bit(V.same(a,V.whole(ys))),
            V.compare(a,V.whole(ys),v,V.valid(ys)))))

def use(+data: List<&2,Nat>, +r: List<&2,Nat>, +ys: List<&2,Nat>, +hit: S.Value,
        body: V.Valid(part(data,r)) -> {hit == S.bit(V.same(part(data,r),V.whole(ys))) : S.Value}) ->
  {guarded(reject(data,r),V.fits(part(data,r)),hit) ==
   E.plain(X.take(data,S.Good{S.Row{r}}),S.view(ys)) : S.Value}:
  %P.slice(data,T.start(r),T.stop(r)) :
    {guarded(reject(data,r),V.fits(part(data,r)),hit) == E.plain(_,S.view(ys)) : S.Value}
  continue(reject(data,r),V.fits(part(data,r)),part(data,r),ys,hit,p => p,body)

def checked(+order: Cmp, hit: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),hit,S.Fault{}))

def access(order: Cmp, +data: List<&2,Nat>, +r: List<&2,Nat>, +ys: List<&2,Nat>, +hit: S.Value,
           proof: {hit == E.plain(X.take(data,S.Good{S.Row{r}}),S.view(ys)) : S.Value}) ->
  {checked(order,hit) == S.seq(X.row(Cmp.is_lt(order),r),
    E.plain(X.take(data,X.row(Cmp.is_lt(order),r)),S.view(ys))) : S.Value}:
  match order:
    case LT{}:
      proof
    case EQ{}:
      {==}
    case GT{}:
      {==}

def empty(ys: List<&2,Nat>) -> S.Value:
  S.choose(S.bit(Nat.is_eq(0n,S.count(ys))),S.bit(True{}),S.bit(False{}))

def literal(+ys: List<&2,Nat>) ->
  {empty(ys) == E.plain(S.view(Nil{}),S.view(ys)) : S.Value}:
  Equal.sym(S.Value,E.plain(S.view(Nil{}),S.view(ys)),empty(ys),
    Q.reverse(Nat.is_eq(0n,S.count(ys)),S.bit(True{}),S.bit(False{})))

def paths(neg: Bool, past: Bool, +ys: List<&2,Nat>, hit: S.Value) -> S.Value:
  S.choose(S.bit(neg),empty(ys),S.choose(S.bit(Bool.not(past)),hit,empty(ys)))

def branch(+neg: Bool, +past: Bool, +inside: Bool, +data: List<&2,Nat>, +r: List<&2,Nat>, +ys: List<&2,Nat>,
           +hit: S.Value, proof: {hit == S.seq(X.row(inside,r),E.plain(X.take(data,X.row(inside,r)),S.view(ys))) : S.Value}) ->
  {paths(neg,past,ys,hit) == S.choose(T.logic(neg,past),E.plain(S.view(Nil{}),S.view(ys)),
    S.seq(X.row(inside,r),E.plain(X.take(data,X.row(inside,r)),S.view(ys)))) : S.Value}:
  match neg past:
    case True{} _:
      literal(ys)
    case False{} True{}:
      literal(ys)
    case False{} False{}:
      proof

def machine(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +ys: List<&2,Nat>, hit: S.Value) -> S.Value:
  +r = S.row_at(rows,id)
  paths(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),ys,
    checked(Nat.cmp(id,S.rows(rows)),guarded(reject(data,r),V.fits(part(data,r)),hit)))

def result(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +ys: List<&2,Nat>, +hit: S.Value,
           body: V.Valid(part(data,S.row_at(rows,id))) ->
           {hit == S.bit(V.same(part(data,S.row_at(rows,id)),V.whole(ys))) : S.Value}) ->
  {machine(data,rows,id,ys,hit) == X.same(data,rows,id,ys) : S.Value}:
  +a = Cmp.is_lt(Z.compare(id,0n))
  +b = Cmp.is_ge(Z.compare(id,S.rows(rows)))
  +i = Nat.is_lt(id,S.rows(rows))
  +order = Nat.cmp(id,S.rows(rows))
  +r = S.row_at(rows,id)
  +value = guarded(reject(data,r),V.fits(part(data,r)),hit)
  %X.paths(a,b,i,data,r,ys) : {machine(data,rows,id,ys,hit) == _ : S.Value}
  branch(a,b,i,data,r,ys,checked(order,value),access(order,data,r,ys,value,use(data,r,ys,hit,body)))
