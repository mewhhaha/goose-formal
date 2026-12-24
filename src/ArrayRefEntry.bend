import Base
import ./ArrayRef.bend as A
import ./ImageGuard.bend as V
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./SearchCounter.bend as Q
import ./SearchCounterModel.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./Token.bend as K

# A call is allowed when the query terminates, the channels fit their
# index and the serial number can still grow.
def admits(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>) -> S.Value:
  S.binary(S.And{},S.Exact{},V.contract(xs,ys,i),M.allowed(os,n,t))

def left(b: Bool,+v: S.Value,ok: K.Active(S.choose(S.bit(b),v,S.bit(False{})))) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: match ok:

def never(+v: S.Value,no: K.Active(S.bit(False{}))) -> {v == S.bit(True{}) : S.Value}:
  match no:

def right(b: Bool,+v: S.Value,ok: {S.choose(S.bit(b),v,S.bit(False{})) == S.bit(True{}) : S.Value},yes: {b == True{} : Bool}) -> {v == S.bit(True{}) : S.Value}:
  match b:
    case True{}: ok
    case False{}: never(v,K.yes(S.choose(S.bit(False{}),v,S.bit(False{})),ok))

def tested(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,
           ok: {admits(xs,ys,i,os,n,t) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(T.allowed(xs,ys,i)),M.allowed(os,n,t),S.bit(False{})) == S.bit(True{}) : S.Value}:
  %V.allowed(xs,ys,i) : {S.binary(S.And{},S.Exact{},_,M.allowed(os,n,t)) == S.bit(True{}) : S.Value}
  ok

def image(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,
          ok: {admits(xs,ys,i,os,n,t) == S.bit(True{}) : S.Value}) -> {T.allowed(xs,ys,i) == True{} : Bool}:
  left(T.allowed(xs,ys,i),M.allowed(os,n,t),K.yes(S.choose(S.bit(T.allowed(xs,ys,i)),M.allowed(os,n,t),S.bit(False{})),tested(xs,ys,i,os,n,t,ok)))

def writes(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,
           +ok: {admits(xs,ys,i,os,n,t) == S.bit(True{}) : S.Value}) -> {M.allowed(os,n,t) == S.bit(True{}) : S.Value}:
  right(T.allowed(xs,ys,i),M.allowed(os,n,t),tested(xs,ys,i,os,n,t,ok),image(xs,ys,i,os,n,t,ok))

def grows(+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,ok: {M.allowed(os,n,t) == S.bit(True{}) : S.Value}) -> {M.grows(n) == True{} : Bool}:
  M.countable(M.fits(S.rows(t)),M.grows(n),K.yes(M.allowed(os,n,t),ok))

# A writer gives a number and its record.
def Paired(+a: S.Atom) -> Type:
  (&x:S.Atom -> (&y:S.Atom -> {a == S.Pair{x,y} : S.Atom}))

def Answer(+v: S.Value) -> Type:
  (&a:S.Atom -> {v == S.Good{a} : S.Value})

def joins(+p: S.Atom,+a: S.Atom,ok: Paired(a)) -> Answer(A.beside(S.Good{p},S.Good{a})):
  (+x,(+y,same)) = ok
  (S.Pair{x,S.Pair{p,y}},(%Equal.sym(S.Atom,a,S.Pair{x,y},same) : {A.beside(S.Good{p},S.Good{_}) == S.Good{S.Pair{x,S.Pair{p,y}}} : S.Value} {==}))

# Both writers succeed, so the query decides alone.
def total(+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+a: S.Atom,+b: S.Atom,ok: T.Success(r),
          pa: Paired(a),pb: Paired(b)) -> Answer(A.selected(r,xs,S.Good{a},S.Good{b})):
  match r:
    case X.Failed{}: match ok:
    case X.Flagged{True{},+zs}: joins(D.record(xs,zs),a,pa)
    case X.Flagged{False{},+zs}: joins(D.record(xs,zs),b,pb)

# Every outcome of the second writer is a number beside its record.
def picks(b: Bool,+a: S.Atom,+c: S.Atom,p: Paired(a),q: Paired(c)) -> Paired(Bool.pick(S.Atom,b,a,c)):
  match b:
    case True{}: p
    case False{}: q

def stored(+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> Paired(A.stored(os,n,t,x)):
  (S.Word{n},(Q.body(os,A.text(n,x),S.sum(64n,n,1n),t),{==}))

def written(+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> Paired(Q.written(os,n,S.sum(64n,n,1n),t,x)):
  (S.Word{n},(Q.body(os,Q.text(n,x),S.sum(64n,n,1n),t),{==}))

def given(hit: Bool,+y: Nat,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) -> Paired(Q.outcome(Q.given(hit,y),os,n,t,x)):
  match hit:
    case True{}: picks(Q.negative(y),Q.written(os,n,S.sum(64n,n,1n),t,x),S.Pair{S.Word{y},Q.body(os,Nil{},n,t)},written(os,n,t,x),(S.Word{y},(Q.body(os,Nil{},n,t),{==})))
    case False{}: written(os,n,t,x)

# The search gives a number or a miss.
def outcomes(+v: S.Atom,+os: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,ok: Q.Number(v)) -> Paired(Q.outcome(v,os,n,t,x)):
  (hit,(y,same)) = ok
  %Equal.sym(S.Atom,v,Q.given(hit,y),same) : Paired(Q.outcome(_,os,n,t,x))
  given(hit,y,os,n,t,x)
