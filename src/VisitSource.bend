import Base
import ./Bounds.bend as D
import ./Refine.bend as F
import ./Token.bend as T
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./TableRoles.bend as R
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Visit.bend as V
import ./WalkAgreement.bend as A

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == Model.run(xs,ys,i) : S.Value}:
  A.translate(1n+S.rows(xs),L.inputs(xs,ys,i),S.word(i),p)

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.run(xs,ys,i) == G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}),Model.run(xs,ys,i),source(xs,ys,i,S.Exact{}))

def state(n: Nat, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat, j: Nat) -> S.Value:
  L.cursor(n,L.inputs(xs,ys,i),S.word(j))

def branch(+sign: Cmp, +inside: Bool, +k: Nat, +next: Nat, +yes: S.Value, +no: S.Value, f: @+v:S.Value -> S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.choose(
    S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(k)),S.word(1n)),yes,
    S.bind(S.within(inside,S.word(next)),f)),no) ==
    V.step(sign,inside,Nat.is_eq(k,1n),yes,no,f(S.word(next))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: {==}
    case GT{} True{}: {==}

def link(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {state(n,xs,ys,i,j) == V.search(n,xs,j,V.hit(xs,ys,i),V.miss(xs,ys)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +sign = Z.compare(j,0n)
      +inside = Nat.is_lt(j,S.rows(xs))
      +key = R.value(xs,j,0n)
      +next = R.value(xs,j,1n)
      +hit = V.hit(xs,ys,i)
      +miss = V.miss(xs,ys)
      %link(k,xs,ys,i,next) :
        {state(1n+k,xs,ys,i,j) == V.step(sign,inside,Nat.is_eq(key,1n),hit,miss,_) : S.Value}
      %R.read_form(xs,ys,i) :
        {state(1n+k,xs,ys,i,j) == V.step(sign,inside,Nat.is_eq(key,1n),_,miss,state(k,xs,ys,i,next)) : S.Value}
      branch(sign,inside,key,next,R.again(i,R.program(xs,ys,i)),miss,+v => L.cursor(k,L.inputs(xs,ys,i),v))

def L.effect(xs,ys,i):
  +xs = xs
  +i = i
  link(1n+S.rows(xs),xs,ys,i,i)

def chain(n: Nat, xs: List<&2,List<&2,Nat>>, seen: List<&2,Nat>, i: Nat) -> Bool:
  S.acyclic(n,xs,1n,False{},S.NotEqual{0n,False{},1n},seen,i)

def one(+sign: Cmp, +inside: Bool, +seen: Bool, +key: Cmp, +more: Bool, +yes: S.Atom,
        +no: S.Atom, +next: S.Value,
        ok: D.Truth(Bool.or(Cmp.is_lt(sign),Bool.and(inside,Bool.and(Bool.not(seen),
              Bool.or(Bool.not(Bool.not(Cmp.is_eq(key))),more))))),
        take: D.Truth(more) -> F.Defined(next)) ->
  F.Defined(V.step(sign,inside,Cmp.is_eq(key),S.Good{yes},S.Good{no},next)):
  match sign inside seen key:
    case LT{} _ _ _: Unit{}
    case EQ{} False{} _ _: match ok:
    case GT{} False{} _ _: match ok:
    case EQ{} True{} True{} _: match ok:
    case GT{} True{} True{} _: match ok:
    case EQ{} True{} False{} EQ{}: Unit{}
    case GT{} True{} False{} EQ{}: Unit{}
    case EQ{} True{} False{} LT{}: take(ok)
    case EQ{} True{} False{} GT{}: take(ok)
    case GT{} True{} False{} LT{}: take(ok)
    case GT{} True{} False{} GT{}: take(ok)

def finite(n: Nat, +xs: List<&2,List<&2,Nat>>, +seen: List<&2,Nat>, +j: Nat, +yes: S.Atom, +no: S.Atom,
           ok: D.Truth(chain(n,xs,seen,j))) ->
  F.Defined(V.search(n,xs,j,S.Good{yes},S.Good{no})):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +next = R.value(xs,j,1n)
      one(Z.compare(j,0n),Nat.is_lt(j,S.rows(xs)),S.seen(seen,j),Nat.cmp(R.value(xs,j,0n),1n),
        chain(k,xs,j <> seen,next),yes,no,V.search(k,xs,next,S.Good{yes},S.Good{no}),ok,
        more => finite(k,xs,j <> seen,next,yes,no,more))

def requires(sign: Cmp, a: Bool, b: Bool, chain: Bool) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),S.bit(True{}),S.binary(S.And{},S.Exact{},
    S.choose(S.bit(a),S.bit(b),S.bit(False{})),S.bit(chain)))

def admit(-P: Type, +sign: Cmp, +a: Bool, +b: Bool, +chain: Bool,
          ok: T.Active(requires(sign,a,b,chain)),
          stop: {sign == LT{} : Cmp} -> P,
          take: {S.choose(S.bit(a),S.bit(b),S.bit(False{})) == S.bit(True{}) : S.Value} ->
            D.Truth(chain) -> P) -> P:
  match sign a b chain:
    case LT{} _ _ _: stop({==})
    case EQ{} False{} _ _: match ok:
    case GT{} False{} _ _: match ok:
    case EQ{} True{} False{} _: match ok:
    case GT{} True{} False{} _: match ok:
    case EQ{} True{} True{} False{}: match ok:
    case GT{} True{} True{} False{}: match ok:
    case EQ{} True{} True{} True{}: take({==},Unit{})
    case GT{} True{} True{} True{}: take({==},Unit{})

def allowed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  requires(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),Nat.is_lt(i,S.rows(ys)),chain(1n+S.rows(xs),xs,Nil{},i))

def safe(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
         ok: {allowed(xs,ys,i) == S.bit(True{}) : S.Value}) -> F.Defined(V.result(xs,ys,i)):
  +n : Nat = 1n+S.rows(xs)
  +a = Nat.cmp(i,S.rows(xs))
  +b = Nat.cmp(i,S.rows(ys))
  +miss : S.Atom = S.Pair{S.Word{0n},V.owner(xs,ys)}
  admit(F.Defined(V.result(xs,ys,i)),Z.compare(i,0n),Cmp.is_lt(a),Cmp.is_lt(b),
    chain(n,xs,Nil{},i),T.yes(allowed(xs,ys,i),ok),
    neg =>
      %Equal.sym(Cmp,Z.compare(i,0n),LT{},neg) :
        F.Defined(V.step(_,Cmp.is_lt(a),Nat.is_eq(R.value(xs,i,0n),1n),V.hit(xs,ys,i),S.Good{miss},
          V.search(S.rows(xs),xs,R.value(xs,i,1n),V.hit(xs,ys,i),S.Good{miss})))
      Unit{},
    ready => path =>
      %Equal.sym(S.Value,V.hit(xs,ys,i),S.Good{R.result(xs,ys,i)},
        R.read_checked(a,b,R.value(xs,i,1n),R.copied(xs,ys,i),T.yes(R.valid(a,b),ready))) :
        F.Defined(V.search(n,xs,i,_,S.Good{miss}))
      finite(n,xs,Nil{},i,R.result(xs,ys,i),miss,path))

def exhausted(n: Nat, +xs: List<&2,List<&2,Nat>>, +yes: S.Value, +no: S.Value) ->
  {V.search(n,[0n,0n] <> xs,0n,yes,no) == S.Fault{} : S.Value}:
  match n:
    case 0n: {==}
    case 1n+k: exhausted(k,xs,yes,no)

def L.cycle(xs,ys):
  +xs = xs
  +ys = ys
  +rows : List<&2,List<&2,Nat>> = [0n,0n] <> xs
  Equal.trans(S.Value,Model.run(rows,ys,0n),V.result(rows,ys,0n),S.Fault{},
    L.effect(rows,ys,0n),exhausted(1n+S.rows(rows),xs,V.hit(rows,ys,0n),V.miss(rows,ys)))
