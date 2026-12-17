import Base
import ./Bounds.bend as A
import ./Semantics.bend as S
import ./Cursor32.bend as D
import ./Signed.bend as Z
import ./Sentinel.bend as N

# A symbol comparison uses the whole supplied i64. A matching row
# yields its own index or a sign-extended child. A miss returns -1.
def missing() -> S.Value:
  S.boundary(True{},0n)

def step(stop: Bool, inside: Bool, hit: Bool, value: Nat, more: S.Value) -> S.Value:
  N.step(stop,inside,hit,S.word(value),missing(),more)

def value(child: Bool, i: Nat, row: List<&2,Nat>) -> Nat:
  Bool.pick(Nat,child,D.wide(S.cell(row,8n)),i)

def hit(row: List<&2,Nat>, key: Nat) -> Bool:
  Nat.is_eq(D.wide(S.cell(row,11n)),key)

def find(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +child: Bool, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      +row = S.row_at(xs,i)
      step(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),hit(row,key),value(child,i,row),
        find(k,xs,key,child,D.wide(S.cell(row,6n))))

def Total(result: S.Value) -> Type:
  (&answer:S.Atom -> {result == S.Good{answer} : S.Value})

def one(+stop: Bool, +inside: Bool, seen: Bool, more: Bool, +found: Bool, +answer: Nat, +next: S.Value,
        ok: A.Truth(Bool.or(stop,Bool.and(inside,Bool.and(Bool.not(seen),more)))),
        go: A.Truth(more) -> Total(next)) -> Total(step(stop,inside,found,answer,next)):
  match stop inside seen found:
    case True{} _ _ _: (S.Limit{True{},0n},{==})
    case False{} False{} _ _: match ok:
    case False{} True{} True{} _: match ok:
    case False{} True{} False{} True{}: (S.Word{answer},{==})
    case False{} True{} False{} False{}: go(ok)

def finite(n: Nat, +xs: List<&2,List<&2,Nat>>, +key: Nat, +child: Bool, +seen: List<&2,Nat>, +i: Nat,
           ok: A.Truth(S.acyclic(n,xs,6n,True{},S.Always{},seen,i))) -> Total(find(n,xs,key,child,i)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +row = S.row_at(xs,i)
      +j = D.wide(S.cell(row,6n))
      one(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.seen(seen,i),
        S.acyclic(k,xs,6n,True{},S.Always{},i <> seen,j),hit(row,key),value(child,i,row),
        find(k,xs,key,child,j),ok,more => finite(k,xs,key,child,i <> seen,j,more))

def guard(child: Bool, sign: Cmp, +result: S.Value) -> S.Value:
  Bool.pick(S.Value,child,S.choose(S.bit(Cmp.is_lt(sign)),missing(),result),result)

def check(child: Bool, sign: Cmp, +cond: S.Value) -> S.Value:
  Bool.pick(S.Value,child,S.choose(S.bit(Cmp.is_lt(sign)),S.bit(True{}),cond),cond)

def allowed(+child: Bool, +sign: Cmp, +cond: S.Value, +result: S.Value,
            ok: {check(child,sign,cond) == S.bit(True{}) : S.Value},
            valid: {cond == S.bit(True{}) : S.Value} -> Total(result)) ->
  Total(guard(child,sign,result)):
  match child sign:
    case False{} _: valid(ok)
    case True{} LT{}: (S.Limit{True{},0n},{==})
    case True{} EQ{}: valid(ok)
    case True{} GT{}: valid(ok)
