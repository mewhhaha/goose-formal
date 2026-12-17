import Base
import ./Bounds.bend as A
import ./Token.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D

# Look up the class frame through each alternative's signed root.
# Both lookups can fail. The next link is inspected only on a miss.
def step(stop: Bool, inside: Bool, valid: Bool, hit: Bool, more: S.Value) -> S.Value:
  Bool.pick(S.Value,stop,S.bit(False{}),
    S.within(inside,S.within(valid,S.choose(S.bit(hit),S.bit(True{}),more))))

def hit(roots: List<&2,List<&2,Nat>>, root: Nat) -> Bool:
  Cmp.is_ge(Z.compare32(D.value(roots,root,13n),0n))

def scan(n: Nat, +roots: List<&2,List<&2,Nat>>, +alts: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      +r = D.wide(D.value(alts,i,0n))
      step(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(alts)),Nat.is_lt(r,S.rows(roots)),
        hit(roots,r),scan(k,roots,alts,D.wide(D.value(alts,i,4n))))

def Total(result: S.Value) -> Type:
  (&b:Bool -> {S.predicate(result) == Some{b} : Maybe<&2,Bool>})

def choose(+stop: Bool, +inside: Bool, +valid: Bool, +found: Bool, more: Bool, +result: S.Value,
           proof: A.Truth(Bool.or(stop,Bool.and(inside,Bool.and(valid,more)))),
           go: A.Truth(more) -> Total(result)) ->
  Total(step(stop,inside,valid,found,result)):
  match stop inside valid found:
    case True{} _ _ _: (False{},{==})
    case False{} False{} _ _: match proof:
    case False{} True{} False{} _: match proof:
    case False{} True{} True{} True{}: (True{},{==})
    case False{} True{} True{} False{}: go(proof)

def valid(n: Nat, roots: List<&2,List<&2,Nat>>, alts: List<&2,List<&2,Nat>>, i: Nat) -> Bool:
  S.linked(n,alts,4n,True{},0n,True{},S.rows(roots),i)

def finite(n: Nat, +roots: List<&2,List<&2,Nat>>, +alts: List<&2,List<&2,Nat>>, +i: Nat,
           path: A.Truth(valid(n,roots,alts,i))) -> Total(scan(n,roots,alts,i)):
  match n:
    case 0n: match path:
    case 1n+ +k:
      +r = D.wide(D.value(alts,i,0n))
      +j = D.wide(D.value(alts,i,4n))
      choose(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(alts)),Nat.is_lt(r,S.rows(roots)),
        hit(roots,r),valid(k,roots,alts,j),scan(k,roots,alts,j),path,
        more => finite(k,roots,alts,j,more))

def condition(+inside: Bool, +first: Nat, roots: List<&2,List<&2,Nat>>, alts: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(S.bit(inside),S.check_rows(S.widen32(S.within(inside,S.word(first))),S.table(alts),4n,True{},
    0n,True{},S.table(roots)),S.bit(False{}))

def accepted(+inside: Bool, +first: Nat, +roots: List<&2,List<&2,Nat>>, +alts: List<&2,List<&2,Nat>>,
             ok: {condition(inside,first,roots,alts) == S.bit(True{}) : S.Value}) ->
  Total(S.within(inside,scan(1n+S.rows(alts),roots,alts,D.wide(first)))):
  match inside:
    case True{}:
      +n : Nat = 1n+S.rows(alts)
      +i = D.wide(first)
      finite(n,roots,alts,i,D.truth(valid(n,roots,alts,i),ok))
    case False{}:
      Empty.absurd(Total(S.Fault{}),T.yes(S.bit(False{}),ok))

def empty(+j: Nat, sign: {Z.compare(D.wide(j),0n) == LT{} : Cmp}) ->
  {condition(True{},j,Nil{},Nil{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(Cmp,Z.compare(D.wide(j),0n),LT{},sign) :
    {S.bit(Bool.or(Cmp.is_lt(_),Bool.and(Nat.is_lt(D.wide(j),0n),
      Bool.and(Nat.is_lt(D.wide(0n),0n),False{})))) == S.bit(True{}) : S.Value}
  {==}
