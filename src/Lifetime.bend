import Base
import ./Signed.bend as Z
import ./Query.bend as Q

# A comparison succeeds exactly when no reason for rejection holds.
def Clear(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def split(a: Bool, b: Bool, ok: Clear(Bool.or(a,b))) -> Clear(a) & Clear(b):
  match a:
    case True{}:
      match ok:
    case False{}:
      (Unit{},ok)

def join(a: Bool, b: Bool, left: Clear(a), right: Clear(b)) -> Clear(Bool.or(a,b)):
  match a:
    case True{}:
      match left:
    case False{}:
      right

# Group the independent conflict tests. A successful comparison
# provides one piece of evidence for each leaf.
type Conflicts is Data:
  One{test: Q.Test}
  More{before: Conflicts, after: Conflicts}

def test(t: Conflicts) -> Q.Test:
  match t:
    case One{q}:
      q
    case More{a,b}:
      Q.Either{test(a),test(b)}

def Checks(t: Conflicts) -> Type:
  match t:
    case More{a,b}:
      Checks(a) & Checks(b)
    case One{q}:
      Clear(Q.matches(q))

def map_pair(-A: Type, -B: Type, -C: Type, -D: Type,
             pair: A & B, left: A -> C, right: B -> D) -> C & D:
  (p,q) = pair
  (left(p),right(q))

def separate(+t: Conflicts, ok: Clear(Q.matches(test(t)))) -> Checks(t):
  match t:
    case More{+a,+b}:
      +x = Q.matches(test(a))
      +y = Q.matches(test(b))
      map_pair(Clear(x),Clear(y),Checks(a),Checks(b),
        split(x,y,ok),p => separate(a,p),q => separate(b,q))
    case One{q}:
      ok

def collect(+t: Conflicts, ok: Checks(t)) -> Clear(Q.matches(test(t))):
  match t:
    case More{+a,+b}:
      (p,q) = ok
      join(Q.matches(test(a)),Q.matches(test(b)),collect(a,p),collect(b,q))
    case One{q}:
      ok

def returned(b: Maybe<&2,Bool>) -> Bool:
  match b:
    case Some{v}:
      v
    case None{}:
      False{}

def accepted(+b: Bool, p: {Some{Bool.not(b)} == Some{True{}} : Maybe<&2,Bool>}) -> Clear(b):
  match b:
    case True{}:
      %p : Clear(returned(_))
      Unit{}
    case False{}:
      Unit{}

def accept(b: Bool, p: Clear(b)) -> {Some{Bool.not(b)} == Some{True{}} : Maybe<&2,Bool>}:
  match b:
    case True{}:
      match p:
    case False{}:
      {==}

def lost(a: Bool, b: Bool) -> Bool:
  Bool.and(a,Bool.not(b))

def keep(a: Bool, b: Bool, c: Bool, ab: Clear(lost(a,b)), bc: Clear(lost(b,c))) ->
  Clear(lost(a,c)):
  match a b:
    case False{} _:
      Unit{}
    case True{} False{}:
      match ab:
    case True{} True{}:
      bc

def view(a: Bool, b: Bool, c: Bool, ab: Clear(Bool.and(Bool.not(a),b)),
  bc: Clear(Bool.and(Bool.not(b),c))) -> Clear(Bool.and(Bool.not(a),c)):
  match a b:
    case True{} _:
      Unit{}
    case False{} True{}:
      match ab:
    case False{} False{}:
      bc

def equal(+a: Nat, +b: Nat, p: Clear(Nat.is_ne(a,b))) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+j:
      match p:
    case 1n+i 0n:
      match p:
    case 1n+i 1n+j:
      %equal(i,j,p) : {1n+i == 1n+_ : Nat}
      {==}

def active(a: Nat) -> Bool:
  Cmp.is_ge(Z.compare32(a,0n))

def mismatch(+a: Nat, b: Nat) -> Bool:
  Bool.and(active(a),Nat.is_ne(a,b))

# A wildcard at the start of a chain accepts everything. Otherwise
# the first match identifies the middle key with the starting key.
def follow(+known: Bool, +a: Nat, +b: Nat, +c: Nat, same: {known == active(a) : Bool},
           ab: Clear(Bool.and(known,Nat.is_ne(a,b))), bc: Clear(mismatch(b,c))) ->
  Clear(mismatch(a,c)):
  match known:
    case False{}:
      %same : Clear(Bool.and(_,Nat.is_ne(a,c)))
      Unit{}
    case True{}:
      %Equal.sym(Nat,a,b,equal(a,b,ab)) : Clear(mismatch(_,c))
      bc

def wildcard(+a: Nat, b: Nat, c: Nat, ab: Clear(mismatch(a,b)), bc: Clear(mismatch(b,c))) ->
  Clear(mismatch(a,c)):
  follow(active(a),a,b,c,{==},ab,bc)

def unsigned(a: Nat, b: Nat, c: Nat, ab: Clear(Nat.is_lt(a,b)), bc: Clear(Nat.is_lt(b,c))) ->
  Clear(Nat.is_lt(a,c)):
  match a b c:
    case 0n 0n 0n:
      Unit{}
    case 0n 0n 1n+k:
      match bc:
    case 0n 1n+j _:
      match ab:
    case 1n+i 0n 0n:
      Unit{}
    case 1n+i 0n 1n+k:
      match bc:
    case 1n+i 1n+j 0n:
      Unit{}
    case 1n+i 1n+j 1n+k:
      unsigned(i,j,k,ab,bc)

def ordered(sa: Bool, sb: Bool, sc: Bool, a: Nat, b: Nat, c: Nat,
            ab: Clear(Cmp.is_lt(Z.order(sa,sb,a,b))),
            bc: Clear(Cmp.is_lt(Z.order(sb,sc,b,c)))) ->
  Clear(Cmp.is_lt(Z.order(sa,sc,a,c))):
  match sa sb sc:
    case True{} True{} True{}:
      unsigned(a,b,c,ab,bc)
    case False{} False{} False{}:
      unsigned(a,b,c,ab,bc)
    case True{} False{} _:
      match ab:
    case _ True{} False{}:
      match bc:
    case False{} _ True{}:
      Unit{}

def depth(+a: Nat, +b: Nat, +c: Nat, ab: Clear(Cmp.is_lt(Z.compare32(a,b))),
          bc: Clear(Cmp.is_lt(Z.compare32(b,c)))) -> Clear(Cmp.is_lt(Z.compare32(a,c))):
  ordered(Z.high(31n,a),Z.high(31n,b),Z.high(31n,c),a,b,c,ab,bc)

def identical(+x: Nat) -> {Nat.cmp(x,x) == EQ{} : Cmp}:
  match x:
    case 0n:
      {==}
    case 1n+n:
      identical(n)

def keep_self(+x: Bool) -> Clear(lost(x,x)):
  match x:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def view_self(+x: Bool) -> Clear(Bool.and(Bool.not(x),x)):
  match x:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def match_self(known: Bool, +x: Nat) -> Clear(Bool.and(known,Nat.is_ne(x,x))):
  match known:
    case True{}:
      %Equal.sym(Cmp,Nat.cmp(x,x),EQ{},identical(x)) : Clear(Bool.not(Cmp.is_eq(_)))
      Unit{}
    case False{}:
      Unit{}

def depth_self(+sign: Bool, +x: Nat) -> Clear(Cmp.is_lt(Z.order(sign,sign,x,x))):
  match sign:
    case True{}:
      %Equal.sym(Cmp,Nat.cmp(x,x),EQ{},identical(x)) : Clear(Cmp.is_lt(_))
      Unit{}
    case False{}:
      %Equal.sym(Cmp,Nat.cmp(x,x),EQ{},identical(x)) : Clear(Cmp.is_lt(_))
      Unit{}

def of_result(+t: Conflicts, +result: Maybe<&2,Bool>,
    specification: {result == Some{Bool.not(Q.matches(test(t)))} : Maybe<&2,Bool>},
    success: {result == Some{True{}} : Maybe<&2,Bool>}) -> Checks(t):
  +b = Q.matches(test(t))
  separate(t,accepted(b,Equal.trans(Maybe<&2,Bool>,Some{Bool.not(b)},result,Some{True{}},
    Equal.sym(Maybe<&2,Bool>,result,Some{Bool.not(b)},specification),success)))

def to_result(+t: Conflicts, +result: Maybe<&2,Bool>,
    specification: {result == Some{Bool.not(Q.matches(test(t)))} : Maybe<&2,Bool>},
    checks: Checks(t)) -> {result == Some{True{}} : Maybe<&2,Bool>}:
  +b = Q.matches(test(t))
  Equal.trans(Maybe<&2,Bool>,result,Some{Bool.not(b)},Some{True{}},
    specification,accept(b,collect(t,checks)))
