import Base
import ./Signed.bend as Z
import ./TypeQuery.bend as K

# Facts that the branches of a checked table read need. The code compares
# a signed ID with zero and with the row count, then addresses the row.
def refuted(-goal: Type, e: {False{} == True{} : Bool}) -> goal:
  Empty.absurd(goal,(%e : Bool.pick(Type,_,Empty,Unit) Unit{}))

def denied(+b: Bool, e: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  %Equal.sym(Bool,b,False{},e) : {Bool.not(_) == True{} : Bool}
  {==}

def affirmed(+b: Bool, e: {b == True{} : Bool}) -> {Bool.not(b) == False{} : Bool}:
  %Equal.sym(Bool,b,True{},e) : {Bool.not(_) == False{} : Bool}
  {==}

# Try both values of a test and keep the equation.
def when(+b: Bool, -goal: Type, yes: {b == True{} : Bool} -> goal, no: {b == False{} : Bool} -> goal) -> goal:
  match b:
    case True{}: yes({==})
    case False{}: no({==})

def below(c: Cmp, e: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_ge(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: refuted({Cmp.is_ge(EQ{}) == False{} : Bool},e)
    case GT{}: refuted({Cmp.is_ge(GT{}) == False{} : Bool},e)

def above(c: Cmp, e: {Cmp.is_ge(c) == False{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: Equal.sym(Bool,True{},False{},e)
    case GT{}: Equal.sym(Bool,True{},False{},e)

def nonnegative(+h: Bool, +g: Bool, +inside: Bool, +id: Nat, e: {K.valid(h,g,inside) == True{} : Bool}) ->
  {Cmp.is_lt(Z.order(h,False{},id,0n)) == False{} : Bool}:
  match h g inside id:
    case True{} _ _ id: refuted({Cmp.is_lt(Z.order(True{},False{},id,0n)) == False{} : Bool},e)
    case False{} _ _ 0n: {==}
    case False{} _ _ 1n+i: {==}

def within(+h: Bool, +g: Bool, +inside: Bool, e: {K.valid(h,g,inside) == True{} : Bool}) -> {inside == True{} : Bool}:
  match h g:
    case True{} _: refuted({inside == True{} : Bool},e)
    case False{} True{}: refuted({inside == True{} : Bool},e)
    case False{} False{}: e

def before(+h: Bool, +g: Bool, +id: Nat, +n: Nat, e: {K.valid(h,g,Nat.is_lt(id,n)) == True{} : Bool}) ->
  {Cmp.is_ge(Z.order(h,g,id,n)) == False{} : Bool}:
  match h g:
    case True{} _: refuted({Cmp.is_ge(Z.order(True{},g,id,n)) == False{} : Bool},e)
    case False{} True{}: refuted({Cmp.is_ge(Z.order(False{},True{},id,n)) == False{} : Bool},e)
    case False{} False{}: below(Nat.cmp(id,n),e)

# An ID that passes both source tests names a row.
def named(+h: Bool, +g: Bool, +id: Nat, +n: Nat, a: {Cmp.is_lt(Z.order(h,False{},id,0n)) == False{} : Bool},
          b: {Cmp.is_ge(Z.order(h,g,id,n)) == False{} : Bool}) -> {K.valid(h,g,Nat.is_lt(id,n)) == True{} : Bool}:
  match h g:
    case True{} _: Equal.sym(Bool,True{},False{},a)
    case False{} True{}: Equal.sym(Bool,True{},False{},b)
    case False{} False{}: above(Nat.cmp(id,n),b)

def same(a: Nat, b: Nat, e: {Nat.is_eq(a,b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+b: refuted({0n == 1n+b : Nat},e)
    case 1n+a 0n: refuted({1n+a == 0n : Nat},e)
    case 1n+a 1n+b: Equal.cong(Nat,Nat,x => 1n+x,a,b,same(a,b,e))

# A field that holds one number does not hold another.
def apart(+x: Nat, +a: Nat, +b: Nat, e: {Nat.is_eq(x,a) == True{} : Bool}, d: {Nat.is_eq(a,b) == False{} : Bool}) ->
  {Nat.is_eq(x,b) == False{} : Bool}:
  %Equal.sym(Nat,x,a,same(x,a,e)) : {Nat.is_eq(_,b) == False{} : Bool}
  d
