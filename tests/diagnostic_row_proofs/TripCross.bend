import Base
import ./Semantics.bend as S
import ./Signed.bend as Z

# Each branch skips the candidate on the first failure. The first
# two branches precede the conditional access at column j-2.
def both(m:Nat,a:S.Value,b:S.Value) -> S.Value:
  S.binary(S.And{},S.Modulo{m},a,b)

def remaining(+m:Nat,first:S.Value,second:S.Value,third:S.Value) -> S.Value:
  both(m,both(m,first,second),third)

def guard(+m:Nat,i:Nat,j:S.Value,ca:Nat,prior:Nat,cb:S.Value,older:S.Value) -> S.Value:
  +height = S.binary(S.SignedGt{},S.Modulo{m},S.word(i),S.word(1n))
  +width = S.binary(S.SignedGt{},S.Modulo{m},j,S.word(1n))
  remaining(m,both(m,height,width),S.binary(S.Eq{},S.Modulo{m},S.word(ca),older),
            S.binary(S.Eq{},S.Modulo{m},S.word(prior),cb))

def passes(left:Bool,right:Bool) -> Bool:
  Bool.pick(Bool,left,False{},Bool.pick(Bool,right,False{},True{}))

def dimensions(+i:Nat,+j:Nat) -> Bool:
  passes(Cmp.is_le(Z.compare(i,1n)),Cmp.is_le(Z.compare(j,1n)))

def matches(ca:Nat,prior:Nat,cb:Nat,older:Nat) -> Bool:
  passes(Nat.is_ne(ca,older),Nat.is_ne(prior,cb))

def enabled(i:Nat,j:Nat,ca:Nat,prior:Nat,cb:Nat,older:Nat) -> Bool:
  Bool.pick(Bool,dimensions(i,j),matches(ca,prior,cb,older),False{})

def bounds(+m:Nat,+a:Cmp,+b:Cmp) ->
  {both(m,S.bit(Cmp.is_gt(a)),S.bit(Cmp.is_gt(b))) == S.bit(passes(Cmp.is_le(a),Cmp.is_le(b))) : S.Value}:
  match a b:
    case LT{} LT{}: {==}
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def compared(+m:Nat,+allowed:Bool,+a:Bool,+b:Bool) ->
  {remaining(m,S.bit(allowed),S.bit(a),S.bit(b)) ==
   S.bit(Bool.pick(Bool,allowed,passes(Bool.not(a),Bool.not(b)),False{})) : S.Value}:
  match allowed a b:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def zero(+m:Nat,+a:Cmp,+p:S.Value,+q:S.Value) ->
  {remaining(m,both(m,S.bit(Cmp.is_gt(a)),S.bit(False{})),p,q) == S.bit(False{}) : S.Value}:
  match a:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def short(+m:Nat,+i:Nat,+ca:Nat,+prior:Nat,+cb:S.Value,+older:S.Value) ->
  {guard(m,i,S.word(1n),ca,prior,cb,older) == S.bit(False{}) : S.Value}:
  zero(m,Z.compare(i,1n),S.binary(S.Eq{},S.Modulo{m},S.word(ca),older),
       S.binary(S.Eq{},S.Modulo{m},S.word(prior),cb))

def ready(+m:Nat,+i:Nat,+j:Nat,+ca:Nat,+prior:Nat,+cb:Nat,+older:Nat) ->
  {guard(m,i,S.word(j),ca,prior,S.word(cb),S.word(older)) == S.bit(enabled(i,j,ca,prior,cb,older)) : S.Value}:
  +a = Z.compare(i,1n)
  +b = Z.compare(j,1n)
  +x = Nat.is_eq(ca,older)
  +y = Nat.is_eq(prior,cb)
  %Equal.sym(S.Value,both(m,S.bit(Cmp.is_gt(a)),S.bit(Cmp.is_gt(b))),S.bit(dimensions(i,j)),bounds(m,a,b)) :
    {remaining(m,_,S.bit(x),S.bit(y)) == S.bit(enabled(i,j,ca,prior,cb,older)) : S.Value}
  compared(m,dimensions(i,j),x,y)
