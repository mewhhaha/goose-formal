import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Scalar.bend as U
import ./TypeQuery.bend as K

# The Wasm backend treats Boolean and reference values as unsigned
# regardless of flags. Other valid type rows use TF_UNSIGNED.
def boolean() -> K.Rule:
  K.KindIs{2n}

def reference() -> K.Rule:
  K.KindIs{7n}

def flag(xs: List<&2,List<&2,Nat>>, id: Nat) -> Q.Test:
  Q.BitAt{S.cell(S.row_at(xs,id),5n),0n,63n}

def marked(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +n = S.rows(xs)
  Bool.and(K.valid(Z.high(63n,id),Z.high(63n,n),Nat.is_lt(id,n)),Q.matches(flag(xs,id)))

def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  Bool.or(U.result(xs,id,boolean()),
    Bool.or(U.result(xs,id,reference()),marked(xs,id)))

def fallback(negative: Bool, past: Bool, inside: Bool, flag: Q.Test, p: S.Policy) -> S.Value:
  S.choose(S.choose(S.bit(negative),S.bit(True{}),S.bit(past)),S.bit(False{}),Q.source(flag,inside,p))

def checked(+order: Cmp, +flag: Q.Test, +p: S.Policy) ->
  {fallback(False{},Cmp.is_ge(order),Cmp.is_lt(order),flag,p) ==
    S.bit(Bool.and(Cmp.is_lt(order),Q.matches(flag))) : S.Value}:
  match order:
    case LT{}:
      Q.present_as(flag,p)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def safe(+neg: Bool, +huge: Bool, +id: Nat, +n: Nat, +flag: Q.Test, +p: S.Policy) ->
  {fallback(Cmp.is_lt(Z.order(neg,False{},id,0n)),Cmp.is_ge(Z.order(neg,huge,id,n)),
    Nat.is_lt(id,n),flag,p) == S.bit(Bool.and(K.valid(neg,huge,Nat.is_lt(id,n)),Q.matches(flag))) : S.Value}:
  match neg huge id:
    case True{} _ _:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n+i:
      {==}
    case False{} False{} 0n:
      checked(Nat.cmp(0n,n),flag,p)
    case False{} False{} 1n+i:
      checked(Nat.cmp(1n+i,n),flag,p)

def select(a: S.Value, b: S.Value, flag: S.Value, p: S.Policy) -> S.Value:
  S.choose(S.binary(S.Or{},p,a,b),S.bit(True{}),flag)

def decision(+a: Bool, +b: Bool, +flag: Bool, p: S.Policy) ->
  {select(S.bit(a),S.bit(b),S.bit(flag),p) == S.bit(Bool.or(a,Bool.or(b,flag))) : S.Value}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def last(+xs: List<&2,List<&2,Nat>>, +id: Nat, p: S.Policy) -> S.Value:
  +n = S.rows(xs)
  fallback(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),Nat.is_lt(id,n),flag(xs,id),p)

def source(+xs: List<&2,List<&2,Nat>>, +id: Nat, +p: S.Policy) -> S.Value:
  select(U.source(xs,id,boolean(),p),U.source(xs,id,reference(),p),last(xs,id,p),p)

def exact(+xs: List<&2,List<&2,Nat>>, +id: Nat, +p: S.Policy) ->
  {source(xs,id,p) == S.bit(answer(xs,id)) : S.Value}:
  +n = S.rows(xs)
  +a = U.result(xs,id,boolean())
  +b = U.result(xs,id,reference())
  +out = S.bit(answer(xs,id))
  %Equal.sym(S.Value,U.source(xs,id,boolean(),p),S.bit(a),U.correct(xs,id,boolean(),p,{==})) :
    {select(_,U.source(xs,id,reference(),p),last(xs,id,p),p) == out : S.Value}
  %Equal.sym(S.Value,U.source(xs,id,reference(),p),S.bit(b),U.correct(xs,id,reference(),p,{==})) :
    {select(S.bit(a),_,last(xs,id,p),p) == out : S.Value}
  %Equal.sym(S.Value,last(xs,id,p),S.bit(marked(xs,id)),
    safe(Z.high(63n,id),Z.high(63n,n),id,n,flag(xs,id),p)) :
    {select(S.bit(a),S.bit(b),_,p) == out : S.Value}
  decision(a,b,marked(xs,id),p)

def path(negative: Bool, past: Bool, order: Cmp, checks: Nat, flag: Q.Test) -> S.Value:
  K.branches(negative,past,S.bit(False{}),Q.control(flag,order,checks,Q.Finish{}))

def flags(+neg: Bool, +past: Bool, +order: Cmp, +checks: Nat, +flag: Q.Test) ->
  {path(neg,past,order,checks,flag) == fallback(neg,past,Cmp.is_lt(order),flag,S.Exact{}) : S.Value}:
  match neg past:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      Q.compiled(flag,order,checks,S.Exact{})

def decide(+a: Bool, +b: Bool, +c: Bool) ->
  {S.choose(S.bit(a),S.bit(True{}),S.choose(S.bit(Bool.not(b)),S.bit(c),S.bit(True{}))) ==
    S.bit(Bool.or(a,Bool.or(b,c))) : S.Value}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def run(+xs: List<&2,List<&2,Nat>>, +id: Nat, checks: Nat, +helper: Nat) -> S.Value:
  +n = S.rows(xs)
  tail = path(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),Nat.cmp(id,n),checks,flag(xs,id))
  b = U.path(xs,id,reference(),helper,0n,Q.Inverted{tail,S.bit(True{})})
  U.path(xs,id,boolean(),helper,0n,Q.ContinueWith{S.bit(True{}),b})

def compiled(+xs: List<&2,List<&2,Nat>>, +id: Nat, +checks: Nat, +helper: Nat, +p: S.Policy) ->
  {run(xs,id,checks,helper) == source(xs,id,p) : S.Value}:
  +n = S.rows(xs)
  +neg = Cmp.is_lt(Z.compare(id,0n))
  +past = Cmp.is_ge(Z.compare(id,n))
  +order = Nat.cmp(id,n)
  +flag = flag(xs,id)
  +tail = path(neg,past,order,checks,flag)
  +rest : Q.Rest = Q.Inverted{tail,S.bit(True{})}
  +b = U.path(xs,id,reference(),helper,0n,rest)
  +first : Q.Rest = Q.ContinueWith{S.bit(True{}),b}
  +a = U.path(xs,id,boolean(),helper,0n,first)
  +x = U.result(xs,id,boolean())
  +y = U.result(xs,id,reference())
  +z = marked(xs,id)
  +goal = S.bit(answer(xs,id))
  %Equal.sym(S.Value,source(xs,id,p),goal,exact(xs,id,p)) : {a == _ : S.Value}
  %Equal.sym(S.Value,a,Q.resume(S.bit(x),first),U.decide(xs,id,boolean(),helper,0n,first,{==},{==})) :
    {_ == goal : S.Value}
  %Equal.sym(S.Value,b,Q.resume(S.bit(y),rest),U.decide(xs,id,reference(),helper,0n,rest,{==},{==})) :
    {S.choose(S.bit(x),S.bit(True{}),_) == goal : S.Value}
  %Equal.sym(S.Value,tail,S.bit(z),Equal.trans(S.Value,tail,last(xs,id,S.Exact{}),S.bit(z),
    flags(neg,past,order,checks,flag),safe(Z.high(63n,id),Z.high(63n,n),id,n,flag,S.Exact{}))) :
    {S.choose(S.bit(x),S.bit(True{}),S.choose(S.bit(Bool.not(y)),_,S.bit(True{}))) == goal : S.Value}
  decide(x,y,z)
