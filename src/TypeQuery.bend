import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q

# A type query tests a kind returned by a helper. Other cells may
# only be read on a path established by the previous tests.
type Rule is Data:
  KindIs{tag: Nat}
  Read{fields: Q.Test}
  EitherOf{left: Rule, right: Rule}
  BothOf{left: Rule, right: Rule}
  Bound{body: Rule}

def fill(rule: Rule, +kind: Nat) -> Q.Test:
  match rule:
    case KindIs{tag}:
      Q.Given{Nat.is_eq(kind,tag)}
    case Read{fields}:
      fields
    case EitherOf{a,b}:
      Q.Either{fill(a,kind),fill(b,kind)}
    case BothOf{a,b}:
      Q.Both{fill(a,kind),fill(b,kind)}
    case Bound{body}:
      fill(body,kind)

def eval(rule: Rule, +v: S.Value, +inside: Bool, +p: S.Policy) -> S.Value:
  match rule:
    case KindIs{tag}:
      S.binary(S.Eq{},p,v,S.word(tag))
    case Read{fields}:
      Q.source(fields,inside,p)
    case EitherOf{a,b}:
      S.binary(S.Or{},p,eval(a,v,inside,p),eval(b,v,inside,p))
    case BothOf{a,b}:
      S.binary(S.And{},p,eval(a,v,inside,p),eval(b,v,inside,p))
    case Bound{body}:
      S.seq(v,eval(body,v,inside,p))

def concrete(rule: Rule, +kind: Nat, +inside: Bool, +p: S.Policy) ->
  {Q.source(fill(rule,kind),inside,p) == eval(rule,S.word(kind),inside,p) : S.Value}:
  match rule:
    case KindIs{tag}:
      {==}
    case Read{fields}:
      {==}
    case Bound{body}:
      concrete(body,kind,inside,p)
    case EitherOf{+a,+b}:
      %concrete(a,kind,inside,p) :
        {Q.source(fill(EitherOf{a,b},kind),inside,p) ==
         S.binary(S.Or{},p,_,eval(b,S.word(kind),inside,p)) : S.Value}
      %concrete(b,kind,inside,p) :
        {Q.source(fill(EitherOf{a,b},kind),inside,p) ==
         S.binary(S.Or{},p,Q.source(fill(a,kind),inside,p),_) : S.Value}
      {==}
    case BothOf{+a,+b}:
      %concrete(a,kind,inside,p) :
        {Q.source(fill(BothOf{a,b},kind),inside,p) ==
         S.binary(S.And{},p,_,eval(b,S.word(kind),inside,p)) : S.Value}
      %concrete(b,kind,inside,p) :
        {Q.source(fill(BothOf{a,b},kind),inside,p) ==
         S.binary(S.And{},p,Q.source(fill(a,kind),inside,p),_) : S.Value}
      {==}

# The helper returns TY_UNKNOWN on negative or missing IDs.
def lookup(negative: Bool, past: Bool, inside: Bool, kind: Nat) -> S.Value:
  S.choose(S.choose(S.bit(negative),S.bit(True{}),S.bit(past)),
    S.word(0n), S.within(inside,S.word(kind)))

def valid(negative: Bool, huge: Bool, inside: Bool) -> Bool:
  Bool.and(Bool.not(negative),Bool.and(Bool.not(huge),inside))

def test(rule: Rule, kind: Nat) -> Bool:
  Q.matches(fill(rule,kind))

def decision(negative: Bool, huge: Bool, inside: Bool, rule: Rule, kind: Nat) -> Bool:
  Bool.and(valid(negative,huge,inside),test(rule,kind))

def checked(+order: Cmp, +kind: Nat, +rule: Rule,
  unknown: {eval(rule,S.word(0n),Cmp.is_lt(order),S.Exact{}) == S.bit(False{}) : S.Value}) ->
  {eval(rule,lookup(False{},Cmp.is_ge(order),Cmp.is_lt(order),kind),Cmp.is_lt(order),S.Exact{}) ==
    S.bit(Bool.and(Cmp.is_lt(order),test(rule,kind))) : S.Value}:
  match order:
    case LT{}:
      %concrete(rule,kind,True{},S.Exact{}) :
        {_ == S.bit(test(rule,kind)) : S.Value}
      Q.present(fill(rule,kind))
    case EQ{}:
      unknown
    case GT{}:
      unknown

# If a nonzero kind test succeeds, subsequent comparisons in the
# selected branch can use the same row. The zero case is a proof
# obligation on the particular rule, including any skipped reads.
def classify(+neg: Bool, +huge: Bool, +id: Nat, +size: Nat, +kind: Nat, +rule: Rule,
  unknown: {eval(rule,S.word(0n),Nat.is_lt(id,size),S.Exact{}) == S.bit(False{}) : S.Value}) ->
  {eval(rule,lookup(Cmp.is_lt(Z.order(neg,False{},id,0n)),Cmp.is_ge(Z.order(neg,huge,id,size)),
      Nat.is_lt(id,size),kind),Nat.is_lt(id,size),S.Exact{}) ==
    S.bit(decision(neg,huge,Nat.is_lt(id,size),rule,kind)) : S.Value}:
  match neg huge id:
    case True{} _ _:
      unknown
    case False{} True{} 0n:
      unknown
    case False{} True{} 1n+n:
      unknown
    case False{} False{} 0n:
      checked(Nat.cmp(0n,size),kind,rule,unknown)
    case False{} False{} 1n+i:
      checked(Nat.cmp(1n+i,size),kind,rule,unknown)

def machine(+rule: Rule, +kind: Nat, +order: Cmp, +checks: Nat, +p: S.Policy) ->
  {Q.control(fill(rule,kind),order,checks,Q.Finish{}) ==
    eval(rule,S.word(kind),Cmp.is_lt(order),p) : S.Value}:
  +tests = fill(rule,kind)
  Equal.trans(S.Value,Q.control(tests,order,checks,Q.Finish{}),
    Q.source(tests,Cmp.is_lt(order),p),eval(rule,S.word(kind),Cmp.is_lt(order),p),
    Q.compiled(tests,order,checks,p),concrete(rule,kind,Cmp.is_lt(order),p))

def access(+explicit: Nat, +order: Cmp, +checks: Nat, +kind: Nat, +rule: Rule, +p: S.Policy,
  strict: {S.Fault{} == eval(rule,S.Fault{},Cmp.is_lt(order),p) : S.Value}) ->
  {Q.load(explicit,order,Q.control(fill(rule,kind),order,checks,Q.Finish{})) ==
    eval(rule,S.within(Cmp.is_lt(order),S.word(kind)),Cmp.is_lt(order),p) : S.Value}:
  match explicit order:
    case 0n LT{}:
      machine(rule,kind,LT{},checks,p)
    case 1n+n LT{}:
      machine(rule,kind,LT{},checks,p)
    case 0n EQ{}:
      strict
    case 1n+n EQ{}:
      strict
    case 0n GT{}:
      strict
    case 1n+n GT{}:
      strict

def branches(negative: Bool, past: Bool, +missing: S.Value, found: S.Value) -> S.Value:
  S.choose(S.bit(negative),missing,S.choose(S.bit(Bool.not(past)),found,missing))

def run(negative: Bool, past: Bool, explicit: Nat, +order: Cmp, +checks: Nat, kind: Nat,
  +rule: Rule) -> S.Value:
  branches(negative,past,Q.control(fill(rule,0n),order,checks,Q.Finish{}),
    Q.load(explicit,order,Q.control(fill(rule,kind),order,checks,Q.Finish{})))

def compiled(+negative: Bool, +past: Bool, +explicit: Nat, +order: Cmp, +checks: Nat, +kind: Nat,
  +rule: Rule, +p: S.Policy,
  strict: {S.Fault{} == eval(rule,S.Fault{},Cmp.is_lt(order),p) : S.Value}) ->
  {run(negative,past,explicit,order,checks,kind,rule) ==
   eval(rule,lookup(negative,past,Cmp.is_lt(order),kind),Cmp.is_lt(order),p) : S.Value}:
  match negative past:
    case True{} _:
      machine(rule,0n,order,checks,p)
    case False{} True{}:
      machine(rule,0n,order,checks,p)
    case False{} False{}:
      access(explicit,order,checks,kind,rule,p,strict)
