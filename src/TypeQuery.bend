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

def checked(+order: Cmp, +kind: Nat, +rule: Rule, +p: S.Policy,
  unknown: {eval(rule,S.word(0n),Cmp.is_lt(order),p) == S.bit(False{}) : S.Value}) ->
  {eval(rule,lookup(False{},Cmp.is_ge(order),Cmp.is_lt(order),kind),Cmp.is_lt(order),p) ==
    S.bit(Bool.and(Cmp.is_lt(order),test(rule,kind))) : S.Value}:
  match order:
    case LT{}:
      %concrete(rule,kind,True{},p) :
        {_ == S.bit(test(rule,kind)) : S.Value}
      Q.present_as(fill(rule,kind),p)
    case EQ{}:
      unknown
    case GT{}:
      unknown

# If a nonzero kind test succeeds, subsequent comparisons in the
# selected branch can use the same row. The zero case is a proof
# obligation on the particular rule, including any skipped reads.
def classify_as(+neg: Bool, +huge: Bool, +id: Nat, +size: Nat, +kind: Nat, +rule: Rule, +p: S.Policy,
  unknown: {eval(rule,S.word(0n),Nat.is_lt(id,size),p) == S.bit(False{}) : S.Value}) ->
  {eval(rule,lookup(Cmp.is_lt(Z.order(neg,False{},id,0n)),Cmp.is_ge(Z.order(neg,huge,id,size)),
      Nat.is_lt(id,size),kind),Nat.is_lt(id,size),p) ==
    S.bit(decision(neg,huge,Nat.is_lt(id,size),rule,kind)) : S.Value}:
  match neg huge id:
    case True{} _ _:
      unknown
    case False{} True{} 0n:
      unknown
    case False{} True{} 1n+n:
      unknown
    case False{} False{} 0n:
      checked(Nat.cmp(0n,size),kind,rule,p,unknown)
    case False{} False{} 1n+i:
      checked(Nat.cmp(1n+i,size),kind,rule,p,unknown)

def classify(+neg: Bool, +huge: Bool, +id: Nat, +size: Nat, +kind: Nat, +rule: Rule,
  unknown: {eval(rule,S.word(0n),Nat.is_lt(id,size),S.Exact{}) == S.bit(False{}) : S.Value}) ->
  {eval(rule,lookup(Cmp.is_lt(Z.order(neg,False{},id,0n)),Cmp.is_ge(Z.order(neg,huge,id,size)),
      Nat.is_lt(id,size),kind),Nat.is_lt(id,size),S.Exact{}) ==
    S.bit(decision(neg,huge,Nat.is_lt(id,size),rule,kind)) : S.Value}:
  classify_as(neg,huge,id,size,kind,rule,S.Exact{},unknown)

def machine(+rule: Rule, +kind: Nat, +order: Cmp, +checks: Nat, +rest: Q.Rest, +p: S.Policy) ->
  {Q.control(fill(rule,kind),order,checks,rest) ==
    Q.resume(eval(rule,S.word(kind),Cmp.is_lt(order),p),rest) : S.Value}:
  %concrete(rule,kind,Cmp.is_lt(order),p) :
    {Q.control(fill(rule,kind),order,checks,rest) == Q.resume(_,rest) : S.Value}
  Q.resumed(fill(rule,kind),order,checks,rest,p)

def stopped(+rest: Q.Rest, +value: S.Value, bad: {S.Fault{} == value : S.Value}) ->
  {S.Fault{} == Q.resume(value,rest) : S.Value}:
  %bad : {S.Fault{} == Q.resume(_,rest) : S.Value}
  Q.stopped(rest)

def access(+explicit: Nat, +order: Cmp, +checks: Nat, +kind: Nat, +rule: Rule, +rest: Q.Rest, +p: S.Policy,
  strict: {S.Fault{} == eval(rule,S.Fault{},Cmp.is_lt(order),p) : S.Value}) ->
  {Q.load(explicit,order,Q.control(fill(rule,kind),order,checks,rest)) ==
    Q.resume(eval(rule,S.within(Cmp.is_lt(order),S.word(kind)),Cmp.is_lt(order),p),rest) : S.Value}:
  match explicit order:
    case 0n LT{}:
      machine(rule,kind,LT{},checks,rest,p)
    case 1n+n LT{}:
      machine(rule,kind,LT{},checks,rest,p)
    case 0n EQ{}:
      stopped(rest,eval(rule,S.Fault{},False{},p),strict)
    case 1n+n EQ{}:
      stopped(rest,eval(rule,S.Fault{},False{},p),strict)
    case 0n GT{}:
      stopped(rest,eval(rule,S.Fault{},False{},p),strict)
    case 1n+n GT{}:
      stopped(rest,eval(rule,S.Fault{},False{},p),strict)

def branches(negative: Bool, past: Bool, +missing: S.Value, found: S.Value) -> S.Value:
  S.choose(S.bit(negative),missing,S.choose(S.bit(Bool.not(past)),found,missing))

def flow(negative: Bool, past: Bool, explicit: Nat, +order: Cmp, +checks: Nat, kind: Nat,
  +rule: Rule, +rest: Q.Rest) -> S.Value:
  branches(negative,past,Q.control(fill(rule,0n),order,checks,rest),
    Q.load(explicit,order,Q.control(fill(rule,kind),order,checks,rest)))

def followed(+negative: Bool, +past: Bool, +explicit: Nat, +order: Cmp, +checks: Nat, +kind: Nat,
  +rule: Rule, +rest: Q.Rest, +p: S.Policy,
  strict: {S.Fault{} == eval(rule,S.Fault{},Cmp.is_lt(order),p) : S.Value}) ->
  {flow(negative,past,explicit,order,checks,kind,rule,rest) ==
   Q.resume(eval(rule,lookup(negative,past,Cmp.is_lt(order),kind),Cmp.is_lt(order),p),rest) : S.Value}:
  match negative past:
    case True{} _:
      machine(rule,0n,order,checks,rest,p)
    case False{} True{}:
      machine(rule,0n,order,checks,rest,p)
    case False{} False{}:
      access(explicit,order,checks,kind,rule,rest,p,strict)

def run(negative: Bool, past: Bool, explicit: Nat, +order: Cmp, +checks: Nat, kind: Nat,
  +rule: Rule) -> S.Value:
  flow(negative,past,explicit,order,checks,kind,rule,Q.Finish{})

def compiled(+negative: Bool, +past: Bool, +explicit: Nat, +order: Cmp, +checks: Nat, +kind: Nat,
  +rule: Rule, +p: S.Policy,
  strict: {S.Fault{} == eval(rule,S.Fault{},Cmp.is_lt(order),p) : S.Value}) ->
  {run(negative,past,explicit,order,checks,kind,rule) ==
   eval(rule,lookup(negative,past,Cmp.is_lt(order),kind),Cmp.is_lt(order),p) : S.Value}:
  followed(negative,past,explicit,order,checks,kind,rule,Q.Finish{},p,strict)

# Both type and optimizer tables use this pattern. A signed lower
# and upper guard together establish the unsigned bound of the load.
def flag_rule(nonnegative: Bool, below: Bool, field: Q.Test) -> Q.Test:
  Q.Both{Q.Both{Q.Given{nonnegative},Q.Given{below}},field}

def guarded_flags(+order: Cmp, +field: Q.Test) ->
  {S.predicate(Q.source(flag_rule(True{},Cmp.is_lt(order),field),Cmp.is_lt(order),S.Exact{})) ==
    Some{Bool.and(Cmp.is_lt(order),Q.matches(field))} : Maybe<&2,Bool>}:
  match order:
    case LT{}:
      Q.permitted(field,True{},{==})
    case EQ{}:
      {==}
    case GT{}:
      {==}

def flag_classification(+neg: Bool, +huge: Bool, +id: Nat, +size: Nat, +field: Q.Test) ->
  {S.predicate(Q.source(flag_rule(Cmp.is_ge(Z.order(neg,False{},id,0n)),
    Cmp.is_lt(Z.order(neg,huge,id,size)),field),Nat.is_lt(id,size),S.Exact{})) ==
    Some{Bool.and(valid(neg,huge,Nat.is_lt(id,size)),Q.matches(field))} : Maybe<&2,Bool>}:
  match neg huge id:
    case True{} _ _:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n+n:
      {==}
    case False{} False{} 0n:
      guarded_flags(Nat.cmp(0n,size),field)
    case False{} False{} 1n+n:
      guarded_flags(Nat.cmp(1n+n,size),field)

# A checked index may select a stored word or a fixed sentinel.
# Keeping the sentinel symbolic also covers the compact i64 -1.
def in_range(+order: Cmp, +kind: Nat, +missing: S.Atom) ->
  {S.choose(S.bit(Cmp.is_ge(order)), S.Good{missing}, S.within(Cmp.is_lt(order), S.word(kind))) ==
    S.Good{Bool.pick(S.Atom, Cmp.is_lt(order), S.Word{kind}, missing)} : S.Value}:
  match order:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def lookup_safe(+neg: Bool, +huge: Bool, +id: Nat, +size: Nat, +kind: Nat, +missing: S.Atom) ->
  {S.choose(S.choose(S.bit(Cmp.is_lt(Z.order(neg, False{}, id, 0n))), S.bit(True{}),
             S.bit(Cmp.is_ge(Z.order(neg, huge, id, size)))),
    S.Good{missing}, S.within(Nat.is_lt(id,size), S.word(kind))) ==
    S.Good{Bool.pick(S.Atom, valid(neg,huge,Nat.is_lt(id,size)), S.Word{kind}, missing)} : S.Value}:
  match neg huge id:
    case True{} _ _:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n+n:
      {==}
    case False{} False{} 0n:
      in_range(Nat.cmp(0n,size), kind, missing)
    case False{} False{} 1n+n:
      in_range(Nat.cmp(1n+n,size), kind, missing)

def lookup_path(+negative: Bool, +past: Bool, +checks: Nat, +order: Cmp,
                +value: Nat, +missing: S.Atom) ->
  {branches(negative,past,S.Good{missing},Q.load(checks,order,S.word(value))) ==
   S.choose(S.choose(S.bit(negative),S.bit(True{}),S.bit(past)),S.Good{missing},
     S.within(Cmp.is_lt(order),S.word(value))) : S.Value}:
  match negative past checks order:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} 1n+n LT{}:
      {==}
    case False{} False{} 1n+n EQ{}:
      {==}
    case False{} False{} 1n+n GT{}:
      {==}
    case False{} False{} 0n LT{}:
      {==}
    case False{} False{} 0n EQ{}:
      {==}
    case False{} False{} 0n GT{}:
      {==}
