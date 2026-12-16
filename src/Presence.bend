import Base

# A positive edge requires a conjunction to succeed. A negative edge
# requires a disjunction to fail. The other operands have arbitrary
# results. Only executions reaching the use require a reference.
def combine(positive: Bool, x: Bool, y: Bool) -> Bool:
  match positive:
    case True{}: Bool.and(x,y)
    case False{}: Bool.or(x,y)

def at(xs: List<&2,Bool>, i: Nat) -> Bool:
  match xs i:
    case Nil{} _: False{}
    case x <> _ 0n: x
    case _ <> rest 1n+n: at(rest,n)

def condition(+positive: Bool, +depth: Nat, result: Bool, +others: List<&2,Bool>) -> Bool:
  match depth:
    case 0n: result
    case 1n+ +n: combine(positive,condition(positive,n,result,others),at(others,n))

def compare(positive: Bool, pointer: Nat) -> Bool:
  match pointer:
    case 0n: Bool.not(positive)
    case 1n+_: positive

def reaches(positive: Bool, result: Bool) -> Bool:
  match positive:
    case True{}: result
    case False{}: Bool.not(result)

def allowed(+positive: Bool, depth: Nat, p: Nat, +others: List<&2,Bool>) -> Bool:
  reaches(positive,condition(positive,depth,compare(positive,p),others))

def absorbs(+positive: Bool, +x: Bool) ->
  {combine(positive,Bool.not(positive),x) == Bool.not(positive) : Bool}:
  match positive:
    case True{}: {==}
    case False{}: {==}

def blocked(+positive: Bool, +depth: Nat, +others: List<&2,Bool>) ->
  {condition(positive,depth,Bool.not(positive),others) == Bool.not(positive) : Bool}:
  match depth:
    case 0n: {==}
    case 1n+n:
      %Equal.sym(Bool,condition(positive,n,Bool.not(positive),others),Bool.not(positive),blocked(positive,n,others)) :
        {combine(positive,_,at(others,n)) == Bool.not(positive) : Bool}
      absorbs(positive,at(others,n))

def checked(p: Nat, edge: Bool) -> Maybe<&2,Nat>:
  match p:
    case 0n: None{}
    case 1n+n: Bool.pick(Maybe<&2,Nat>,edge,Some{1n+n},None{})

def direct(p: Nat, edge: Bool) -> Maybe<&2,Nat>:
  Bool.pick(Maybe<&2,Nat>,edge,Some{p},None{})

def Safe(+positive: Bool, +depth: Nat, +p: Nat, +others: List<&2,Bool>) -> Type:
  {checked(p,allowed(positive,depth,p,others)) ==
   direct(p,allowed(positive,depth,p,others)) : Maybe<&2,Nat>}

def skipped(+positive: Bool) ->
  {None{} == direct(0n,reaches(positive,Bool.not(positive))) : Maybe<&2,Nat>}:
  match positive:
    case True{}: {==}
    case False{}: {==}

def prove(+positive: Bool, +depth: Nat, +p: Nat, +others: List<&2,Bool>) ->
  {checked(p,allowed(positive,depth,p,others)) ==
   direct(p,allowed(positive,depth,p,others)) : Maybe<&2,Nat>}:
  match p:
    case 0n:
      %Equal.sym(Bool,condition(positive,depth,Bool.not(positive),others),Bool.not(positive),blocked(positive,depth,others)) :
        {None{} == direct(0n,reaches(positive,_)) : Maybe<&2,Nat>}
      skipped(positive)
    case 1n+_: {==}
