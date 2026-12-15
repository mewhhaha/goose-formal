import Base

# The state can include the event trace. Evaluation may observe every
# prior effect, but cannot read new private parameter temporaries.
type Effect is Data:
  Value{value: Nat, state: Nat}
  Aborted{state: Nat}

type Outcome is Data:
  Enter{values: List<&2,Nat>, state: Nat}
  Stopped{state: Nat}

def cons(value: Nat, rest: Outcome) -> Outcome:
  match rest:
    case Enter{xs,state}: Enter{value <> xs,state}
    case Stopped{state}: Stopped{state}

def direct(effect: Effect, more: Nat -> Outcome) -> Outcome:
  match effect:
    case Aborted{state}: Stopped{state}
    case Value{x,state}: cons(x,more(state))

def call(~eval: Nat -> Nat -> Effect, args: List<&2,Nat>, state: Nat) -> Outcome:
  match args:
    case Nil{}: Enter{Nil{},state}
    case arg <> rest: direct(eval(arg,state),next => call(~eval,rest,next))

# An inline block prepends each temporary to a private stack before
# evaluating the next argument. A failed evaluation skips the body.
def store(effect: Effect, stack: List<&2,Nat>, more: Nat -> List<&2,Nat> -> Outcome) -> Outcome:
  match effect:
    case Aborted{state}: Stopped{state}
    case Value{x,state}: more(state,x <> stack)

def block(~eval: Nat -> Nat -> Effect, args: List<&2,Nat>, state: Nat, stack: List<&2,Nat>) -> Outcome:
  match args:
    case Nil{}: Enter{stack,state}
    case arg <> rest: store(eval(arg,state),stack,next => xs => block(~eval,rest,next,xs))

def push(values: List<&2,Nat>, stack: List<&2,Nat>) -> List<&2,Nat>:
  match values:
    case Nil{}: stack
    case x <> xs: push(xs,x <> stack)

def installed(result: Outcome, stack: List<&2,Nat>) -> Outcome:
  match result:
    case Enter{values,state}: Enter{push(values,stack),state}
    case Stopped{state}: Stopped{state}

def prefix(+x: Nat, +result: Outcome, +stack: List<&2,Nat>) ->
  {installed(cons(x,result),stack) == installed(result,x <> stack) : Outcome}:
  match result:
    case Enter{values,state}: {==}
    case Stopped{state}: {==}

def step(~eval: Nat -> Nat -> Effect, +first: Effect, +rest: List<&2,Nat>, +stack: List<&2,Nat>,
         next: @+s:Nat -> @+xs:List<&2,Nat> ->
           {installed(call(~eval,rest,s),xs) == block(~eval,rest,s,xs) : Outcome}) ->
  {installed(direct(first,s => call(~eval,rest,s)),stack) ==
   store(first,stack,s => xs => block(~eval,rest,s,xs)) : Outcome}:
  match first:
    case Aborted{state}: {==}
    case Value{+x,+s}:
      %next(s,x <> stack) : {installed(cons(x,call(~eval,rest,s)),stack) == _ : Outcome}
      prefix(x,call(~eval,rest,s),stack)

def Agreement(~eval: Nat -> Nat -> Effect, +args: List<&2,Nat>, +bindings: List<&2,Nat>,
              +state: Nat, +stack: List<&2,Nat>) -> Type:
  {installed(call(~eval,args,state),stack) == block(~eval,bindings,state,stack) : Outcome}

def inline(~eval: Nat -> Nat -> Effect, +args: List<&2,Nat>, +state: Nat, +stack: List<&2,Nat>) ->
  Agreement(~eval,args,args,state,stack):
  match args:
    case Nil{}: {==}
    case +arg <> +rest:
      step(~eval,eval(arg,state),rest,stack,+s => +xs => inline(~eval,rest,s,xs))
