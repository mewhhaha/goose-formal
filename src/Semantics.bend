import Base

# A word denotes its unsigned magnitude. i64 parameters enter as their
# bit patterns, and byte slices enter as their valid length in bytes.
type Value is Data:
  Fault{}
  Bit{value: Bool}
  Word{value: Nat}

type Policy is Data:
  Exact{}
  Modulo{modulus: Nat}

type Op is Data:
  And{}
  Or{}
  Eq{}
  Ne{}
  Lt{}
  Gt{}
  Le{}
  Ge{}
  Sub{}

def predicate(x: Value) -> Maybe<&2, Bool>:
  match x:
    case Bit{v}:
      Some{v}
    case _:
      None{}

def invert(x: Value) -> Value:
  match x:
    case Bit{v}:
      Bit{Bool.not(v)}
    case _:
      Fault{}

# A skipped operand cannot affect the result, even if it would fault.
def choose(c: Value, yes: Value, no: Value) -> Value:
  match c:
    case Bit{True{}}:
      yes
    case Bit{False{}}:
      no
    case _:
      Fault{}

# A let initializer always runs, including unused bindings.
def seq(initial: Value, rest: Value) -> Value:
  match initial:
    case Fault{}:
      Fault{}
    case _:
      rest

def logic(op: Op, a: Bool, b: Value) -> Value:
  match op a:
    case And{} False{}:
      Bit{False{}}
    case And{} True{}:
      b
    case Or{} True{}:
      Bit{True{}}
    case Or{} False{}:
      b
    case _ _:
      Fault{}

# Goose unsigned subtraction wraps, including in debug builds (spec 6.2).
# For 0 <= a < b < modulus the wrapped result is modulus + a - b.
def checked(ok: Bool, difference: Nat) -> Value:
  match ok:
    case True{}:
      Word{difference}
    case False{}:
      Fault{}

def wrapped(ok: Bool, m: Nat, a: Nat, b: Nat) -> Value:
  match ok:
    case True{}:
      Word{Nat.sub(a, b)}
    case False{}:
      Word{Nat.sub(Nat.add(m, a), b)}

def subtract(ok: Bool, policy: Policy, a: Nat, b: Nat) -> Value:
  match policy:
    case Exact{}:
      checked(ok, Nat.sub(a, b))
    case Modulo{m}:
      wrapped(ok, m, a, b)

def arithmetic(op: Op, policy: Policy, +a: Nat, +b: Nat) -> Value:
  match op:
    case Eq{}:
      Bit{Nat.is_eq(a, b)}
    case Ne{}:
      Bit{Nat.is_ne(a, b)}
    case Lt{}:
      Bit{Nat.is_lt(a, b)}
    case Gt{}:
      Bit{Nat.is_gt(a, b)}
    case Le{}:
      Bit{Nat.is_le(a, b)}
    case Ge{}:
      Bit{Nat.is_ge(a, b)}
    case Sub{}:
      subtract(Nat.is_le(b, a), policy, a, b)
    case _:
      Fault{}

def right(op: Op, policy: Policy, a: Nat, b: Value) -> Value:
  match b:
    case Word{y}:
      arithmetic(op, policy, a, y)
    case _:
      Fault{}

def binary(op: Op, policy: Policy, a: Value, b: Value) -> Value:
  match a:
    case Fault{}:
      Fault{}
    case Bit{x}:
      logic(op, x, b)
    case Word{x}:
      right(op, policy, x, b)
