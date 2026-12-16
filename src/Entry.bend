import Base
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Shift.bend as H

# The driver can diverge or trap before calling exit. On normal
# return its i64 payload is the original word, before i32.wrap_i64.
type Driver is Data:
  Returned{status: Nat, state: Nat}
  Trapped{state: Nat}
  Running{}

type Observation is Data:
  ExitCall{status: Nat, state: Nat}
  Trap{state: Nat}
  Diverge{}

def source(width: Nat, result: Driver) -> Observation:
  match result:
    case Running{}: Diverge{}
    case Trapped{s}: Trap{s}
    case Returned{code,s}: ExitCall{B.low(width,code),s}

# Observe the call to the exit import. If the host returns, the
# next instruction is unreachable. The two call indices fit one byte.
def body(driver: Nat, host: Nat) -> List<&2,Nat>:
  [2n,64n,16n,driver,167n,16n,host,0n,0n,11n,11n]

def target(width: Nat, result: Driver) -> Observation:
  match result:
    case Running{}: Diverge{}
    case Trapped{s}: Trap{s}
    case Returned{code,s}: ExitCall{Nat.mod(code,Z.weight(width)),s}

def Agreement(+driver: Nat, +host: Nat, +bytes: List<&2,Nat>) -> Type:
  {bytes == body(driver,host) : List<&2,Nat>} &
  (@+width:Nat -> @+r:Driver -> {target(width,r) == source(width,r) : Observation})

def status(+width: Nat, +r: Driver) -> {target(width,r) == source(width,r) : Observation}:
  match r:
    case Running{}: {==}
    case Trapped{_}: {==}
    case Returned{+code,+s}:
      %H.low(width,code) : {ExitCall{Nat.mod(code,Z.weight(width)),s} == ExitCall{_,s} : Observation}
      {==}
