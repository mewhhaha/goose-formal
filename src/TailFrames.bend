import Base
import ./BINDINGS.bend as N
import ./Contracts.bend as K
import ./Goose.bend as G
import ./RelativeSource.bend as V
import ./Rename.bend as R
import ./Requires.bend as Q
import ./StorageSource.bend as P

# A nested query runs the checked body of its own capture under other
# names, although its calls are guarded by the rules of this function.
def body(check: Bool,+e: G.Expr) -> G.Expr:
  Bool.pick(G.Expr,check,K.enforce(e,Q.rules()),e)

def storage(+check: Bool) ->
  {body(check,N.tail_storage()) == R.move(P.frame(check),N.storage_names()) : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}

def relative(+check: Bool) ->
  {body(check,N.tail_relative()) == R.move(V.frame(check),N.relative_names()) : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}

def storage_good(+check: Bool) -> {R.good(P.frame(check),R.slots(N.storage_names())) == True{} : Bool}:
  match check:
    case True{}: {==}
    case False{}: {==}

def relative_good(+check: Bool) -> {R.good(V.frame(check),R.slots(N.relative_names())) == True{} : Bool}:
  match check:
    case True{}: {==}
    case False{}: {==}
