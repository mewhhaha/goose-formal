import Base
import ./Goose.bend as G
import ./Refine.bend as R
import ./Semantics.bend as S

# A checked conversion fails before the recursive read. Wasm wraps
# the same conversion and the read sees the table returned by the call.
def input() -> G.Env:
  G.Bind{0n,S.put(5n,S.table([[3n]]),S.blank()),G.EmptyEnv{}}

def changed() -> G.Expr:
  G.Update{0n,5n,G.Revise{G.Member{0n,5n},
    G.Pair{G.Integer{0n},G.Pair{G.Integer{0n},G.CheckedSigned{7n,G.Integer{128n}}}}}}

def composed() -> G.Expr:
  G.Let{1n,G.Share{G.Pair{G.Boolean{True{}},changed()}},
    G.Let{0n,G.Second{G.Name{1n}},
    G.Ranked{0n,5n,4n,G.Return{G.Column{G.Member{0n,5n},G.Pair{G.Integer{0n},G.Integer{0n}}}}}}}

def exact() -> {G.eval(composed(),input(),S.Exact{}) == S.Fault{} : S.Value}:
  {==}

def direct(+x: Nat,+y: Nat) ->
  {G.sizing(G.Compute{S.Plus{},False{},G.Integer{x},G.Integer{y}},G.EmptyEnv{}) ==
   S.calculate(S.Plus{},False{},S.Modulo{0n},S.word(x),S.word(y)) : S.Value}:
  {==}

def wrapped(+m: Nat) ->
  {G.eval(composed(),input(),S.Modulo{m}) == S.word(128n) : S.Value}:
  {==}

# A successful exact initializer always gives the same sizing value.
# This includes every expression under a strict binding or a call.
def refines(+e: G.Expr,+env: G.Env) ->
  R.Refines(G.execute(e,env,S.Exact{}),G.sizing(e,env)):
  R.execute_simulation(e,env,0n)

def cast(+i: Nat) ->
  {G.sizing(G.Share{G.Cast32{G.Integer{i}}},G.EmptyEnv{}) ==
   S.cast32(S.Modulo{0n},S.word(i)) : S.Value}:
  {==}
