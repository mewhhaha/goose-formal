import Base
import ./Bits.bend as B
import ./CarrySum.bend as Q
import ./DepthLimit.bend as D
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./CarryRounds.bend as A

# WTime threads the current sum and carry through a recursive call.
def model(n: Nat, +va: S.Value, +vb: S.Value, +x: Nat, +y: Nat) ->
  {M.loop0_0(n,va,vb,S.word(x),S.word(y)) == A.run(n,x,y) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      %model(j,va,vb,A.keep(x,y),S.bits64(A.step(x,y))) :
        {S.choose(S.bit(Nat.is_ne(y,0n)),M.loop0_0(j,va,vb,S.word(A.keep(x,y)),S.word64(A.step(x,y))),S.word(x)) == S.choose(S.bit(Nat.is_ne(y,0n)),_,S.word(x)) : S.Value}
      {==}

def guard() -> G.Expr:
  G.Binary{S.Ne{},G.Name{3n},G.Integer{0n}}

def carry() -> G.Expr:
  G.Binary{S.ShiftLeft{64n},G.Binary{S.BitAnd{64n},G.Name{2n},G.Name{3n}},G.Integer{1n}}

def body() -> G.Expr:
  G.If{guard(),
    G.Let{4n,carry(),
    G.Let{2n,G.Binary{S.BitXor{64n},G.Name{2n},G.Name{3n}},
    G.Let{3n,G.Name{4n},
    G.Let{0n,G.Name{0n},G.Let{1n,G.Name{1n},G.Let{2n,G.Name{2n},G.Let{3n,G.Name{3n},G.Recur{}}}}}}}},
    G.Return{G.Name{2n}}}

# The captured loop rebinds its four live locals before each visit.
# The let for the temporary belongs to the previous environment.
def names(a: Nat,b: Nat,x: Nat,y: Nat,prior: G.Env) -> G.Env:
  G.Bind{3n,S.word(y),G.Bind{2n,S.word(x),G.Bind{1n,S.word(b),G.Bind{0n,S.word(a),prior}}}}

def input(+a: Nat,+b: Nat) -> G.Env:
  G.Bind{3n,S.word(b),G.Bind{2n,S.word(a),G.Bind{1n,S.word(b),G.Bind{0n,S.word(a),G.EmptyEnv{}}}}}

def more(+z: Nat,x: Nat,prior: G.Env) -> G.Env:
  G.Bind{3n,S.word(z),G.Bind{2n,S.word(x),G.Bind{4n,S.word(z),prior}}}

def choice(+b: Bool,+x: Nat, +left: S.Value,+right: S.Value,same: {left == right : S.Value}) ->
  {S.choose(S.bit(b),left,S.word(x)) == S.choose(S.bit(b),right,S.word(x)) : S.Value}:
  %same : {S.choose(S.bit(b),left,S.word(x)) == S.choose(S.bit(b),_,S.word(x)) : S.Value}
  {==}

def loop(n: Nat,a: Nat,b: Nat,x: Nat,y: Nat,prior: G.Env,p: S.Policy) -> S.Value:
  G.execute(G.descend(n,0n,body()),names(a,b,x,y,prior),p)

def source(n: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+prior: G.Env,+p: S.Policy) ->
  {loop(n,a,b,x,y,prior,p) == A.run(n,x,y) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      +z = S.bits64(A.step(x,y))
      +w = A.keep(x,y)
      +next = more(z,w,names(a,b,x,y,prior))
      choice(Nat.is_ne(y,0n),x,loop(j,a,b,w,z,next,p),A.run(j,w,z),source(j,a,b,w,z,next,p))

def both(+a: Nat,+b: Nat,+p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(a,b),p) == A.run(S.allowed(63n,S.word64(a)),S.bits64(a),S.bits64(b)) : S.Value}:
  +x = S.bits64(a)
  +y = S.bits64(b)
  source(S.allowed(63n,S.word(x)),x,y,x,y,input(x,y),p)

def translation(+a: Nat,+b: Nat) ->
  {M.run(a,b) == G.eval(C.tree(),C.inputs(a,b),S.Exact{}) : S.Value}:
  +v = A.run(S.allowed(63n,S.word64(a)),S.bits64(a),S.bits64(b))
  Equal.trans(S.Value,M.run(a,b),v,G.eval(C.tree(),C.inputs(a,b),S.Exact{}),
    model(S.allowed(63n,S.word64(a)),S.word64(a),S.word64(b),S.bits64(a),S.bits64(b)),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(a,b),S.Exact{}),v,both(a,b,S.Exact{})))

def fixed(+a: Nat,+b: Nat) ->
  {A.run(S.allowed(63n,S.word64(a)),S.bits64(a),S.bits64(b)) == A.run(65n,S.bits64(a),S.bits64(b)) : S.Value}:
  +x = S.bits64(a)
  +y = S.bits64(b)
  %D.known(x,65n) : {A.run(S.after_known(x,65n),x,y) == A.run(_,x,y) : S.Value}
  {==}

# Specialize at a symbolic count before setting the 64-bit bound.
def aligned(+n: Nat,+a: Nat,+b: Nat,
    proof: {A.rounds(64n,n,B.low(64n,a),B.low(64n,b)) == S.word(S.sum(64n,B.low(64n,a),B.low(64n,b))) : S.Value}) ->
    {A.run(n,S.bits64(a),S.bits64(b)) == S.word(S.sum(64n,S.bits64(a),S.bits64(b))) : S.Value}:
  proof

def bounded(+a: Nat,+b: Nat) ->
    {A.run(65n,S.bits64(a),S.bits64(b)) == S.word(S.sum(64n,S.bits64(a),S.bits64(b))) : S.Value}:
  aligned(65n,a,b,Q.wrapped(64n,a,b))

def initial(+a: Nat,+b: Nat) ->
    {M.run(a,b) == A.run(S.allowed(63n,S.word64(a)),S.bits64(a),S.bits64(b)) : S.Value}:
  model(S.allowed(63n,S.word64(a)),S.word64(a),S.word64(b),S.bits64(a),S.bits64(b))

def L.wrapped(a,b):
  +a = a
  +b = b
  +x = S.bits64(a)
  +y = S.bits64(b)
  +out = S.word(S.sum(64n,x,y))
  +before = A.run(S.allowed(63n,S.word64(a)),x,y)
  Equal.trans(S.Value,M.run(a,b),before,out,
    initial(a,b),
    Equal.trans(S.Value,before,A.run(65n,x,y),out,fixed(a,b),
      bounded(a,b)))

def Safety.total(a,b):
  +a = a
  +b = b
  (S.Word{S.sum(64n,S.bits64(a),S.bits64(b))},L.wrapped(a,b))
