import Base
import ./Bits.bend as B
import ./CarryRounds.bend as A
import ./CarrySum.bend as Q
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z

# The inlined addition has its own loop in slots 5 through 9. Both
# executions reduce to the same carry rounds as the standalone adder.
def model(n: Nat, +va: S.Value, +vb: S.Value, +x: Nat, +y: Nat) ->
  {M.loop1_0(n,va,vb,S.word(x),S.word(y)) == A.run(n,x,y) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      %model(j,va,vb,A.keep(x,y),S.bits64(A.step(x,y))) :
        {S.choose(S.bit(Nat.is_ne(y,0n)),M.loop1_0(j,va,vb,S.word(A.keep(x,y)),S.word64(A.step(x,y))),S.word(x)) == S.choose(S.bit(Nat.is_ne(y,0n)),_,S.word(x)) : S.Value}
      {==}

def guard() -> G.Expr:
  G.Binary{S.Ne{},G.Name{8n},G.Integer{0n}}

def carry() -> G.Expr:
  G.Binary{S.ShiftLeft{64n},G.Binary{S.BitAnd{64n},G.Name{7n},G.Name{8n}},G.Integer{1n}}

def body() -> G.Expr:
  G.If{guard(),
    G.Let{9n,carry(),
    G.Let{7n,G.Binary{S.BitXor{64n},G.Name{7n},G.Name{8n}},
    G.Let{8n,G.Name{9n},
    G.Let{5n,G.Name{5n},G.Let{6n,G.Name{6n},G.Let{7n,G.Name{7n},G.Let{8n,G.Name{8n},G.Recur{}}}}}}}},
    G.Return{G.Name{7n}}}

# The captured loop rebinds its four live locals before each visit.
# The let for the temporary belongs to the previous environment.
def names(a: Nat,b: Nat,x: Nat,y: Nat,prior: G.Env) -> G.Env:
  G.Bind{8n,S.word(y),G.Bind{7n,S.word(x),G.Bind{6n,S.word(b),G.Bind{5n,S.word(a),prior}}}}

def more(+z: Nat,x: Nat,prior: G.Env) -> G.Env:
  G.Bind{8n,S.word(z),G.Bind{7n,S.word(x),G.Bind{9n,S.word(z),prior}}}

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

def count(input: Nat,+calls: Nat) -> {S.after_known(input,calls) == calls : Nat}:
  match input:
    case 0n: {==}
    case 1n+_: {==}

def restored(+w: Nat,+n: Nat,+a: Nat,+b: Nat,fa: Z.Below(a,Z.weight(w)),fb: Z.Below(b,Z.weight(w)),
             ok: {A.rounds(w,n,B.low(w,a),B.low(w,b)) == S.word(S.sum(w,B.low(w,a),B.low(w,b))) : S.Value}) ->
  {A.rounds(w,n,a,b) == S.word(S.sum(w,a,b)) : S.Value}:
  %B.recover(w,a,fa) : {A.rounds(w,n,_,b) == S.word(S.sum(w,_,b)) : S.Value}
  %B.recover(w,b,fb) : {A.rounds(w,n,B.low(w,a),_) == S.word(S.sum(w,B.low(w,a),_)) : S.Value}
  ok

def aligned(+n: Nat,+a: Nat,+b: Nat,
             ok: {A.rounds(64n,n,a,b) == S.word(S.sum(64n,a,b)) : S.Value}) ->
  {A.run(n,a,b) == S.word(S.sum(64n,a,b)) : S.Value}:
  ok

def bounded(+w: Nat,+a: Nat,+b: Nat,fa: Z.Below(a,Z.weight(w)),fb: Z.Below(b,Z.weight(w))) ->
  {A.rounds(w,1n+w,a,b) == S.word(S.sum(w,a,b)) : S.Value}:
  restored(w,1n+w,a,b,fa,fb,Q.wrapped(w,a,b))

def ordinary(+a: Nat,+b: Nat,fa: Z.Below(a,Z.weight(64n)),fb: Z.Below(b,Z.weight(64n))) ->
  {A.run(65n,a,b) == S.word(S.sum(64n,a,b)) : S.Value}:
  aligned(65n,a,b,bounded(64n,a,b,fa,fb))

def fixed(+a: Nat,+b: Nat) ->
  {M.callee0(S.word(a),S.word(b)) == A.run(65n,a,b) : S.Value}:
  %count(a,65n) : {M.callee0(S.word(a),S.word(b)) == A.run(_,a,b) : S.Value}
  model(S.allowed(63n,S.word(a)),S.word(a),S.word(b),a,b)

def restored_sum(+w: Nat,+a: Nat,+b: Nat,fa: Z.Below(a,Z.weight(w)),fb: Z.Below(b,Z.weight(w))) ->
  {S.word(S.sum(w,B.low(w,a),B.low(w,b))) == S.word(S.sum(w,a,b)) : S.Value}:
  +x = B.low(w,a)
  +y = B.low(w,b)
  %B.recover(w,a,fa) : {S.word(S.sum(w,x,y)) == S.word(S.sum(w,_,b)) : S.Value}
  %B.recover(w,b,fb) : {S.word(S.sum(w,x,y)) == S.word(S.sum(w,x,_)) : S.Value}
  {==}

def complete(+x: Nat,+y: Nat) ->
  {M.callee0(S.word(B.low(64n,x)),S.word(B.low(64n,y))) == S.word(S.sum(64n,B.low(64n,x),B.low(64n,y))) : S.Value}:
  +a = B.low(64n,x)
  +b = B.low(64n,y)
  Equal.trans(S.Value,M.callee0(S.word(a),S.word(b)),A.run(65n,a,b),S.word(S.sum(64n,a,b)),
    fixed(a,b),aligned(65n,a,b,Q.wrapped(64n,x,y)))

def added(+a: Nat,+b: Nat,fa: Z.Below(a,Z.weight(64n)),fb: Z.Below(b,Z.weight(64n))) ->
  {M.callee0(S.word64(a),S.word64(b)) == S.word(S.sum(64n,a,b)) : S.Value}:
  +x = B.low(64n,a)
  +y = B.low(64n,b)
  Equal.trans(S.Value,M.callee0(S.word(x),S.word(y)),S.word(S.sum(64n,x,y)),S.word(S.sum(64n,a,b)),
    complete(a,b),restored_sum(64n,a,b,fa,fb))

# Keep the width abstract while moving a range fact across a conversion.
def from_low(+w: Nat,+x: Nat,+z: Nat,same: {x == B.low(w,z) : Nat}) -> Z.Below(x,Z.weight(w)):
  %Equal.sym(Nat,x,B.low(w,z),same) : Z.Below(_,Z.weight(w))
  B.low_fits(w,z)
