import Base
import ./Bits.bend as B
import ./PROOF.bend as User
import ./Capture.bend as C
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# The shifted word occurs in every bit of the mask. Keep it open while
# the two masks are compared.
def machine(+i: Nat, +b: Nat, +shifted: Nat) -> S.Value:
  S.word(S.sum(32n,i,B.value(B.truncate(32n,B.intersect(B.digits(32n,b),
    B.truncate(32n,B.xor(B.digits(32n,shifted),B.expand([127n,127n,127n,127n,15n],32n))))))))

def source(+i: Nat, +b: Nat, +m: Nat, +shifted: Nat) -> S.Value:
  +p : S.Policy = S.Modulo{m}
  S.calculate_at(31n,S.Plus{},False{},p,S.word(i),S.binary(S.BitAnd{32n},p,S.word(b),
    S.binary(S.BitXor{32n},p,S.word(shifted),User.full())))

def same(+i: Nat, +b: Nat, +m: Nat, +shifted: Nat) -> {machine(i,b,shifted) == source(i,b,m,shifted) : S.Value}:
  {==}

def compiled(+i: Nat) -> Nat:
  W.shift_signed32(i,B.low(32n,31n))

def quoted(+i: Nat) -> Nat:
  B.low(32n,S.signed_shift(B.extend(31n,32n,i),31n))

def emitted(+i: Nat, +b: Nat, +m: Nat) ->
  {W.run(Target.code(),Target.inputs(i,b),m) == machine(i,b,compiled(i)) : S.Value}:
  {==}

# The count is a constant. Reduce it on its own, next to an open shift.
def count(+x: Nat) -> {B.low(32n,S.signed_shift(x,B.low(5n,B.low(32n,31n)))) == B.low(32n,S.signed_shift(x,31n)) : Nat}:
  {==}

def written(+i: Nat, +b: Nat, +m: Nat) ->
  {source(i,b,m,quoted(i)) == G.eval(C.tree(),C.inputs(i,b),S.Modulo{m}) : S.Value}:
  {==}

def Target.execution(i,b,m):
  +i = i
  +b = b
  +m = m
  +end = G.eval(C.tree(),C.inputs(i,b),S.Modulo{m})
  Equal.trans(S.Value,W.run(Target.code(),Target.inputs(i,b),m),machine(i,b,compiled(i)),end,emitted(i,b,m),
    %Equal.sym(Nat,compiled(i),quoted(i),count(B.extend(31n,32n,i))) : {machine(i,b,_) == end : S.Value}
    Equal.trans(S.Value,machine(i,b,quoted(i)),source(i,b,m,quoted(i)),end,same(i,b,m,quoted(i)),written(i,b,m)))
