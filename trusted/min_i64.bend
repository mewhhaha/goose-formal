import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

def source_order(+order: Cmp, +a: Nat, +b: Nat) ->
  {S.choose(S.bit(Cmp.is_lt(order)),S.word(b),S.word(a)) ==
   S.word(Bool.pick(Nat,Cmp.is_lt(order),b,a)) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def target_order(+order: Cmp, +a: Nat, +b: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.word(a),S.word(b)) ==
   S.word(Bool.pick(Nat,Cmp.is_lt(order),b,a)) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

# The independently reconstructed leaf has two ordinary scalar parameters.
def source(+a: Nat, +b: Nat) ->
  {G.eval(C.tree(),C.inputs(a,b),S.Exact{}) ==
   S.word(Bool.pick(Nat,Cmp.is_lt(Z.compare(b,a)),b,a)) : S.Value}:
  source_order(Z.compare(b,a),a,b)

# The separately emitted instance has an additional i32 parameter.
# Its value is arbitrary. No direct-call ABI exception is needed.
def emitted(+a: Nat, +b: Nat, extra: Nat, m: Nat) ->
  {W.run(T.code(),W.SetAt{2n,W.Full32{extra},W.SetAt{1n,W.Long{b},
      W.SetAt{0n,W.Long{a},W.BaseLocals{}}}},m) ==
   S.word(Bool.pick(Nat,Cmp.is_lt(Z.compare(b,a)),b,a)) : S.Value}:
  target_order(Z.compare(b,a),a,b)
