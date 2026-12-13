import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Model.bend as Model

# An exact future hash match suffices. Otherwise the saved top
# sequence must be active, the outer hash and all locations must
# agree, and the saved signed step must cover the proposed step.
def test(+hash: Nat, +outer: Nat, +seq: Nat, +step: Nat,
    +last: Nat, +frame: Nat, +scope: Nat, +loop: Nat,
    +new_hash: Nat, +new_outer: Nat, +new_seq: Nat, +new_step: Nat,
    +new_last: Nat, +new_frame: Nat, +new_scope: Nat, +new_loop: Nat) -> Q.Test:
  active : Q.Test = Q.Given{Cmp.is_gt(Z.compare(seq,0n))}
  same : Q.Test = Q.Both{active,Q.Given{Nat.is_eq(new_seq,seq)}}
  context : Q.Test = Q.Both{same,Q.Given{Nat.is_eq(new_outer,outer)}}
  end : Q.Test = Q.Both{context,Q.Given{Nat.is_eq(new_last,last)}}
  caller : Q.Test = Q.Both{end,Q.Given{Nat.is_eq(new_frame,frame)}}
  block : Q.Test = Q.Both{caller,Q.Given{Nat.is_eq(new_scope,scope)}}
  location : Q.Test = Q.Both{block,Q.Given{Nat.is_eq(new_loop,loop)}}
  reuse : Q.Test = Q.Both{location,Q.Given{Cmp.is_ge(Z.compare32(step,new_step))}}
  Q.Either{Q.Given{Nat.is_eq(new_hash,hash)},reuse}

law matches:
  for +hash: Nat
  for +outer: Nat
  for +seq: Nat
  for +step: Nat
  for +last: Nat
  for +frame: Nat
  for +scope: Nat
  for +loop: Nat
  for +new_hash: Nat
  for +new_outer: Nat
  for +new_seq: Nat
  for +new_step: Nat
  for +new_last: Nat
  for +new_frame: Nat
  for +new_scope: Nat
  for +new_loop: Nat
  {Model.run(hash, outer, seq, step, last, frame, scope,
    loop, new_hash, new_outer, new_seq, new_step, new_last, new_frame,
    new_scope, new_loop) ==
    Some{Q.matches(test(hash, outer, seq, step, last, frame, scope, loop, new_hash, new_outer, new_seq, new_step, new_last, new_frame, new_scope, new_loop))} : Maybe<&2,Bool>}
