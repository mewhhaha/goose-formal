import Base
import ./Semantics.bend as S
import ./Query.bend as Q
import ./LAWS.bend as L
import ./Target.bend as Target

def Target.execution(hash, outer, seq, step, last, frame, scope,
    loop, new_hash, new_outer, new_seq, new_step, new_last, new_frame,
    new_scope, new_loop, record, m):
  Q.resumed(L.test(hash, outer, seq, step, last, frame, scope,
    loop, new_hash, new_outer, new_seq, new_step, new_last, new_frame,
    new_scope, new_loop),
    LT{},0n,Q.Finish{},S.Modulo{m})
