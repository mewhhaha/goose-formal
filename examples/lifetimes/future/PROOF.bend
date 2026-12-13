import Base
import ./Query.bend as Q
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.matches(hash, outer, seq, step, last, frame, scope,
    loop, new_hash, new_outer, new_seq, new_step, new_last, new_frame,
    new_scope, new_loop):
  Q.decision(L.test(hash, outer, seq, step, last, frame, scope,
    loop, new_hash, new_outer, new_seq, new_step, new_last, new_frame,
    new_scope, new_loop))

def Safety.total(hash, outer, seq, step, last, frame, scope,
    loop, new_hash, new_outer, new_seq, new_step, new_last, new_frame,
    new_scope, new_loop):
  +hash = hash
  +outer = outer
  +seq = seq
  +step = step
  +last = last
  +frame = frame
  +scope = scope
  +loop = loop
  +new_hash = new_hash
  +new_outer = new_outer
  +new_seq = new_seq
  +new_step = new_step
  +new_last = new_last
  +new_frame = new_frame
  +new_scope = new_scope
  +new_loop = new_loop
  (Q.matches(L.test(hash, outer, seq, step, last, frame, scope, loop, new_hash, new_outer, new_seq, new_step, new_last, new_frame, new_scope, new_loop)),
    L.matches(hash, outer, seq, step, last, frame, scope,
    loop, new_hash, new_outer, new_seq, new_step, new_last, new_frame,
    new_scope, new_loop))
