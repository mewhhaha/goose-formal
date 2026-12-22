import Base
import ./SizeCode.bend as V
import ./Semantics.bend as S
import ./GuardScanLimit.bend as Q
import ./Wasm.bend as W
import ./Target.bend as T
import ./CodeSplit.bend as A

# In cc_run_reference the fourth short-circuit arm ends with the
# two-argument call to cc_self_run. Its own call to the scan is still
# selected below. Neither selection substitutes for proving linkage.
def arm(site: W.Code) -> W.Code:
  match site:
    case W.If32{yes,W.Step{W.False32{},W.End{}},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}: yes
    case _: W.exhausted()

# In cc_stage_kind the array arm continues with an If32. Select only
# the wrapper candidate. StageKind checks both call indices and bodies.
def stage(site: W.Code) -> W.Code:
  match site:
    case W.Step{W.Get{0n},W.Step{W.Get{1n},W.Call{W.Groups{113n,21n},2n,child,W.If32{W.Step{W.True32{},W.End{}},_,_}}}}:
      child
    case _: T.code()

def caller(site: W.Code) -> W.Code:
  match site:
    case W.Call{_,2n,child,W.End{}}: child
    case _: stage(A.block(6n,A.block(8n,A.body(T.code()))))

def runner() -> W.Code:
  caller(A.after(40n,arm(A.after(6n,A.body(T.code())))))

# A standalone scan saves the receiver before probing the memo. The
# array wrapper loads it twice and invokes the scan at its final call.
# This selects only a candidate. The linkage proofs reconstruct the
# entire entry, including the callee and the original call index.
def select(root: W.Code,op: W.Code,site: W.Code) -> W.Code:
  match op site:
    case W.Step{W.Set{4n},_} W.End{}: root
    case W.Step{W.Get{0n},_} W.Call{_,2n,child,W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}: child
    case _ _: W.exhausted()

def raw() -> W.Code:
  +entry = A.body(runner())
  select(runner(),A.after(2n,entry),A.after(41n,entry))

def main() -> W.Code:
  A.body(raw())

def decision() -> W.Code:
  A.block(15n,main())

def scan() -> W.Code:
  A.after(135n,decision())

def ops() -> W.Code:
  A.body(A.block(135n,decision()))

def size(depth: Nat, visits: Nat) -> W.Code:
  W.descend(depth,visits,T.fold_index(),T.fold_body())

def check(child: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{1n},W.Call{T.fold_index(),2n,child,
    W.Step{W.Const64{1n},W.Step{W.Eq64{},W.End{}}}}}}

# Keep the scan's own loop and all its labels intact. Only the recursive
# size query is expanded by the nested query linker.
def body(child: W.Code,tail: W.Code) -> W.Code:
  rest = A.take(95n,A.after(40n,decision()),tail)
  A.take(39n,decision(),W.If32{check(child),W.Step{W.False32{},W.End{}},rest})

def outer(child: W.Code) -> W.Code:
  A.swap(15n,main(),body(child,scan()))

def whole(child: W.Code) -> W.Code:
  A.swap(0n,raw(),outer(child))

def linked(+depth: Nat,+visits: Nat) ->
  {W.embedded(raw(),T.queries(),depth,visits) == whole(size(depth,visits)) : W.Code}:
  {==}

def allowance(+child: W.Code) ->
  {W.allowance(whole(child)) == W.forwarded_frame(child,W.scratch()) : Nat}:
  {==}

def fixed(+s: S.Schedule) ->
  {Q.quote(V.code(s)) == V.code(s) : W.Code}:
  match s:
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}
    case S.Query{+fields}:
      %Equal.sym(W.Code,Q.quote(V.code(fields)),V.code(fields),fixed(fields)) : {V.whole(_) == V.whole(V.code(fields)) : W.Code}
      {==}
    case S.Visit{+head,+tail}:
      %Equal.sym(W.Code,Q.quote(V.code(head)),V.code(head),fixed(head)) : {V.step(_,Q.quote(V.code(tail))) == V.step(V.code(head),V.code(tail)) : W.Code}
      %Equal.sym(W.Code,Q.quote(V.code(tail)),V.code(tail),fixed(tail)) : {V.step(V.code(head),_) == V.step(V.code(head),V.code(tail)) : W.Code}
      {==}

def linked_fixed(+depth: Nat,+visits: Nat) ->
  {Q.quote(size(depth,visits)) == size(depth,visits) : W.Code}:
  %V.schedule(depth,visits) : {Q.quote(_) == _ : W.Code}
  fixed(S.schedule(depth,visits))

def prefix(child: W.Code) -> W.Code:
  body(child,W.End{})

def exact(+depth: Nat,+visits: Nat) ->
  {Q.quote(prefix(size(depth,visits))) == prefix(size(depth,visits)) : W.Code}:
  %Equal.sym(W.Code,Q.quote(size(depth,visits)),size(depth,visits),linked_fixed(depth,visits)) : {prefix(_) == prefix(size(depth,visits)) : W.Code}
  {==}

def bridge(+depth: Nat,+visits: Nat,+f: W.Flow,+m: Nat,+n: Nat) ->
  {W.limited(A.take(135n,body(size(depth,visits),scan()),W.End{}),f,m,n) ==
   W.exec(A.take(135n,body(size(depth,visits),scan()),W.End{}),f,m) : W.Flow}:
  Q.same(prefix(size(depth,visits)),f,m,n,exact(depth,visits))

# The scheduler never introduces an allocation. Preserve the scratch
# computation over both the child and the rest of every visit schedule.
def frame(+s: S.Schedule,+k: Nat) ->
  {W.forwarded_frame(V.code(s),k) == k : Nat}:
  match s:
    case S.Exhausted{}: {==}
    case S.NoChild{}: {==}
    case S.Query{fields}: frame(fields,k)
    case S.Visit{+head,+tail}:
      %Equal.sym(Nat,W.forwarded_frame(V.code(tail),k),k,frame(tail,k)) :
        {W.forwarded_frame(V.code(head),_) == k : Nat}
      frame(head,k)

def budget(+depth: Nat,+visits: Nat) ->
  {W.allowance(whole(size(depth,visits))) == W.scratch() : Nat}:
  %Equal.sym(Nat,W.allowance(whole(size(depth,visits))),W.forwarded_frame(size(depth,visits),W.scratch()),
    allowance(size(depth,visits))) : {_ == W.scratch() : Nat}
  %V.schedule(depth,visits) : {W.forwarded_frame(_,W.scratch()) == W.scratch() : Nat}
  frame(S.schedule(depth,visits),W.scratch())
