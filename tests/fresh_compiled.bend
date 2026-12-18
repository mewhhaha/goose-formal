import Base
import ./ClassAgreement.bend as A
import ./Verify.bend as Verified
import ./Target.bend as T
import ./LAWS.bend as L
import ./ClassInvariant.bend as H
import ./SizeFresh.bend as V
import ./SizeClass.bend as D
import ./SizeResult.bend as R
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Model.bend as M

# Apply both the law and the generic compiled theorem from the actual
# receipt. The second execution starts from the first output receiver.
def run(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +r: Nat, +d: Nat, +h: Nat, +e: Nat, +g: Nat, +m: Nat) -> S.Value:
  W.recursive(T.code(),T.inputs(xs,ys,id,r,d,h,e,g),m,T.recursion(),ys,5n,
    S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs)

def compose(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +r: Nat, +d: Nat, +h: Nat, +e: Nat, +g: Nat, +m: Nat,
          proof: A.Output(xs,ys,id)) ->
  (&zs:List<&2,List<&2,Nat>> ->
    {run(xs,ys,id,r,d,h,e,g,m) == S.Good{S.Pair{S.Word{V.value(xs,ys,id)},D.record(xs,zs)}} : S.Value} &
    {run(xs,zs,id,r,d,h,e,g,m) == S.Good{S.Pair{S.Word{V.value(xs,ys,id)},D.record(xs,zs)}} : S.Value} &
    R.Allowed(xs,zs,id) & H.Valid(xs,zs)):
  (+zs,+first,sound,allowed,again) = proof
  +value : S.Atom = S.Pair{S.Word{V.value(xs,ys,id)},D.record(xs,zs)}
  second = Equal.trans(S.Value,M.run(xs,zs,id),M.run(xs,ys,id),S.Good{value},again,first)
  (zs,T.compiled(xs,ys,id,r,d,h,e,g,m,value,first),T.compiled(xs,zs,id,r,d,h,e,g,m,value,second),allowed,sound)

def fresh(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +r: Nat, +d: Nat, +h: Nat, +e: Nat, +g: Nat, +m: Nat,
          ok: R.Allowed(xs,ys,id), valid: H.Valid(xs,ys)) ->
  (&zs:List<&2,List<&2,Nat>> ->
    {run(xs,ys,id,r,d,h,e,g,m) == S.Good{S.Pair{S.Word{V.value(xs,ys,id)},D.record(xs,zs)}} : S.Value} &
    {run(xs,zs,id,r,d,h,e,g,m) == S.Good{S.Pair{S.Word{V.value(xs,ys,id)},D.record(xs,zs)}} : S.Value} &
    R.Allowed(xs,zs,id) & H.Valid(xs,zs)):
  compose(xs,ys,id,r,d,h,e,g,m,L.fresh(xs,ys,id,ok,valid))
