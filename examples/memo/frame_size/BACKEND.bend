import Base
import ./Capture.bend as C
import ./FrameCache.bend as F
import ./FrameCold.bend as Cold
import ./FrameExecution.bend as A
import ./FrameInvariant.bend as Inv
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./LAWS.bend as Laws
import ./Model.bend as M
import ./PROOF.bend as P
import ./Refine.bend as R
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as U
import ./Target.bend as Target
import ./Wasm.bend as W

def Target.execution(xs,ys,i,r,l,h,e,g,m):
  A.execution(xs,ys,i,r,l,h,e,g,m)

# Use the actual pair of Wasm bodies and the same two table headers for
# each call. The receiver contents come from the corresponding source run.
# Keep W.pair_query explicit, so matching Target.execution need not
# reduce the interpreter on an entire loop body to unfold a wrapper.
def compiled(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,
             +value: S.Atom,ok: {M.run(xs,ys,id) == S.Good{value} : S.Value}) ->
  {W.pair_query(Target.code(),Target.inputs(xs,ys,id,r,l,h,e,g),m,
     Target.recursion(),Target.helper(),Target.callee2817(),Target.queries(),ys,5n,
     S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   S.Good{value} : S.Value}:
  %Equal.sym(S.Value,W.pair_query(Target.code(),Target.inputs(xs,ys,id,r,l,h,e,g),m,
                       Target.recursion(),Target.helper(),Target.callee2817(),Target.queries(),ys,5n,
                       S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}),
    Target.execution(xs,ys,id,r,l,h,e,g,m)) : {_ == S.Good{value} : S.Value}
  R.returned(C.tree(),C.inputs(xs,ys,id),m,value,
    %P.translation(xs,ys,id) : {_ == S.Good{value} : S.Value}
    ok)

# A certified hit leaves the receiver alone, while the recomputation may
# repopulate many rows. Only the returned frame needs to be identical.
def compare(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,
            proof: P.Agrees(xs,ys,id)) ->
  (&zs:U.Rows() ->
    {W.pair_query(Target.code(),Target.inputs(xs,ys,id,r,l,h,e,g),m,
       Target.recursion(),Target.helper(),Target.callee2817(),Target.queries(),ys,5n,
       S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
     S.Good{S.Pair{S.Word{F.cached(ys,S.bits64(id))},D.record(xs,ys)}} : S.Value} &
    {W.pair_query(Target.code(),Target.inputs(xs,Cold.table(ys),id,r,l,h,e,g),m,
       Target.recursion(),Target.helper(),Target.callee2817(),Target.queries(),Cold.table(ys),5n,
       S.put(4n,S.table(xs),S.put(5n,S.table(Cold.table(ys)),S.blank())),xs) ==
     S.Good{S.Pair{S.Word{F.cached(ys,S.bits64(id))},D.record(xs,zs)}} : S.Value}):
  (+zs,warm,cold) = proof
  +value : S.Atom = S.Word{F.cached(ys,S.bits64(id))}
  (zs,compiled(xs,ys,id,r,l,h,e,g,m,S.Pair{value,D.record(xs,ys)},warm),
      compiled(xs,Cold.table(ys),id,r,l,h,e,g,m,S.Pair{value,D.record(xs,zs)},cold))

def fresh_valid(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,
                inside: {X.outside(S.bits64(id),ys) == False{} : Bool},
                narrow: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
                hit: {F.hit(ys,S.bits64(id)) == True{} : Bool},valid: Inv.Valid(xs,ys)) ->
  (&zs:U.Rows() ->
    {W.pair_query(Target.code(),Target.inputs(xs,ys,id,r,l,h,e,g),m,
       Target.recursion(),Target.helper(),Target.callee2817(),Target.queries(),ys,5n,
       S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
     S.Good{S.Pair{S.Word{F.cached(ys,S.bits64(id))},D.record(xs,ys)}} : S.Value} &
    {W.pair_query(Target.code(),Target.inputs(xs,Cold.table(ys),id,r,l,h,e,g),m,
       Target.recursion(),Target.helper(),Target.callee2817(),Target.queries(),Cold.table(ys),5n,
       S.put(4n,S.table(xs),S.put(5n,S.table(Cold.table(ys)),S.blank())),xs) ==
     S.Good{S.Pair{S.Word{F.cached(ys,S.bits64(id))},D.record(xs,zs)}} : S.Value}):
  compare(xs,ys,id,r,l,h,e,g,m,Laws.fresh_valid(xs,ys,id,inside,narrow,hit,valid))

# A cold start supplies the certificate. Query the actual output, then
# recompute with all its memo entries cleared, including those of children.
def repeat(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,
           proof: P.Published(xs,ys,id)) ->
  (&w:Nat -> (&zs:U.Rows() ->
    {W.pair_query(Target.code(),Target.inputs(xs,Cold.table(ys),id,r,l,h,e,g),m,
       Target.recursion(),Target.helper(),Target.callee2817(),Target.queries(),Cold.table(ys),5n,
       S.put(4n,S.table(xs),S.put(5n,S.table(Cold.table(ys)),S.blank())),xs) ==
     S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value} &
    {W.pair_query(Target.code(),Target.inputs(xs,zs,id,r,l,h,e,g),m,
       Target.recursion(),Target.helper(),Target.callee2817(),Target.queries(),zs,5n,
       S.put(4n,S.table(xs),S.put(5n,S.table(zs),S.blank())),xs) ==
     S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value} &
    {W.pair_query(Target.code(),Target.inputs(xs,Cold.table(zs),id,r,l,h,e,g),m,
       Target.recursion(),Target.helper(),Target.callee2817(),Target.queries(),Cold.table(zs),5n,
       S.put(4n,S.table(xs),S.put(5n,S.table(Cold.table(zs)),S.blank())),xs) ==
     S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value})):
  (+w,+zs,first,_,_,_,warm,cold) = proof
  +value : S.Atom = S.Pair{S.Word{w},D.record(xs,zs)}
  (w,zs,compiled(xs,Cold.table(ys),id,r,l,h,e,g,m,value,first),
        compiled(xs,zs,id,r,l,h,e,g,m,value,warm),
        compiled(xs,Cold.table(zs),id,r,l,h,e,g,m,value,cold))

def fresh_published(+xs: U.Rows(),+ys: U.Rows(),+id: Nat,+r: Nat,+l: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat,
                    inside: {X.outside(S.bits64(id),ys) == False{} : Bool},
                    narrow: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
                    ok: {G.eval(Q.entry(),C.inputs(xs,Cold.table(ys),id),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  (&w:Nat -> (&zs:U.Rows() ->
    {W.pair_query(Target.code(),Target.inputs(xs,Cold.table(ys),id,r,l,h,e,g),m,
       Target.recursion(),Target.helper(),Target.callee2817(),Target.queries(),Cold.table(ys),5n,
       S.put(4n,S.table(xs),S.put(5n,S.table(Cold.table(ys)),S.blank())),xs) ==
     S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value} &
    {W.pair_query(Target.code(),Target.inputs(xs,zs,id,r,l,h,e,g),m,
       Target.recursion(),Target.helper(),Target.callee2817(),Target.queries(),zs,5n,
       S.put(4n,S.table(xs),S.put(5n,S.table(zs),S.blank())),xs) ==
     S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value} &
    {W.pair_query(Target.code(),Target.inputs(xs,Cold.table(zs),id,r,l,h,e,g),m,
       Target.recursion(),Target.helper(),Target.callee2817(),Target.queries(),Cold.table(zs),5n,
       S.put(4n,S.table(xs),S.put(5n,S.table(Cold.table(zs)),S.blank())),xs) ==
     S.Good{S.Pair{S.Word{w},D.record(xs,zs)}} : S.Value})):
  repeat(xs,ys,id,r,l,h,e,g,m,Laws.fresh_published(xs,ys,id,inside,narrow,ok))
