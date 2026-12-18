import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeTotal.bend as U
import ./SizeGuarded.bend as G
import ./SizeSafety.bend as Safe
import ./SizeFresh.bend as V
import ./ClassInvariant.bend as H
import ./ClassSound.bend as Y
import ./ClassWarm.bend as Warm
import ./SizeResult.bend as Res
import ./SizeSource.bend as Source
import ./Model.bend as Model
import ./Goose.bend as Goose
import ./Capture.bend as Cap
import ./Requires.bend as Req

# The negative sentinel returns zero without consulting the memo. A
# successful ordinary call leaves the published key with a live code.
def repeat(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +c: D.Class, +neg: Bool,
           sign: {Cmp.is_lt(Z.compare(S.bits64(id),0n)) == neg : Bool},
           post: Warm.Kept(S.bits64(id),neg,c,ys)) ->
  {Model.run(xs,ys,id) == D.value(xs,D.Sized{c,ys}) : S.Value}:
  match neg:
    case True{}:
      +i = S.bits64(id)
      +r = D.select(D.lookup(ys,i),ys,i,Warm.miss(xs,ys,i))
      +v = D.value(xs,D.Sized{c,ys})
      %Equal.sym(S.Value,Model.run(xs,ys,id),D.result(S.Exact{},xs,ys,i),Source.exact(xs,ys,id)) :
        {_ == v : S.Value}
      %Equal.sym(Bool,Cmp.is_lt(Z.compare(i,0n)),True{},sign) :
        {D.value(xs,Bool.pick(D.Reply,_,D.Sized{D.Class0{},ys},
          Bool.pick(D.Reply,Warm.guard(ys,i),r,D.Failed{}))) == v : S.Value}
      %Equal.sym(D.Class,c,D.Class0{},post) :
        {D.value(xs,D.Sized{D.Class0{},ys}) == D.value(xs,D.Sized{_,ys}) : S.Value} {==}
    case False{}:
      (ok,hit) = post
      Res.cached(xs,ys,id,c,sign,ok,hit)

def Output(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat) -> Type:
  (&zs:List<&2,List<&2,Nat>> ->
    {Model.run(xs,ys,id) == S.Good{S.Pair{S.Word{V.value(xs,ys,id)},D.record(xs,zs)}} : S.Value} &
    H.Valid(xs,zs) & Res.Allowed(xs,zs,id) & {Model.run(xs,zs,id) == Model.run(xs,ys,id) : S.Value})

def observe(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +r: D.Reply, +done: {Y.call(xs,ys,S.bits64(id)) == r : D.Reply},
            ok: {A.allowed(xs,ys,S.bits64(id)) == True{} : Bool}, total: U.Good(r),
            proof: H.Correct(xs,V.fresh(xs,ys,S.bits64(id)),r),
            post: Warm.Posted(S.bits64(id),Cmp.is_lt(Z.compare(S.bits64(id),0n)),r)) ->
  Output(xs,ys,id):
  match r:
    case D.Failed{}: match total:
    case D.Sized{+c,+zs}:
      (eq,valid) = proof
      +i = S.bits64(id)
      +neg = Cmp.is_lt(Z.compare(i,0n))
      +op : A.Change = A.Run{G.root(xs,ys),S.Exact{},D.At{i},D.Class0{}}
      +before = Model.run(xs,ys,id)
      +value = D.value(xs,D.Sized{c,zs})
      +same : {before == value : S.Value} =
        %done : {before == D.value(xs,_) : S.Value} Source.exact(xs,ys,id)
      fresh : {before == D.value(xs,D.Sized{V.fresh(xs,ys,i),zs}) : S.Value} =
        %eq : {before == D.value(xs,D.Sized{_,zs}) : S.Value} same
      allowed = Equal.trans(Bool,A.allowed(xs,zs,i),A.allowed(xs,ys,i),True{},
        A.invariant(op,xs,ys,zs,c,i,done),ok)
      ready : Res.Allowed(xs,zs,id) =
        %allowed : {Goose.eval(Req.entry(),Cap.inputs(xs,zs,id),S.Exact{}) == S.bit(_) : S.Value}
          Res.contract(xs,zs,id)
      again = Equal.trans(S.Value,Model.run(xs,zs,id),value,before,
        repeat(xs,zs,id,c,neg,{==},post),Equal.sym(S.Value,before,value,same))
      (zs,fresh,valid,ready,again)

def agreement(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, ok: Res.Allowed(xs,ys,id), valid: H.Valid(xs,ys)) ->
  Output(xs,ys,id):
  +i = S.bits64(id)
  +allowed = Res.checked(xs,ys,id,ok)
  observe(xs,ys,id,Y.call(xs,ys,i),{==},allowed,
    Safe.total(G.root(xs,ys),xs)(ys,D.At{i},D.Class0{},allowed),
    Y.sound(xs,ys,i,allowed,valid),Warm.post(xs,ys,i))
