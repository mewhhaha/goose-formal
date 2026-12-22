import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./PrefixFlow.bend as V
import ./PrefixLeft.bend as L
import ./PrefixRight.bend as H
import ./PrefixCode.bend as C
import ./Signed.bend as Z

def needed(sign: Cmp,order: Cmp,skip: Bool,calls: Type) -> Type:
  match sign:
    case LT{}: Unit
    case _:
      match order:
        case LT{}:
          match skip:
            case True{}: Unit
            case False{}: calls
        case _: Unit

def outcome(sign: Cmp,order: Cmp,skip: Bool,stop: W.Flow,next: W.Flow,hit: W.Flow) -> W.Flow:
  match sign:
    case LT{}: stop
    case _:
      match order:
        case LT{}: Bool.pick(W.Flow,skip,next,hit)
        case _: W.Trap{}

def select(+sign: Cmp,+order: Cmp,+skip: Bool,+stop: W.Flow,+next: W.Flow,+f: W.Flow,+out: W.Flow,
           calls: Type,ok: needed(sign,order,skip,calls),run: @valid: calls -> {f == out : W.Flow}) ->
  {Bool.pick(W.Flow,Cmp.is_lt(sign),stop,Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},
    Bool.pick(W.Flow,Cmp.is_lt(order),Bool.pick(W.Flow,skip,next,f),W.Trap{}))) ==
   outcome(sign,order,skip,stop,next,out) : W.Flow}:
  match sign order skip:
    case LT{} _ _: {==}
    case EQ{} LT{} True{}: {==}
    case EQ{} LT{} False{}: run(ok)
    case GT{} LT{} True{}: {==}
    case GT{} LT{} False{}: run(ok)
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}

def Calls(y: W.Code,z: W.Code,+p: W.Slot,+k: Nat,+base: W.Locals,+m: Nat,+r: D.Reply,+h: X.Reply,u: X.Reply) -> Type:
  L.NeedsImage(y,p,k,base,m,r,h) & H.NeedsPrefix(z,p,k,base,m,L.first(r,h),u)

def skip(xs: List<&2,List<&2,Nat>>,j: Nat) -> Bool:
  Bool.not(D.active(S.row_at(xs,S.link(True{},j))))

def Checks(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+j: Nat,ls: W.Locals,
           y: W.Code,z: W.Code,m: Nat,r: D.Reply,h: X.Reply,u: X.Reply) -> Type:
  +p = R.owner(a,xs)
  needed(Z.compare32(j,0n),Nat.cmp(S.link(True{},j),S.rows(xs)),skip(xs,j),
    Calls(y,z,p,V.key(xs,j),V.ready(p,j,ls),m,r,h,u))

def expected(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,
             r: D.Reply,h: X.Reply,u: X.Reply) -> W.Flow:
  +p = R.owner(a,xs)
  +base = V.ready(p,j,ls)
  outcome(Z.compare32(j,0n),Nat.cmp(S.link(True{},j),S.rows(xs)),skip(xs,j),
    W.Jump{1n,ls,R.state(ys)},V.advance(xs,j,base,ys),H.exit(xs,j,base,H.either(L.first(r,h),u)))

def active(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,
           +x: W.Code,+y: W.Code,+z: W.Code,+m: Nat,+r: D.Reply,+h: X.Reply,+u: X.Reply,
           +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
           +alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},
           size: {R.finish(V.invoke(x,R.owner(a,xs),V.key(xs,j),V.ready(R.owner(a,xs),j,ls),ys,m)) == R.end(r) : W.Flow},
           valid: Calls(y,z,R.owner(a,xs),V.key(xs,j),V.ready(R.owner(a,xs),j,ls),m,r,h,u)) ->
  {F.path(V.rest(z,W.exec(C.left(x,y),R.start(V.ready(R.owner(a,xs),j,ls),ys),m),m)) ==
    H.exit(xs,j,V.ready(R.owner(a,xs),j,ls),H.either(L.first(r,h),u)) : W.Flow}:
  (image,prefix) = valid
  +f = W.exec(C.left(x,y),R.start(V.ready(R.owner(a,xs),j,ls),ys),m)
  H.execute(a,xs,j,ls,f,z,m,L.first(r,h),u,L.execute(a,xs,ys,j,ls,x,y,m,r,h,size,owner,image),owner,alias,prefix)

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,
            +x: W.Code,+y: W.Code,+z: W.Code,+m: Nat,+r: D.Reply,+h: X.Reply,+u: X.Reply,
            +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
            cursor: {W.get(ls,5n) == W.Full32{j} : W.Slot},
            +alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},
            size: {R.finish(V.invoke(x,R.owner(a,xs),V.key(xs,j),V.ready(R.owner(a,xs),j,ls),ys,m)) == R.end(r) : W.Flow},
            calls: Checks(a,xs,j,ls,y,z,m,r,h,u)) ->
  {F.path(W.exec(C.one(x,y,z),R.start(ls,ys),m)) ==
    expected(a,xs,ys,j,ls,r,h,u) : W.Flow}:
  +p = R.owner(a,xs)
  +base = V.ready(p,j,ls)
  +k = V.key(xs,j)
  +f = W.exec(C.left(x,y),R.start(base,ys),m)
  +g = F.path(V.rest(z,f,m))
  +end = H.exit(xs,j,base,H.either(L.first(r,h),u))
  +b = ls
  +lhs = F.path(W.exec(C.one(x,y,z),R.start(b,ys),m))
  +rhs = expected(a,xs,ys,j,ls,r,h,u)
  Equal.trans(W.Flow,lhs,V.enter(a,xs,ys,j,ls,x,y,z,m),rhs,V.actual(a,xs,ys,j,ls,x,y,z,m,owner,cursor),
    select(Z.compare32(j,0n),Nat.cmp(S.link(True{},j),S.rows(xs)),skip(xs,j),W.Jump{1n,b,R.state(ys)},
      V.advance(xs,j,base,ys),g,end,Calls(y,z,p,k,base,m,r,h,u),calls,
      valid => active(a,xs,ys,j,ls,x,y,z,m,r,h,u,owner,alias,size,valid)))
