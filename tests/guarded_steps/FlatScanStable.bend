import Base
import ./FlatScanRule.bend as Z
import ./FlatScanVisit.bend as V
import ./FlatScanWalk.bend as H
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./TailRule.bend as K

# On the part of the list without a reference query, the scan
# preserves its incoming relative flag and the current type rows.
def Stable(ys: K.Rows(),b: Bool,a: Z.Action) -> Type:
  match a:
    case Z.Finished{j,c,ok,zs}: {c == b : Bool} & {zs == ys : K.Rows()}
    case _: Unit

def step(+n: Nat,+mode: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,+r: Z.Route,
         ok: H.Holds(H.allowed(r,H.simple(n,xs,ys,V.next(xs,j)))),
         tail: @go: H.Holds(H.simple(n,xs,ys,V.next(xs,j))) ->
           Stable(ys,b,Z.walk(n,mode,xs,ys,V.next(xs,j),b))) ->
  Stable(ys,b,H.resume(n,mode,xs,ys,j,b,r)):
  match r:
    case Z.Invalid{}: Unit{}
    case Z.EndScan{}: ({==},{==})
    case Z.Stop{}: ({==},{==})
    case Z.Skip{}: tail(ok)
    case Z.Reference{}: Empty.absurd(Stable(ys,b,H.resume(n,mode,xs,ys,j,b,Z.Reference{})),ok)

def walk(+n: Nat,+mode: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool) ->
  @ok: H.Holds(H.simple(n,xs,ys,j)) -> Stable(ys,b,Z.walk(n,mode,xs,ys,j,b)):
  match n:
    case 0n: ok => Unit{}
    case 1n+ +k:
      ok => step(k,mode,xs,ys,j,b,Z.route(xs,ys,j),ok,walk(k,mode,xs,ys,V.next(xs,j),b))

def answer(a: Z.Action) -> X.Reply:
  match a:
    case Z.Finished{j,b,ok,zs}: X.Flagged{Bool.and(ok,b),zs}
    case _: X.Failed{}
