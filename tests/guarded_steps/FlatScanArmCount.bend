import Base
import ./FlatScanArmTrace.bend as T
import ./FlatScanRule.bend as Z
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as K

# Both completed scans and resumptions keep the input row count.
def Kept(n: Nat,r: Z.Action) -> Data:
  match r:
    case Z.Fault{}: Unit
    case Z.Finished{j,b,ok,zs}: {S.rows(zs) == n : Nat}
    case Z.More{j,b,zs}: {S.rows(zs) == n : Nat}

def compared(+n: Nat,+j: Nat,+b: Bool,+zs: K.Rows(),+inside: Bool,+equal: Bool,
             length: {S.rows(zs) == n : Nat}) ->
  Kept(n,Bool.pick(Z.Action,inside,
    Bool.pick(Z.Action,equal,Z.More{j,True{},zs},Z.Finished{j,b,False{},zs}),Z.Fault{})):
  match inside equal:
    case False{} _: Unit{}
    case True{} True{}: length
    case True{} False{}: length

def decided(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+j: Nat,+b: Bool,+r: Z.Calls,
            trace: T.Trace(m,xs,ys,k,r)) ->
  Kept(S.rows(ys),Z.decide(k,j,b,r)):
  match r:
    case Z.Failed{}: Unit{}
    case Z.Image{a}:
      (_,count) = trace
      count
    case Z.Unfixed{a,u}:
      (_,_,_,count) = trace
      count
    case Z.Region{a,u,w,c}:
      (_,_,_,_,_,count,_) = trace
      count
    case Z.Frame{a,u,c,+w,+d}:
      (_,_,_,_,_,_,_,count) = trace
      +i = Z.element(d,k)
      compared(S.rows(ys),j,b,d,Nat.is_lt(i,S.rows(d)),Nat.is_eq(w,S.cell(S.row_at(d,i),7n)),count)

def select(+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,+route: Z.Route) ->
  Kept(S.rows(ys),Z.select(m,xs,ys,j,b,route)):
  match route:
    case Z.Invalid{}: Unit{}
    case Z.EndScan{}: {==}
    case Z.Stop{}: {==}
    case Z.Skip{}: {==}
    case Z.Reference{}:
      +row = Z.row(xs,j)
      +k = D.wide(row,10n)
      decided(m,xs,ys,k,S.cell(row,6n),b,Z.calls(m,xs,ys,k),T.calls(m,xs,ys,k))

def All(n: Nat,m: K.Mode,xs: K.Rows()) -> Type:
  @+ys: K.Rows() -> @+j: Nat -> @+b: Bool -> Kept(S.rows(ys),Z.walk(n,m,xs,ys,j,b))

def resume(+n: Nat,+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+a: Z.Action,
           count: Kept(S.rows(ys),a),more: All(n,m,xs)) ->
  Kept(S.rows(ys),Z.resume(a,+zs => +j => +b => Z.walk(n,m,xs,zs,j,b))):
  match a:
    case Z.Fault{}: Unit{}
    case Z.Finished{j,b,ok,zs}: count
    case Z.More{+j,+b,+zs}:
      %count : Kept(_,Z.walk(n,m,xs,zs,j,b))
      more(zs,j,b)

def walk(+n: Nat,+m: K.Mode,+xs: K.Rows()) -> All(n,m,xs):
  match n:
    case 0n: +ys => +j => +b => Unit{}
    case 1n++k: +ys => +j => +b =>
      resume(k,m,xs,ys,Z.step(m,xs,ys,j,b),select(m,xs,ys,j,b,Z.route(xs,ys,j)),walk(k,m,xs))

def finished(+n: Nat,+m: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,
             +next: Nat,+relative: Bool,+ok: Bool,+zs: K.Rows(),
             answer: {Z.walk(n,m,xs,ys,j,b) == Z.Finished{next,relative,ok,zs} : Z.Action}) ->
  {S.rows(zs) == S.rows(ys) : Nat}:
  %answer : Kept(S.rows(ys),_)
  walk(n,m,xs)(ys,j,b)
