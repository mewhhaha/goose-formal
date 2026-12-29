import Base
import ./Target.bend as T
import ./FlatScanCalls.bend as C
import ./FlatScanClosed.bend as J
import ./FlatScanEntry.bend as E
import ./FlatScanMissEnd.bend as H
import ./FlatScanQuery.bend as Q
import ./FlatScanRawBodies.bend as B
import ./FlatScanRawKit.bend as Y
import ./CodeSplit.bend as A
import ./FlatScanOuter.bend as O
import ./FlatScanReach.bend as G
import ./FlatScanRule.bend as Z
import ./FlatScanTraverse.bend as P
import ./FlatScanWrapped.bend as V
import ./FrameLinked.bend as F
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

# The linked frame proof establishes this interface for every
# reached cursor. The final kernel application supplies it directly.
def Attached(+a: R.ABI,+xs: K.Rows(),child: W.Code) -> Data:
  +ys = R.initial(a)
  +d : Nat = 1n+S.rows(ys)
  +v = S.rows(xs)
  {B.bodies(xs,ys,child) == Y.installed(d,v,F.kit(d,v)) : C.Code}

def Supplied() -> Type:
  @+a: R.ABI -> @+xs: K.Rows() -> @+i: Nat -> @+m: Nat ->
  @+ys: K.Rows() -> @+j: Nat -> @+b: Bool -> @+child: W.Code ->
  @linked: Attached(a,xs,child) -> @size: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
    G.Pending(1n+S.rows(xs),A.after(4n,O.ops(xs,R.initial(a),T.code(),T.target2816(),T.queries(),child)),
              V.mode(m),R.owner(a,xs),xs,i,m,1n+S.rows(xs),ys,j,b)

# A successful class-one size query preserves the row count. The
# field scan starts at the declaration in the returned rows.
def fields(supply: Supplied(),+a: R.ABI,+xs: K.Rows(),+i: Nat,+m: Nat,+child: W.Code,+linked: Attached(a,xs,child)) ->
  J.Fields(a,xs,i,m,child):
  +zs => valid => miss => eight => size => actual =>
    supply(a,xs,i,m,zs,P.first(xs,zs,i),False{},child,linked,
      Q.length(xs,R.initial(a),zs,i,m,D.Class1{},size))

# Change only the initial row projection while both the link and
# the ABI remain variables. This keeps the recursive code folded.
def paired(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+child: W.Code,
           same: {ys == R.initial(a) : K.Rows()},
           proof: {B.bodies(xs,ys,child) ==
             Y.installed(1n+S.rows(ys),S.rows(xs),F.kit(1n+S.rows(ys),S.rows(xs))) : C.Code}) ->
  Attached(a,xs,child):
  %same : {B.bodies(xs,_,child) == Y.installed(1n+S.rows(_),S.rows(xs),
    F.kit(1n+S.rows(_),S.rows(xs))) : C.Code}
  proof

def Installation(+site: H.Site) -> Type:
  @+xs: K.Rows() -> @+ys: K.Rows() ->
  {B.bodies(xs,ys,H.pair(site,xs,ys)) ==
   Y.installed(1n+S.rows(ys),S.rows(xs),F.kit(1n+S.rows(ys),S.rows(xs))) : C.Code}

def attached(+site: H.Site,install: Installation(site),+a: R.ABI,+xs: K.Rows(),+ys: K.Rows()) ->
  Attached(H.header(a,ys),xs,H.pair(site,xs,ys)):
  paired(H.header(a,ys),xs,ys,H.pair(site,xs,ys),
    {==},install(xs,ys))

def Closure(+site: H.Site) -> Type:
  @+a: R.ABI -> @+xs: K.Rows() -> @+ys: K.Rows() -> @+id: Nat -> @+m: Nat ->
  @ready: J.Fields(H.header(a,ys),xs,S.bits64(id),m,
    H.pair(site,xs,ys)) ->
  {W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,E.record(xs,ys),xs) == X.value(xs,Z.run(V.mode(m),xs,ys,S.bits64(id))) : S.Value}

def executed(+site: H.Site,close: Closure(site),install: Installation(site),supply: Supplied(),
             +a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat) ->
  {W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,E.record(xs,ys),xs) == X.value(xs,Z.run(V.mode(m),xs,ys,S.bits64(id))) : S.Value}:
  close(a,xs,ys,id,m,fields(supply,H.header(a,ys),xs,S.bits64(id),m,
    H.pair(site,xs,ys),attached(site,install,a,xs,ys)))
