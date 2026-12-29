import Base
import ./FlatScanEntry.bend as E
import ./FlatScanMemo.bend as M
import ./FlatScanMiss.bend as N
import ./ImageTypeRule.bend as X
import ./MemoFlagPublish.bend as P
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailRule.bend as Y
import ./Target.bend as T
import ./Wasm.bend as W

# Keep the child code opaque until the closing application.
# The binding proof supplies the two actual captured bodies here.
type Site is Data:
  Frames{target: W.Immediate,helper: W.Immediate,query: W.Code,other: W.Code,ids: List<&2,W.Immediate>}

def quoted() -> Site:
  Frames{T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries()}

def pair(site: Site,xs: Y.Rows(),ys: Y.Rows()) -> W.Code:
  match site:
    case Frames{target,helper,query,other,ids}: E.pair(xs,ys,target,helper,query,other,ids)

def observe(+r: X.Reply,+xs: Y.Rows(),ys: Y.Rows()) ->
  {R.observe(P.end(r),5n,E.record(xs,ys)) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,zs}: {==}

def publish(+f: W.Flow,+r: X.Reply,+xs: Y.Rows(),+ys: Y.Rows(),ok: {R.finish(f) == P.end(r) : W.Flow}) ->
  {W.revision_result(f,5n,E.record(xs,ys)) == X.value(xs,r) : S.Value}:
  +input = E.record(xs,ys)
  %Equal.sym(S.Value,W.revision_result(f,5n,input),R.observe(R.finish(f),5n,input),R.result(f,5n,input)) :
    {_ == X.value(xs,r) : S.Value}
  %Equal.sym(W.Flow,R.finish(f),P.end(r),ok) : {R.observe(_,5n,input) == X.value(xs,r) : S.Value}
  observe(r,xs,ys)

def header(+a: R.ABI,ys: Y.Rows()) -> R.ABI:
  R.Header{R.addr(a,0n),R.addr(a,1n),R.addr(a,2n),R.addr(a,3n),R.addr(a,4n),ys}

# Keep the caller folded while changing only the spelling of the
# link, the initial local frame and the table stored in the ABI.
def result(+xs: Y.Rows(),+ys: Y.Rows(),+zs: Y.Rows(),+m: Nat,+r: X.Reply,
           +code: W.Code,+linked: W.Code,+entry: W.Flow,+start: W.Flow,
           same: {code == linked : W.Code},initial: {entry == start : W.Flow},rows: {ys == zs : Y.Rows()},
           done: N.End(xs,linked,start,m,r)) ->
  {W.revision_result(W.limited(code,entry,m,1n+S.rows(xs)),5n,E.record(xs,ys)) == X.value(xs,r) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +out = X.value(xs,r)
  %Equal.sym(W.Code,code,linked,same) :
    {W.revision_result(W.limited(_,entry,m,n),5n,E.record(xs,ys)) == out : S.Value}
  %Equal.sym(W.Flow,entry,start,initial) :
    {W.revision_result(W.limited(linked,_,m,n),5n,E.record(xs,ys)) == out : S.Value}
  %Equal.sym(Y.Rows(),ys,zs,rows) :
    {W.revision_result(W.limited(linked,start,m,n),5n,E.record(xs,_)) == out : S.Value}
  publish(W.limited(linked,start,m,n),r,xs,zs,done)

# Give the linked code the same table argument before expanding
# the definition of the caller. The table is stored in the ABI.
def fixed(+xs: Y.Rows(),+ys: Y.Rows(),+child: W.Code) ->
  {E.attach(xs,ys,T.code(),T.target2816(),T.queries(),child) == E.link(xs,ys,child) : W.Code}:
  {==}

def linked(+xs: Y.Rows(),+ys: Y.Rows(),+zs: Y.Rows(),+child: W.Code,same: {ys == zs : Y.Rows()}) ->
  {E.attach(xs,ys,T.code(),T.target2816(),T.queries(),child) == E.link(xs,zs,child) : W.Code}:
  %same : {E.attach(xs,ys,T.code(),T.target2816(),T.queries(),child) == E.link(xs,_,child) : W.Code}
  fixed(xs,ys,child)

def observed(+child: W.Code,+a: R.ABI,+xs: Y.Rows(),+ys: Y.Rows(),+id: Nat,+m: Nat,+r: X.Reply,
             done: N.End(xs,E.link(xs,R.initial(header(a,ys)),child),M.start(header(a,ys),xs,id),m,r)) ->
  {W.revision_result(W.limited(E.attach(xs,ys,T.code(),T.target2816(),T.queries(),child),
    R.start(E.params(a,xs,ys,id),ys),m,1n+S.rows(xs)),5n,E.record(xs,ys)) == X.value(xs,r) : S.Value}:
  +h = header(a,ys)
  +code = E.attach(xs,ys,T.code(),T.target2816(),T.queries(),child)
  +env = R.start(E.params(a,xs,ys,id),ys)
  result(xs,ys,R.initial(h),m,r,code,E.link(xs,R.initial(h),child),env,M.start(h,xs,id),
    linked(xs,ys,R.initial(h),child,{==}),{==},{==},done)
