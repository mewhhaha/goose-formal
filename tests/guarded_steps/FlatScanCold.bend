import Base
import ./Target.bend as T
import ./FlatScanColdSource.bend as B
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SizeReturn.bend as R
import ./SelectedFlow.bend as F
import ./FlatScanCached.bend as A
import ./FlatScanRule.bend as Z
import ./ImageTypeRule.bend as X
import ./TailRule.bend as K
import ./Cursor32.bend as D
import ./Signed.bend as H
import ./SizeGraph.bend as J
import ./SizeClass.bend as Y

# The size guard follows both fields, even though the flat scan
# stops at the first one. Close that graph at any negative i32 link.
def terminal(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+sub: S.Schedule,+rest: S.Schedule,
             sign: {H.compare(i,0n) == LT{} : Cmp}) ->
  {S.layout(S.Visit{sub,rest},J.shape(),xs,ys,S.word(i)) == True{} : Bool}:
  +row = S.row_at(xs,i)
  +a = S.layout(sub,J.shape(),xs,ys,S.word(Y.wide(row,10n)))
  +b = S.layout(rest,J.shape(),xs,ys,S.word(Y.wide(row,6n)))
  +on = Bool.pick(Bool,Y.active(row),a,True{})
  %Equal.sym(Cmp,H.compare(i,0n),LT{},sign) :
    {Bool.pick(Bool,Cmp.is_ge(_),Bool.and(Nat.is_lt(i,S.rows(xs)),Bool.and(on,b)),True{}) == True{} : Bool}
  {==}

def graph(+next: Nat,sign: {H.compare(D.wide(next),0n) == LT{} : Cmp}) ->
  {J.allowed(B.nodes(next),B.rows(2n),0n) == True{} : Bool}:
  +sub = S.schedule(2n,4n)
  terminal(B.nodes(next),B.rows(2n),D.wide(next),sub,S.passes(1n,sub),sign)

def checked(+next: Nat,ok: {J.allowed(B.nodes(next),B.rows(2n),0n) == True{} : Bool}) ->
  {X.value(B.nodes(next),Z.run(K.Checked{},B.nodes(next),B.rows(2n),0n)) ==
   X.value(B.nodes(next),X.Flagged{False{},B.rows(66n)}) : S.Value}:
  +xs = B.nodes(next)
  +ys = B.rows(2n)
  +r = Z.after(K.Checked{},xs,0n,X.classify(xs,ys,0n,S.Exact{}))
  %Equal.sym(Bool,J.allowed(xs,ys,0n),True{},ok) :
    {X.value(xs,K.allow(K.Checked{},_,r)) == X.value(xs,X.Flagged{False{},B.rows(66n)}) : S.Value}
  {==}

def rule(+next: Nat,sign: {H.compare(D.wide(next),0n) == LT{} : Cmp}) ->
  {X.value(B.nodes(next),Z.run(K.Checked{},B.nodes(next),B.rows(2n),0n)) == B.cold(next) : S.Value}:
  checked(next,graph(next,sign))

def lowered(+j: Nat) -> {M.run(B.nodes(j),B.rows(2n),0n) == B.cold(j) : S.Value}:
  {==}

# The checked model and the complete Wasm execution each return this
# source value. The final link j is never read after the break.
def source(+j: Nat,+p: S.Policy,+value: S.Value,ok: {value == B.cold(j) : S.Value}) ->
  {value == G.eval(C.tree(),B.env(j,0n),p) : S.Value}:
  Equal.trans(S.Value,value,B.cold(j),G.eval(C.tree(),B.env(j,0n),p),ok,
    Equal.sym(S.Value,G.eval(C.tree(),B.env(j,0n),p),B.cold(j),B.captured(j,p)))

def rule_agrees(+j: Nat,+p: S.Policy,sign: {H.compare(D.wide(j),0n) == LT{} : Cmp}) ->
  {X.value(B.nodes(j),Z.run(K.Checked{},B.nodes(j),B.rows(2n),0n)) ==
   G.eval(C.tree(),B.env(j,0n),p) : S.Value}:
  source(j,p,X.value(B.nodes(j),Z.run(K.Checked{},B.nodes(j),B.rows(2n),0n)),rule(j,sign))

def model_agrees(+j: Nat) ->
  {M.run(B.nodes(j),B.rows(2n),0n) == G.eval(C.tree(),B.env(j,0n),S.Exact{}) : S.Value}:
  source(j,S.Exact{},M.run(B.nodes(j),B.rows(2n),0n),lowered(j))

def params(+j: Nat) -> W.Locals:
  T.inputs(B.nodes(j),B.rows(2n),0n,64n,512n,768n,800n,1536n)

def table(h: W.Slot) -> W.Slot:
  match h:
    case W.Header{_,x}: x
    case _: W.Unknown{}

def owner(+j: Nat) -> W.Slot:
  W.get(params(j),0n)

def bound(+j: Nat) -> W.Locals:
  W.SetAt{5n,A.header(owner(j)),params(j)}

# Leave the frame body arbitrary until compiled(). At these inputs
# neither the frame nor the image child may be called.
def link(child: W.Code) -> W.Code:
  caller = W.assisted(W.layered(T.code(),[T.target2816()],T.queries(),3n,4n),T.target2816(),child)
  W.budgeted(caller,4n,0n,[])

def first(c: W.Code) -> W.Code:
  match c:
    case W.Block{a,_}: a
    case _: W.End{}

# These cuts select block boundaries in the quote. The path proof
# below also checks every skipped instruction. The eight entering the
# getter must produce init(j) and the four after the miss produce setup(j).
def skip(n: Nat,c: W.Code) -> W.Code:
  match n:
    case 0n: c
    case 1n+i:
      match c:
        case W.Step{_,t}: skip(i,t)
        case _: W.End{}

def cache(c: W.Code) -> W.Code:
  skip(8n,A.last(first(c)))

def arms(c: W.Code) -> W.Code:
  skip(4n,A.last(A.last(cache(c))))

def init(+j: Nat) -> W.Locals:
  W.SetAt{6n,W.Flag{False{}},W.SetAt{11n,W.Long{0n},W.SetAt{5n,owner(j),bound(j)}}}

def read(+j: Nat) -> W.Locals:
  +h = A.header(owner(j))
  +x = table(h)
  W.SetAt{3n,W.Full32{0n},W.SetAt{12n,x,W.SetAt{5n,h,W.SetAt{12n,x,W.SetAt{7n,h,init(j)}}}}}

def setup(+j: Nat) -> W.Locals:
  W.SetAt{3n,W.Flag{False{}},read(j)}

def check_bound(+j: Nat,+m: Nat,+child: W.Code) ->
  {F.path(W.limited(first(first(link(child))),R.start(params(j),B.rows(2n)),m,4n)) ==
   W.Jump{0n,bound(j),R.state(B.rows(2n))} : W.Flow}:
  {==}

def check_read(+j: Nat,+m: Nat,+child: W.Code) ->
  {F.path(W.limited(first(cache(link(child))),R.start(init(j),B.rows(2n)),m,4n)) ==
   W.Jump{0n,read(j),R.state(B.rows(2n))} : W.Flow}:
  {==}

def check_miss(+j: Nat,+m: Nat,+child: W.Code) ->
  {F.path(W.limited(first(A.last(cache(link(child)))),R.start(read(j),B.rows(2n)),m,4n)) ==
   W.Jump{0n,read(j),R.state(B.rows(2n))} : W.Flow}:
  {==}

def end() -> W.Flow:
  W.Run{W.BaseLocals{},W.Push{W.Flag{False{}},W.EmptyStack{}},R.state(B.rows(66n))}

def after(+m: Nat,b: W.Code,z: W.Code,f: W.Flow) -> W.Flow:
  W.limited(z,W.leave(W.limited(b,W.leave(f),m,4n)),m,4n)

def trace(+j: Nat,+m: Nat,+c: W.Code) -> W.Flow:
  after(m,A.last(arms(c)),A.last(c),W.limited(first(arms(c)),R.start(setup(j),B.rows(2n)),m,4n))

# Through cc_size_class, the actual loop, and the final memo write.
def check_scan(+j: Nat,+m: Nat,+child: W.Code) ->
  {R.finish(trace(j,m,link(child))) == end() : W.Flow}:
  {==}

def run(+m: Nat,+body: W.Code,+z: W.Code,ls: W.Locals) -> W.Flow:
  W.limited(z,W.leave(W.limited(body,R.start(ls,B.rows(2n)),m,4n)),m,4n)

# Compose the boundary proof and the remaining code under both exits.
def continue_at(+m: Nat,+a: W.Code,+b: W.Code,+z: W.Code,+ls: W.Locals,+out: W.Locals,
                jump: {F.path(W.limited(a,R.start(ls,B.rows(2n)),m,4n)) ==
                       W.Jump{0n,out,R.state(B.rows(2n))} : W.Flow},
                done: {R.finish(run(m,b,z,out)) == end() : W.Flow}) ->
  {R.finish(run(m,W.Block{a,b},z,ls)) == end() : W.Flow}:
  +x = W.limited(a,R.start(ls,B.rows(2n)),m,4n)
  +y : W.Flow = W.Jump{0n,out,R.state(B.rows(2n))}
  +left = W.limited(b,W.leave(x),m,4n)
  +right = W.limited(b,W.leave(y),m,4n)
  R.use(after(m,b,z,x),after(m,b,z,y),end(),A.keep(m,4n,z,left,right,A.keep(m,4n,b,x,y,jump)),done)

def path(+j: Nat,+m: Nat,+child: W.Code) ->
  {R.finish(W.limited(link(child),R.start(params(j),B.rows(2n)),m,4n)) == end() : W.Flow}:
  +c = link(child)
  +z = A.last(c)
  +a = cache(c)
  +b = A.last(a)
  continue_at(m,first(first(c)),A.last(first(c)),z,params(j),bound(j),check_bound(j,m,child),
    continue_at(m,first(a),A.last(a),z,init(j),read(j),check_read(j,m,child),
      continue_at(m,first(b),A.last(b),z,read(j),read(j),check_miss(j,m,child),check_scan(j,m,child))))

def publish(+j: Nat,+f: W.Flow,ok: {R.finish(f) == end() : W.Flow}) ->
  {W.revision_result(f,5n,B.record(j,2n)) == B.cold(j) : S.Value}:
  %Equal.sym(S.Value,W.revision_result(f,5n,B.record(j,2n)),
    R.observe(R.finish(f),5n,B.record(j,2n)),R.result(f,5n,B.record(j,2n))) :
    {_ == B.cold(j) : S.Value}
  %Equal.sym(W.Flow,R.finish(f),end(),ok) : {R.observe(_,5n,B.record(j,2n)) == B.cold(j) : S.Value}
  {==}

# No unfolding of the frame pair is required to justify this exit.
def linked(+j: Nat,+m: Nat,+query: W.Code,+helper: W.Code) ->
  {W.enter_scan(T.code(),params(j),m,T.target2816(),T.helper(),query,helper,
    T.queries(),B.rows(2n),5n,B.record(j,2n),B.nodes(j)) == B.cold(j) : S.Value}:
  +v = T.target2816()
  +ids = T.queries()
  +child = W.descend_pair(3n,4n,v,T.helper(),W.layered(helper,[v],ids,3n,4n),
    W.layered(query,[v],ids,3n,4n))
  publish(j,W.limited(link(child),R.start(params(j),B.rows(2n)),m,4n),path(j,m,child))

def compiled(+j: Nat,+m: Nat) ->
  {W.enter_scan(T.code(),params(j),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),B.rows(2n),5n,B.record(j,2n),B.nodes(j)) ==
   G.eval(C.tree(),B.env(j,0n),S.Modulo{m}) : S.Value}:
  source(j,S.Modulo{m},W.enter_scan(T.code(),params(j),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),B.rows(2n),5n,B.record(j,2n),B.nodes(j)),linked(j,m,T.callee2816(),T.callee2817()))
