import Base
import ./BINDINGS.bend as N
import ./Bits.bend as Bits
import ./Capture.bend as Capture
import ./CodeSplit.bend as A
import ./Goose.bend as G
import ./GuardIteration.bend as Loop
import ./GuardPublish.bend as Pub
import ./GuardRule.bend as Guard
import ./GuardScanCode.bend as C
import ./GuardScanExecution.bend as Scan
import ./GuardScanOutput.bend as Output
import ./ImageTypeRule.bend as X
import ./PROOF.bend as Source
import ./RunMachine.bend as Run
import ./RunMachineCode.bend as M
import ./RunRule.bend as Rule
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeProbe.bend as K
import ./SizeReturn.bend as R
import ./Target.bend as Target
import ./Wasm.bend as W

# Preserve the original index and load sequence in the final arm.
# The entire linked body, including the other arms, is checked below.
def call(site: W.Code,body: W.Code) -> W.Code:
  match site:
    case W.Call{i,2n,_,W.End{}}: W.Call{i,2n,body,W.End{}}
    case _: W.exhausted()

def whole(body: W.Code) -> W.Code:
  +main = A.body(Target.code())
  +arm = C.arm(A.after(6n,main))
  yes = A.take(40n,arm,call(A.after(40n,arm),body))
  W.Block{A.take(6n,main,W.If32{yes,W.Step{W.False32{},W.End{}},M.tail()}),M.last()}

def linked(+d: Nat,+n: Nat) ->
  {W.embedded(Target.code(),Target.queries(),d,n) == whole(M.whole(C.whole(C.size(d,n)))) : W.Code}:
  %M.linked(d,n) : {W.embedded(Target.code(),Target.queries(),d,n) == whole(_) : W.Code}
  {==}

def budget(+d: Nat,+n: Nat) ->
  {W.allowance(whole(M.whole(C.whole(C.size(d,n))))) == W.scratch() : Nat}:
  M.budget(d,n)

# The nested cc_self_run enters with the two argument locals installed
# by W.enter, in the opposite order to a top-level invocation.
def nested(+body: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
           ok: {R.finish(W.limited(body,R.start(K.params(False{},R.owner(a,xs),
             S.cell(S.row_at(R.initial(a),i),1n),W.BaseLocals{}),R.initial(a)),m,1n+S.rows(xs))) ==
             Pub.end(Guard.run(S.Modulo{m},xs,R.initial(a),S.cell(S.row_at(R.initial(a),i),1n))) : W.Flow}) ->
  {R.finish(M.child(M.whole(body),R.owner(a,xs),i,R.initial(a),m,1n+S.rows(xs))) ==
   Pub.end(Rule.run(S.Modulo{m},xs,R.initial(a),i)) : W.Flow}:
  +ys = R.initial(a)
  +p = R.owner(a,xs)
  +row = S.row_at(ys,i)
  +j = S.cell(row,1n)
  +n : Nat = 1n+S.rows(xs)
  +r = Guard.run(S.Modulo{m},xs,ys,j)
  +out = Pub.end(Rule.run(S.Modulo{m},xs,ys,i))
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +o = Nat.cmp(i,S.rows(ys))
  +kind = Nat.is_ne(S.cell(row,0n),5n)
  +array = Nat.is_ne(S.cell(row,9n),3n)
  +ls = M.read(p,M.read(p,M.read(p,K.params(False{},p,i,W.BaseLocals{}))))
  +f = M.child(body,p,j,ys,m,n)
  +child = R.finish(M.post(W.resume(f,ls),m,n))
  %Equal.sym(W.Flow,child,Pub.end(r),Run.resume(f,ls,m,n,r,ok)) :
    {M.choice(ys,neg,Cmp.is_ge(o),Cmp.is_lt(o),kind,array,_) == out : W.Flow}
  Run.choose(ys,neg,o,kind,array,r)

# The call ends the true arm of an if, so its result passes through
# one more label than a direct tail call. Retain the revised table.
def leave(+f: W.Flow,+ls: W.Locals) ->
  {F.path(W.leave(W.resume(f,ls))) == R.bind(R.finish(f),ls) : W.Flow}:
  match f:
    case W.Fork{True{},yes,no}: leave(yes,ls)
    case W.Fork{False{},yes,no}: leave(no,ls)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def post(f: W.Flow,ls: W.Locals,+m: Nat,+n: Nat) -> W.Flow:
  M.post(W.leave(W.limited(W.End{},W.resume(f,ls),m,n)),m,n)

def resume(+f: W.Flow,+ls: W.Locals,+m: Nat,+n: Nat,+r: X.Reply,
           ok: {R.finish(f) == Pub.end(r) : W.Flow}) ->
  {R.finish(post(f,ls,m,n)) == Pub.end(r) : W.Flow}:
  +g = W.resume(f,ls)
  %Equal.sym(W.Flow,W.limited(W.End{},g,m,n),g,F.end_limit(g,m,W.scratch(),n)) :
    {R.finish(M.post(W.leave(_),m,n)) == Pub.end(r) : W.Flow}
  Run.returned(W.leave(W.resume(f,ls)),ls,m,n,r,
    (%ok : {F.path(W.leave(W.resume(f,ls))) == R.bind(_,ls) : W.Flow}
      leave(f,ls)))

# Each of the four loads has its own bounds check. The preceding
# conditions short-circuit in the emitted order, before the next load.
def choice(+ys: List<&2,List<&2,Nat>>,start: Bool,+ge: Bool,+lt: Bool,
           kind: Bool,length: Bool,plain: Bool,yes: W.Flow) -> W.Flow:
  +no = M.skip(ys)
  send = M.load(ge,lt,yes)
  flags = M.load(ge,lt,Bool.pick(W.Flow,plain,send,no))
  size = M.load(ge,lt,Bool.pick(W.Flow,length,flags,no))
  Bool.pick(W.Flow,start,M.load(ge,lt,Bool.pick(W.Flow,kind,size,no)),no)

def pick(+ys: List<&2,List<&2,Nat>>,start: Bool,inside: Bool,
         kind: Bool,length: Bool,plain: Bool,r: X.Reply) -> X.Reply:
  +no : X.Reply = X.Flagged{False{},ys}
  yes = Bool.pick(X.Reply,kind,Bool.pick(X.Reply,length,Bool.pick(X.Reply,plain,r,no),no),no)
  Bool.pick(X.Reply,start,Bool.pick(X.Reply,inside,yes,X.Failed{}),no)

def choose(+ys: List<&2,List<&2,Nat>>,+start: Bool,+order: Cmp,
           +kind: Bool,+length: Bool,+plain: Bool,+r: X.Reply) ->
  {choice(ys,start,Cmp.is_ge(order),Cmp.is_lt(order),kind,length,plain,Pub.end(r)) ==
   Pub.end(pick(ys,start,Cmp.is_lt(order),kind,length,plain,r)) : W.Flow}:
  match start order kind length plain:
    case False{} _ _ _ _: {==}
    case True{} EQ{} _ _ _: {==}
    case True{} GT{} _ _ _: {==}
    case True{} LT{} False{} _ _: {==}
    case True{} LT{} True{} False{} _: {==}
    case True{} LT{} True{} True{} False{}: {==}
    case True{} LT{} True{} True{} True{}: {==}

def execute(+body: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            ok: {R.finish(M.child(body,R.owner(a,xs),S.cell(S.row_at(R.initial(a),i),1n),R.initial(a),m,1n+S.rows(xs))) ==
              Pub.end(Rule.run(S.Modulo{m},xs,R.initial(a),S.cell(S.row_at(R.initial(a),i),1n))) : W.Flow}) ->
  {R.finish(W.limited(whole(body),R.start(M.params(R.owner(a,xs),i),R.initial(a)),m,1n+S.rows(xs))) ==
   Pub.end(N.run(S.Modulo{m},xs,R.initial(a),i)) : W.Flow}:
  +ys = R.initial(a)
  +p = R.owner(a,xs)
  +row = S.row_at(ys,i)
  +j = S.cell(row,1n)
  +n : Nat = 1n+S.rows(xs)
  +r = Rule.run(S.Modulo{m},xs,ys,j)
  +out = Pub.end(N.run(S.Modulo{m},xs,ys,i))
  +start = Cmp.is_ge(Z.compare(i,0n))
  +o = Nat.cmp(i,S.rows(ys))
  +kind = Nat.is_eq(S.cell(row,0n),7n)
  +length = Cmp.is_lt(Z.compare(S.cell(row,11n),0n))
  +plain = Nat.is_eq(Bits.masked(64n,S.cell(row,5n),2n),0n)
  +ls = M.read(p,M.ready(p,i))
  +f = M.child(body,p,j,ys,m,n)
  +child = R.finish(post(f,ls,m,n))
  %Equal.sym(W.Flow,child,Pub.end(r),resume(f,ls,m,n,r,ok)) :
    {choice(ys,start,Cmp.is_ge(o),Cmp.is_lt(o),kind,length,plain,_) == out : W.Flow}
  choose(ys,start,o,kind,length,plain,r)

# The first element key selects the row for cc_self_run. Its element
# starts the guarded size query and scan.
def project(+raw: W.Code,+ls: W.Locals,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            same: {raw == Target.code() : W.Code},args: {ls == M.params(R.owner(a,xs),i) : W.Locals}) ->
  {W.walk_framed(W.embedded(raw,Target.queries(),1n+S.rows(R.initial(a)),1n+S.rows(xs)),
    ls,m,R.initial(a),5n,S.put(4n,S.table(xs),S.put(5n,S.table(R.initial(a)),S.blank())),xs) ==
   N.result(S.Modulo{m},xs,R.initial(a),i) : S.Value}:
  +ys = R.initial(a)
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +r = N.run(S.Modulo{m},xs,ys,i)
  +j = S.cell(S.row_at(ys,i),1n)
  +k = S.cell(S.row_at(ys,j),1n)
  +body = C.whole(C.size(d,n))
  %Equal.sym(W.Code,raw,Target.code(),same) :
    {W.walk_framed(W.embedded(_,Target.queries(),d,n),ls,m,ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == N.result(S.Modulo{m},xs,ys,i) : S.Value}
  Output.active(W.embedded(Target.code(),Target.queries(),d,n),whole(M.whole(body)),ls,
    M.params(R.owner(a,xs),i),m,xs,ys,r,linked(d,n),args,budget(d,n),
    execute(M.whole(body),a,xs,i,m,nested(body,a,xs,j,m,
      Scan.execute(a,xs,k,m,False{},W.BaseLocals{},Loop.loop(a,xs,k,m)))))

# Compare the input frame before unfolding the linked code and schedule.
def at(+raw: W.Code,+ls: W.Locals,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
       same: {raw == Target.code() : W.Code},rows: {ys == R.initial(a) : List<&2,List<&2,Nat>>},
       args: {ls == M.params(R.owner(a,xs),i) : W.Locals}) ->
  {W.walk_framed(W.embedded(raw,Target.queries(),1n+S.rows(ys),1n+S.rows(xs)),ls,m,ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == N.result(S.Modulo{m},xs,ys,i) : S.Value}:
  %Equal.sym(List<&2,List<&2,Nat>>,ys,R.initial(a),rows) :
    {W.walk_framed(W.embedded(raw,Target.queries(),1n+S.rows(_),1n+S.rows(xs)),ls,m,_,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(_),S.blank())),xs) == N.result(S.Modulo{m},xs,_,i) : S.Value}
  project(raw,ls,a,xs,i,m,same,args)

def program(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.walk_framed(W.embedded(Target.code(),Target.queries(),1n+S.rows(ys),1n+S.rows(xs)),
    Target.inputs(xs,ys,i,r,d,h,e,g),m,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   N.result(S.Modulo{m},xs,ys,S.bits64(i)) : S.Value}:
  +a : R.ABI = R.Header{r,d,h,e,g,ys}
  at(Target.code(),Target.inputs(xs,ys,i,r,d,h,e,g),a,xs,ys,S.bits64(i),m,{==},{==},{==})

def Target.execution(xs,ys,i,r,d,h,e,g,m):
  +xs = xs
  +ys = ys
  +i = i
  +r = r
  +d = d
  +h = h
  +e = e
  +g = g
  +m = m
  +reply = N.result(S.Modulo{m},xs,ys,S.bits64(i))
  +actual = G.eval(Capture.tree(),Capture.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,W.walk_framed(W.embedded(Target.code(),Target.queries(),1n+S.rows(ys),1n+S.rows(xs)),
    Target.inputs(xs,ys,i,r,d,h,e,g),m,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    reply,actual,program(xs,ys,i,r,d,h,e,g,m),Equal.sym(S.Value,actual,reply,Source.source(S.Modulo{m},xs,ys,i)))
