import Base
import ./SizeGraph.bend as L
import ./Token.bend as V
import ./CodeSplit.bend as A
import ./StageFrame.bend as F
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Requires.bend as Q
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W
import ./SizeClass.bend as D
import ./SizeLoad.bend as U
import ./SizeReturn.bend as O
import ./SelectedFlow.bend as P
import ./LayoutSchedule.bend as J
import ./MemoRows.bend as H
import ./GuardScanCode.bend as B
import ./GuardIteration.bend as I
import ./GuardScanExecution.bend as E
import ./GuardRule.bend as R
import ./RunRule.bend as Run
import ./ImageTypeRule.bend as X
import ./GuardPublish.bend as Pub
import ./SizeProbe.bend as Probe
import ./SizeCode.bend as Z
import ./ImageCode.bend as Img
import ./ImageTypeCode.bend as Ty
import ./ImageTypeProbe.bend as Look
import ./CodeJoin.bend as Join
import ./Signed.bend as Sign
import ./Bits.bend as Bits

def machine(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  W.walk_framed(W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs)),
    T.inputs(xs,ys,i,1n,4n,2n,5n,3n),0n,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs)

# These witnesses exercise the extracted model, captured syntax, and
# every call precondition on the selected path. Compare the receiver too.
def witness(+ys: List<&2,List<&2,Nat>>,+i: Nat,+answer: Nat,+zs: List<&2,List<&2,Nat>>) -> Type:
  +out : S.Value = S.Good{S.Pair{S.Word{answer},D.record([],zs)}}
  {G.eval(Q.entry(),C.inputs([],ys,i),S.Exact{}) == S.bit(True{}) : S.Value} &
  {M.run([],ys,i) == out : S.Value} &
  {G.eval(C.tree(),C.inputs([],ys,i),S.Exact{}) == out : S.Value} &
  {G.eval(K.enforce(C.tree(),Q.rules()),C.inputs([],ys,i),S.Exact{}) == out : S.Value}

def miss() -> witness([],0n,0n,[]) &
  {machine([],[],0n) == S.Good{S.Pair{S.Word{0n},D.record([],[])}} : S.Value}:
  (({==},{==},{==},{==}),{==})

def array(mode: Nat,element: Nat) -> List<&2,Nat>:
  [5n,element,0n,0n,0n,0n,0n,0n,0n,mode]

def grow() -> witness([[3n],array(3n,0n)],1n,1n,[S.set_cell([3n],25n,17n),array(3n,0n)]):
  ({==},{==},{==},{==})

def shrink() -> witness([[3n],array(4n,0n)],1n,1n,[S.set_cell([3n],25n,1n),array(4n,0n)]):
  ({==},{==},{==},{==})

def hot() -> List<&2,Nat>:
  S.set_cell([3n],25n,32n)

def cached() -> witness([hot(),array(3n,0n)],1n,0n,[hot(),array(3n,0n)]):
  ({==},{==},{==},{==})

# A stored integer at key 0. Tag 0 identifies this row. Flags 18
# encode false for self-image (01 at shift 4) and class 1 (10 at shift 0).
def stored(flags: Nat) -> List<&2,Nat>:
  S.set_cell(S.set_cell([3n],10n,1n),25n,flags)

def stored_rows(flags: Nat) -> List<&2,List<&2,Nat>>:
  [stored(flags),array(3n,0n)]

# The stored integer's own size rule agrees with its memo.
def stored_size() ->
  {D.choose([],stored(18n)) == D.Direct{D.Class1{}} : D.Decision} &
  {D.lookup(stored_rows(18n),0n) == Some{D.Class1{}} : Maybe<&2,D.Class>}:
  ({==},{==})

# Check both replies on the same input, including the returned rows.
def stored_replies() ->
  {Run.run(S.Exact{},[],stored_rows(18n),1n) == X.Flagged{False{},stored_rows(18n)} : X.Reply} &
  {D.result(S.Exact{},[],stored_rows(18n),0n) ==
   D.value([],D.Sized{D.Class1{},stored_rows(18n)}) : S.Value}:
  ({==},{==})

def stored_calls() ->
  {M.callee1(S.Good{D.record([],stored_rows(18n))},S.word(1n)) ==
   X.value([],X.Flagged{False{},stored_rows(18n)}) : S.Value} &
  {M.callee2(S.Good{D.record([],stored_rows(18n))},S.word(0n)) ==
   D.value([],D.Sized{D.Class1{},stored_rows(18n)}) : S.Value}:
  ({==},{==})

# False self and a nonzero size give zero, with both input rows intact.
def stage_class_one() -> witness(stored_rows(18n),1n,0n,stored_rows(18n)):
  ({==},{==},{==},{==})

# A tagged fixed array has size and self replies, but no image reply.
# The miss adds the false image code (bit 2) to row 1, preserving row 0.
def fixed_rows(flags: Nat) -> List<&2,List<&2,Nat>>:
  [[3n],S.set_cell(S.set_cell(array(0n,0n),24n,1n),25n,flags)]

def fixed_lookup() ->
  {X.lookup(fixed_rows(17n),1n) == None{} : Maybe<&2,D.Class>} &
  {X.lookup(fixed_rows(21n),1n) == Some{D.Class0{}} : Maybe<&2,D.Class>}:
  ({==},{==})

def fixed_reply(+flags: Nat) -> Type:
  +reply : X.Reply = X.Flagged{False{},fixed_rows(21n)}
  {X.run(S.Exact{},[],fixed_rows(flags),1n) == reply : X.Reply} &
  {M.callee3(S.Good{D.record([],fixed_rows(flags))},S.word(1n)) == X.value([],reply) : S.Value}

def fixed_calls() -> fixed_reply(17n) & fixed_reply(21n):
  (({==},{==}),({==},{==}))

def fixed_miss() -> witness(fixed_rows(17n),1n,0n,fixed_rows(21n)):
  ({==},{==},{==},{==})

# Query the table returned by fixed_miss. A false hit keeps both rows.
def fixed_hit() -> witness(fixed_rows(21n),1n,0n,fixed_rows(21n)):
  ({==},{==},{==},{==})

def image() -> witness([array(1n,0n)],0n,2n,[S.set_cell(array(1n,0n),25n,8n)]):
  ({==},{==},{==},{==})

# cc_self_run permits a missing element, but it returns false and the
# caller must still establish ranked layout at the key passed to size.
def missing() -> {G.eval(Q.entry(),C.inputs([],[array(3n,1n)],0n),S.Exact{}) == S.bit(False{}) : S.Value}:
  {==}

# Isolate the with-key obligation from the grow arm and the actual
# cc_size_class call check, which uses its own Program and key slots.
def selection(e: G.Expr) -> G.Expr:
  match e:
    case G.Binary{S.Or{},_,G.If{_,G.Binary{S.And{},_,test},_}}: test
    case _: G.Abort{}

def size_gate(rules: K.Rules) -> G.Expr:
  match rules:
    case K.CheckCall{2n,_,K.CheckCall{3n,_,K.CheckCall{4n,_,K.CheckCall{5n,test,_}}}}: test
    case _: G.Abort{}

def predicate(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{1n,_,test}: test
    case _: G.Abort{}

def before(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,live: Bool) -> S.Value:
  +v = S.within(live,S.word(S.cell(S.row_at(ys,S.bits64(id)),1n)))
  S.seq(v,G.execute(predicate(selection(Q.entry())),G.Bind{1n,v,C.inputs(xs,ys,id)},S.Exact{}))

def recheck(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+zs: List<&2,List<&2,Nat>>,+env: G.Env,
            same: F.Done(S.Exact{},xs,ys,S.bits64(id),zs,False{}),
            live: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
            ok: {G.execute(selection(Q.entry()),C.inputs(xs,ys,id),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.execute(size_gate(Q.rules()),G.Bind{15n,S.word(S.cell(S.row_at(zs,S.bits64(id)),1n)),
    G.Bind{14n,S.Good{D.record(xs,zs)},env}},S.Exact{}) == S.bit(True{}) : S.Value}:
  +i = S.bits64(id)
  +a = L.allowed(xs,ys,S.cell(S.row_at(ys,i),1n))
  proof : {S.bit(a) == S.bit(True{}) : S.Value} = (%live : {before(xs,ys,id,_) == S.bit(True{}) : S.Value} ok)
  valid = V.enabled(True{},a,V.yes(S.bit(a),proof))
  %F.element(S.Exact{},xs,ys,i,zs,False{},same,valid) :
    {S.bit(L.allowed(xs,zs,S.cell(S.row_at(zs,i),1n))) == S.bit(_) : S.Value}
  {==}

# The first eight instructions include the negative exit and inlined cc_kind.
# In the next block the first six test the kind and grow tags. Keep their
# original loads. Rebuild the branch and its three linked calls independently.
def exit_with(value: Nat,level: Nat) -> W.Code:
  W.Step{W.Const64{value},W.Step{W.Set{2n},W.Step{W.Br{level},W.End{}}}}

def when_true(value: Nat,level: Nat) -> W.Code:
  W.Step{W.Eqz32{},W.Step{W.BrIf{0n},exit_with(value,level)}}

def alternative(c: W.Code) -> W.Code:
  match c:
    case W.If32{_,no,_}: no
    case _: W.exhausted()

# Re-read .element (offset 8) from the current receiver after cc_self_run.
def selected(+arm: W.Code,size: W.Code) -> W.Code:
  tail : W.Code = W.Call{T.fold_index(),2n,size,W.Step{W.Const64{0n},W.Step{W.Ne64{},W.End{}}}}
  get : W.Code = W.Step{W.Small32{8n},W.Call{W.Groups{125n,23n},2n,T.callee3069(),W.Step{W.Load64{},tail}}}
  field : W.Code = W.Step{W.Small32{8n},W.Step{W.Add32{},W.Step{W.Small32{8n},W.Call{W.Groups{125n,23n},2n,T.callee3069(),get}}}}
  A.take(33n,alternative(A.after(3n,A.block(6n,arm))),field)

def stage(run: W.Code,size: W.Code,image: W.Code) -> W.Code:
  +main = A.body(T.code())
  +arm = A.block(8n,main)
  choose : W.Code = W.If32{W.Step{W.True32{},W.End{}},selected(arm,size),when_true(0n,2n)}
  first : W.Code = W.Step{W.Get{0n},W.Step{W.Get{1n},W.Call{W.Groups{113n,21n},2n,run,choose}}}
  array = A.take(6n,arm,W.Block{first,exit_with(1n,1n)})
  other : W.Code = W.Step{W.Get{0n},W.Step{W.Get{1n},W.Call{W.Groups{110n,21n},2n,image,when_true(2n,1n)}}}
  W.Block{A.take(8n,main,W.Block{array,W.Block{other,exit_with(0n,0n)}}),W.Step{W.Get{2n},W.End{}}}

def linked(+depth: Nat,+visits: Nat) ->
  {W.embedded(T.code(),T.queries(),depth,visits) ==
   stage(W.embedded(T.callee2801(),T.queries(),depth,visits),
     W.descend(depth,visits,T.fold_index(),T.fold_body()),
     W.embedded(T.callee2798(),T.queries(),depth,visits)) : W.Code}:
  {==}

# Cut immediately after cc_self_run in the linked array arm. Keep the
# If32, the real resolver calls and the original block exits. The size
# body is a parameter so this step need not expand the recursive query.
def post(size: W.Code) -> W.Code:
  A.after(3n,A.block(6n,A.block(8n,A.body(stage(W.End{},size,W.End{})))))

def cut(+run: W.Code,+size: W.Code,+image: W.Code) ->
  {A.after(3n,A.block(6n,A.block(8n,A.body(stage(run,size,image))))) == post(size) : W.Code}:
  {==}

def caller(+a: O.ABI,xs: List<&2,List<&2,Nat>>,id: Nat) -> W.Locals:
  T.inputs(xs,O.initial(a),id,O.addr(a,0n),O.addr(a,1n),O.addr(a,2n),O.addr(a,3n),O.addr(a,4n))

def resumed(ls: W.Locals,zs: List<&2,List<&2,Nat>>) -> W.Flow:
  W.resume(W.Run{W.BaseLocals{},W.Push{W.Flag{False{}},W.EmptyStack{}},O.state(zs)},ls)

# Only the bounds come from the initial table. Both the size key and
# the mutable state come from the rows returned by the first call.
def size_entry(p: W.Slot,+zs: List<&2,List<&2,Nat>>,i: Nat) -> W.Flow:
  key = S.cell(S.row_at(zs,i),1n)
  O.start(W.SetAt{0n,p,W.SetAt{1n,W.Long{key},W.BaseLocals{}}},zs)

def from_size(size: W.Code,+p: W.Slot,ls: W.Locals,zs: List<&2,List<&2,Nat>>,i: Nat,
              +m: Nat,+limit: Nat,+budget: Nat) -> W.Flow:
  +h = U.header(p)
  frame : W.Locals = W.SetAt{3n,U.table(h),W.SetAt{6n,h,ls}}
  called = W.limited_in(size,size_entry(p,zs,i),m,limit,budget)
  test : W.Code = W.Step{W.Const64{0n},W.Step{W.Ne64{},W.End{}}}
  inside = W.limited_in(test,W.resume(called,frame),m,limit,budget)
  P.path(W.limited_in(when_true(0n,2n),W.leave(inside),m,limit,budget))

def reread(+size: W.Code,+a: O.ABI,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
           +id: Nat,+m: Nat,+limit: Nat,+budget: Nat,
           live: {Nat.is_lt(S.bits64(id),S.rows(O.initial(a))) == True{} : Bool}) ->
  {P.path(W.limited_in(post(size),resumed(caller(a,xs,id),zs),m,limit,budget)) ==
   from_size(size,O.owner(a,xs),caller(a,xs,id),zs,S.bits64(id),m,limit,budget) : W.Flow}:
  U.active(Nat.cmp(S.bits64(id),S.rows(O.initial(a))),
    from_size(size,O.owner(a,xs),caller(a,xs,id),zs,S.bits64(id),m,limit,budget),live)

# A scalar size hit followed by a false self memo write. The element
# and final scalar answer agree even if the revised receiver is lost.
def rows(flags: Nat) -> List<&2,List<&2,Nat>>:
  [S.set_cell([3n],25n,flags),array(3n,0n)]

def changed() -> F.Done(S.Exact{},[],rows(1n),1n,rows(17n),False{}) &
                 witness(rows(1n),1n,1n,rows(17n)):
  ({==},({==},{==},{==},{==}))

def retained(f: W.Flow) -> Bool:
  match f:
    case W.Run{_,_,W.Revising{_,ys,_,_}}: Nat.is_eq(H.bits(ys,0n),17n)
    case _: False{}

def stale(+p: W.Slot,same: {size_entry(p,rows(1n),1n) == size_entry(p,rows(17n),1n) : W.Flow}) -> Empty:
  J.impossible((%same : {False{} == retained(_) : Bool} {==}))

# The grow witness has two types and no field nodes. Keep the header
# over the incoming rows while the self call writes the false memo bit.
def initial() -> O.ABI:
  O.Header{1n,4n,2n,5n,3n,rows(1n)}

def owner() -> W.Slot:
  O.owner(initial(),[])

def entry() -> W.Locals:
  caller(initial(),[],1n)

def kind_frame() -> W.Locals:
  +h = U.header(owner())
  args : W.Locals = W.SetAt{7n,W.Flag{False{}},W.SetAt{4n,W.Long{1n},W.SetAt{6n,owner(),entry()}}}
  W.SetAt{3n,W.Long{5n},W.SetAt{5n,U.table(h),W.SetAt{6n,h,W.SetAt{8n,h,args}}}}

def saved() -> W.Locals:
  +h = U.header(owner())
  W.SetAt{3n,U.table(h),W.SetAt{6n,h,kind_frame()}}

def prefix() -> W.Code:
  A.take(8n,A.body(T.code()),W.End{})

def tags() -> W.Code:
  A.take(6n,A.block(8n,A.body(T.code())),W.End{})

def kind_locals() ->
  {P.path(W.limited(prefix(),O.start(entry(),rows(1n)),0n,1n)) == O.start(kind_frame(),rows(1n)) : W.Flow}:
  {==}

def grow_locals() ->
  {P.path(W.limited(tags(),O.start(kind_frame(),rows(1n)),0n,1n)) == O.start(saved(),rows(1n)) : W.Flow}:
  {==}

def first(run: W.Code,size: W.Code,image: W.Code) -> W.Code:
  A.block(6n,A.block(8n,A.body(stage(run,size,image))))

# Split the wrapper at its final call to cc_self_relative_image. The
# wrapper is entered by an actual two-argument call, with local 0 last.
def send() -> W.Code:
  W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}

def last() -> W.Code:
  W.Step{W.Get{2n},W.End{}}

def wrapper(scan: W.Code) -> W.Code:
  call : W.Code = W.Call{W.Groups{112n,21n},2n,scan,send()}
  W.Block{A.take(41n,A.body(T.callee2801()),call),last()}

def link_scan(+depth: Nat,+visits: Nat) ->
  {W.embedded(T.callee2801(),T.queries(),depth,visits) ==
   wrapper(W.embedded(T.callee2800(),T.queries(),depth,visits)) : W.Code}:
  {==}

def params(i: Nat) -> W.Locals:
  W.SetAt{0n,owner(),W.SetAt{1n,W.Long{i},W.BaseLocals{}}}

def read(ls: W.Locals) -> W.Locals:
  +h = U.header(owner())
  W.SetAt{4n,U.table(h),W.SetAt{3n,h,ls}}

def frame() -> W.Locals:
  read(read(read(params(1n))))

def nested(scan: W.Code) -> W.Flow:
  W.limited(scan,O.start(params(0n),rows(1n)),0n,1n)

def return_from(f: W.Flow) -> W.Flow:
  W.limited(last(),W.leave(W.limited(send(),f,0n,1n)),0n,1n)

def self_result(run: W.Code) -> W.Flow:
  W.limited(run,O.start(params(1n),rows(1n)),0n,1n)

def forwarded(+scan: W.Code) ->
  {O.finish(self_result(wrapper(scan))) ==
   O.finish(return_from(W.resume(nested(scan),frame()))) : W.Flow}:
  {==}

def answer() -> W.Flow:
  resumed(W.BaseLocals{},rows(17n))

def resume_false(+f: W.Flow,+ls: W.Locals,ok: {O.finish(f) == answer() : W.Flow}) ->
  {P.path(W.resume(f,ls)) == resumed(ls,rows(17n)) : W.Flow}:
  %ok : {P.path(W.resume(f,ls)) == O.bind(_,ls) : W.Flow}
  O.resume(f,ls)

def delivered(+f: W.Flow,ok: {P.path(f) == resumed(frame(),rows(17n)) : W.Flow}) ->
  {O.finish(return_from(f)) == answer() : W.Flow}:
  +g = resumed(frame(),rows(17n))
  +x = W.limited(send(),f,0n,1n)
  +y = W.limited(send(),g,0n,1n)
  O.use(return_from(f),return_from(g),answer(),
    P.exec_at(last(),W.leave(x),0n,1n,W.leave(y),
      P.leave(x,y,P.exec_at(send(),f,0n,1n,g,ok))),{==})

def self_done(+scan: W.Code,ok: {O.finish(nested(scan)) == answer() : W.Flow}) ->
  {O.finish(self_result(wrapper(scan))) == answer() : W.Flow}:
  +f = W.resume(nested(scan),frame())
  Equal.trans(W.Flow,O.finish(self_result(wrapper(scan))),O.finish(return_from(f)),answer(),
    forwarded(scan),delivered(f,resume_false(nested(scan),frame(),ok)))

def scan_code() -> W.Code:
  W.embedded(T.callee2800(),T.queries(),3n,1n)

# The actual call site pushes receiver then key. On return retain all
# temporaries of the inlined caller while taking the revised row data.
def call_to_size(+run: W.Code,+size: W.Code,+image: W.Code,
                 ok: {O.finish(self_result(run)) == answer() : W.Flow}) ->
  {P.path(W.limited(first(run,size,image),O.start(saved(),rows(1n)),0n,1n)) ==
   from_size(size,owner(),saved(),rows(17n),1n,0n,1n,W.scratch()) : W.Flow}:
  P.exec_at(post(size),W.resume(self_result(run),saved()),0n,1n,resumed(saved(),rows(17n)),
    resume_false(self_result(run),saved(),ok))

def self_code() -> W.Code:
  W.embedded(T.callee2801(),T.queries(),3n,1n)

def self_from_scan(ok: {O.finish(nested(scan_code())) == answer() : W.Flow}) ->
  {O.finish(self_result(self_code())) == answer() : W.Flow}:
  %Equal.sym(W.Code,self_code(),wrapper(scan_code()),link_scan(3n,1n)) :
    {O.finish(self_result(_)) == answer() : W.Flow}
  self_done(scan_code(),ok)

# Keeping size and image symbolic permits the linked bodies from linked().
def grow_from_scan(+size: W.Code,+image: W.Code,ok: {O.finish(nested(scan_code())) == answer() : W.Flow}) ->
  {P.path(W.limited(first(self_code(),size,image),O.start(saved(),rows(1n)),0n,1n)) ==
   from_size(size,owner(),saved(),rows(17n),1n,0n,1n,W.scratch()) : W.Flow}:
  call_to_size(self_code(),size,image,self_from_scan(ok))

# Bind the scan selected underneath 2801 to the actual quoted 2800.
# The nested call enters with local 0 last, unlike a top-level invocation.
def scan_body() -> {B.raw() == T.callee2800() : W.Code}:
  {==}

# Transport the checked execution while the linked body is abstract.
# Reducing the complete concrete scan during conversion exhausts fuel.
def apply_scan(+code: W.Code,+body: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+n: Nat,+out: W.Flow,
               same: {code == body : W.Code},args: {params(0n) == ls : W.Locals},
               table: {rows(1n) == ys : List<&2,List<&2,Nat>>},limit: {1n == n : Nat},
               result: {out == answer() : W.Flow},
               proof: {O.finish(W.limited(body,O.start(ls,ys),0n,n)) == out : W.Flow}) ->
  {O.finish(nested(code)) == answer() : W.Flow}:
  %Equal.sym(W.Code,code,body,same) : {O.finish(nested(_)) == answer() : W.Flow}
  %Equal.sym(W.Locals,params(0n),ls,args) :
    {O.finish(W.limited(body,O.start(_,rows(1n)),0n,1n)) == answer() : W.Flow}
  %Equal.sym(List<&2,List<&2,Nat>>,rows(1n),ys,table) :
    {O.finish(W.limited(body,O.start(ls,_),0n,1n)) == answer() : W.Flow}
  %Equal.sym(Nat,1n,n,limit) : {O.finish(W.limited(body,O.start(ls,ys),0n,_)) == answer() : W.Flow}
  %result : {O.finish(W.limited(body,O.start(ls,ys),0n,n)) == _ : W.Flow}
  proof

def scan_result() -> {O.finish(nested(scan_code())) == answer() : W.Flow}:
  +a = initial()
  +xs : List<&2,List<&2,Nat>> = []
  +ys = O.initial(a)
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  ls = Probe.params(False{},O.owner(a,xs),0n,W.BaseLocals{})
  out = Pub.end(R.run(S.Modulo{0n},xs,ys,0n))
  apply_scan(scan_code(),B.whole(B.size(d,n)),ls,ys,n,out,B.linked(d,n),{==},{==},{==},{==},
    E.execute(a,xs,0n,0n,False{},W.BaseLocals{},I.loop(a,xs,0n,0n)))

def grow_return(+size: W.Code,+image: W.Code) ->
  {P.path(W.limited(first(self_code(),size,image),O.start(saved(),rows(1n)),0n,1n)) ==
   from_size(size,owner(),saved(),rows(17n),1n,0n,1n,W.scratch()) : W.Flow}:
  grow_from_scan(size,image,scan_result())

def saved_alias(slot: W.Slot) -> Bool:
  match slot:
    case W.Flag{False{}}: True{}
    case _: False{}

def kept_frame(f: W.Flow) -> Bool:
  match f:
    case W.Run{ls,_,_}: saved_alias(W.get(ls,7n))
    case _: False{}

def dropped(same: {resumed(entry(),rows(17n)) == resumed(saved(),rows(17n)) : W.Flow}) -> Empty:
  J.impossible((%same : {False{} == kept_frame(_) : Bool} {==}))

def lost_write(same: {resumed(saved(),rows(1n)) == resumed(saved(),rows(17n)) : W.Flow}) -> Empty:
  J.impossible((%same : {False{} == retained(_) : Bool} {==}))

# On the same two-row grow path the selected element has size bits 01.
# Link the actual recursive target at the caller's three levels and one
# field visit. The initial header and the revised table are distinct.
def size_code() -> W.Code:
  W.descend(3n,1n,T.fold_index(),T.fold_body())

def sized() -> D.Reply:
  D.Sized{D.Class0{},rows(17n)}

def size_run(code: W.Code) -> W.Flow:
  W.limited(code,size_entry(owner(),rows(17n),1n),0n,1n)

# The inlined probe precedes the recursive tail. Expose its selected
# jump at the caller's one-visit limit before specializing the rows.
def probe_hit(+a: O.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {Probe.read(W.limited(Probe.body(),O.start(Probe.params(False{},O.owner(a,xs),i,W.BaseLocals{}),ys),0n,1n)) ==
   Probe.trial(O.owner(a,xs),i,O.state(ys),Sign.compare(i,0n),Nat.cmp(i,S.rows(O.initial(a))),
     Nat.is_ne(H.tag(ys,i),Bits.low(32n,i)),Bits.odd(H.bits(ys,i)),Bits.odd(Bits.half(H.bits(ys,i)))) : Probe.Read}:
  {==}

def size_tail(loop: W.Code) -> W.Code:
  A.after(11n,A.body(Z.whole(loop)))

def cached_jump(+loop: W.Code,+f: W.Flow,
                ok: Probe.Holds(Probe.FoundSize{W.Extended{0n},O.state(rows(17n))},P.path(f))) ->
  {O.finish(W.limited(last(),W.leave(W.limited(size_tail(loop),f,0n,1n)),0n,1n)) == O.end(sized()) : W.Flow}:
  (same,word) = ok
  +ls = Probe.frame(P.path(f))
  +st = O.state(rows(17n))
  +jump : W.Flow = W.Jump{0n,ls,st}
  +x = W.limited(size_tail(loop),f,0n,1n)
  O.use(W.limited(last(),W.leave(x),0n,1n),W.limited(last(),W.leave(jump),0n,1n),O.end(sized()),
    P.exec_at(last(),W.leave(x),0n,1n,W.leave(jump),
      P.leave(x,jump,P.exec_at(size_tail(loop),f,0n,1n,jump,same))),
    (%Equal.sym(W.Slot,W.get(ls,2n),W.Extended{0n},word) :
      {O.finish(W.limited(W.End{},W.push(_,ls,W.EmptyStack{},st),0n,1n)) == O.end(sized()) : W.Flow} {==}))

def cached_body(+loop: W.Code) ->
  {O.finish(size_run(Z.whole(loop))) == O.end(sized()) : W.Flow}:
  +entry = size_entry(owner(),rows(17n),1n)
  +p = Join.prefix(Probe.body())
  +t = size_tail(loop)
  +f = W.limited(Probe.body(),entry,0n,1n)
  +lhs = W.limited(Join.emit(p,t),entry,0n,1n)
  +rhs = W.limited(t,f,0n,1n)
  %Equal.sym(W.Flow,lhs,rhs,Join.compose_at(p,t,entry,0n,1n)) :
    {O.finish(W.limited(last(),W.leave(_),0n,1n)) == O.end(sized()) : W.Flow}
  cached_jump(loop,f,Probe.evidence(f,Probe.FoundSize{W.Extended{0n},O.state(rows(17n))},
    probe_hit(initial(),[],rows(17n),0n)))

def size_zero() -> {O.finish(size_run(size_code())) == O.end(sized()) : W.Flow}:
  +child = Z.linked(2n,1n)
  +loop = W.unroll(1n,Z.body(child))
  %Equal.sym(W.Code,size_code(),Z.whole(loop),Z.relink(1n,child)) :
    {O.finish(size_run(_)) == O.end(sized()) : W.Flow}
  cached_body(loop)

def reread_frame() -> W.Locals:
  +h = U.header(owner())
  W.SetAt{3n,U.table(h),W.SetAt{6n,h,saved()}}

def take_one() -> W.Flow:
  W.Jump{0n,reread_frame(),O.state(rows(17n))}

# Resume the suspended comparison. A zero size makes != 0 false and
# branches out of the inner block, where the caller returns one.
def size_branch(+size: W.Code,ok: {O.finish(size_run(size)) == O.end(sized()) : W.Flow}) ->
  {from_size(size,owner(),saved(),rows(17n),1n,0n,1n,W.scratch()) == take_one() : W.Flow}:
  +ls = reread_frame()
  +f = W.resume(size_run(size),ls)
  +g = O.bind(O.end(sized()),ls)
  +test : W.Code = W.Step{W.Const64{0n},W.Step{W.Ne64{},W.End{}}}
  +x = W.limited(test,f,0n,1n)
  +y = W.limited(test,g,0n,1n)
  P.exec_at(when_true(0n,2n),W.leave(x),0n,1n,W.leave(y),
    P.leave(x,y,P.exec_at(test,f,0n,1n,g,O.call(size_run(size),ls,sized(),ok))))

def after_tags(code: W.Code) -> W.Code:
  A.after(6n,A.block(8n,A.body(code)))

def exit_one() -> W.Flow:
  W.Jump{1n,W.SetAt{2n,W.Long{1n},reread_frame()},O.state(rows(17n))}

def leave_grow(+size: W.Code,+image: W.Code,ok: {O.finish(size_run(size)) == O.end(sized()) : W.Flow}) ->
  {P.path(W.limited(after_tags(stage(self_code(),size,image)),O.start(saved(),rows(1n)),0n,1n)) ==
   exit_one() : W.Flow}:
  +f = W.limited(first(self_code(),size,image),O.start(saved(),rows(1n)),0n,1n)
  +next = from_size(size,owner(),saved(),rows(17n),1n,0n,1n,W.scratch())
  +g = take_one()
  P.exec_at(exit_with(1n,1n),W.leave(f),0n,1n,W.leave(g),
    P.leave(f,g,Equal.trans(W.Flow,P.path(f),next,g,grow_return(size,image),size_branch(size,ok))))

# Start at the real post-tag block with the locals proved by grow_locals.
# The outgoing branch has depth one, result local 2 and the revised rows.
def grow_exit() ->
  {P.path(W.limited(after_tags(W.embedded(T.code(),T.queries(),3n,1n)),
    O.start(saved(),rows(1n)),0n,1n)) == exit_one() : W.Flow}:
  +image = W.embedded(T.callee2798(),T.queries(),3n,1n)
  %Equal.sym(W.Code,W.embedded(T.code(),T.queries(),3n,1n),stage(self_code(),size_code(),image),linked(3n,1n)) :
    {P.path(W.limited(after_tags(_),O.start(saved(),rows(1n)),0n,1n)) == exit_one() : W.Flow}
  leave_grow(size_code(),image,size_zero())

# Reassemble a quoted prefix and its continuation. Only the selected
# path of the prefix needs to reach the continuation's entry state.
def prepend(+p: Join.Prefix,+tail: W.Code,+f: W.Flow,+g: W.Flow,+out: W.Flow,
            before: {P.path(W.limited(Join.emit(p,W.End{}),f,0n,1n)) == g : W.Flow},
            after: {P.path(W.limited(tail,g,0n,1n)) == out : W.Flow}) ->
  {P.path(W.limited(Join.emit(p,tail),f,0n,1n)) == out : W.Flow}:
  +x = W.limited(Join.emit(p,W.End{}),f,0n,1n)
  +y = W.limited(tail,x,0n,1n)
  +whole = W.limited(Join.emit(p,tail),f,0n,1n)
  %Equal.sym(W.Flow,whole,y,Join.compose_at(p,tail,f,0n,1n)) : {P.path(_) == out : W.Flow}
  Equal.trans(W.Flow,P.path(y),P.path(W.limited(tail,g,0n,1n)),out,
    P.exec_at(tail,x,0n,1n,g,before),after)

def code() -> W.Code:
  W.embedded(T.code(),T.queries(),3n,1n)

def after_kind() -> W.Code:
  A.after(8n,A.body(code()))

# Leaving the array block turns the depth-one jump into a depth-zero
# jump. The image call and fallback still occur in the quoted tail.
def bypass() ->
  {P.path(W.limited(after_kind(),O.start(kind_frame(),rows(1n)),0n,1n)) == W.leave(exit_one()) : W.Flow}:
  +f = O.start(kind_frame(),rows(1n))
  +g = O.start(saved(),rows(1n))
  +arm = A.body(after_kind())
  +x = W.limited(arm,f,0n,1n)
  +tail = A.after(1n,after_kind())
  P.exec_at(tail,W.leave(x),0n,1n,W.leave(exit_one()),
    P.leave(x,exit_one(),prepend(Join.prefix(tags()),after_tags(code()),f,g,exit_one(),grow_locals(),grow_exit())))

# The outer block consumes that jump. Its actual tail reads local 2.
def grow_stack() ->
  {O.finish(W.limited(code(),O.start(entry(),rows(1n)),0n,1n)) ==
   W.Run{W.BaseLocals{},O.value(1n),O.state(rows(17n))} : W.Flow}:
  +f = O.start(entry(),rows(1n))
  +g = O.start(kind_frame(),rows(1n))
  +x = W.limited(A.body(code()),f,0n,1n)
  +jump = W.leave(exit_one())
  +tail = A.after(1n,code())
  O.use(W.limited(code(),f,0n,1n),W.limited(tail,W.leave(jump),0n,1n),
    W.Run{W.BaseLocals{},O.value(1n),O.state(rows(17n))},
    P.exec_at(tail,W.leave(x),0n,1n,W.leave(jump),
      P.leave(x,jump,prepend(Join.prefix(prefix()),after_kind(),f,g,jump,kind_locals(),bypass()))),{==})

# The frame scan visits both sides of each branch, even the skipped
# image call. Each frameless child must pass on its continuation's
# allowance, which need not be the default scratch size.
def size_frame(+k: Nat) -> {W.forwarded_frame(size_code(),k) == k : Nat}:
  %Z.schedule(3n,1n) : {W.forwarded_frame(_,k) == k : Nat}
  B.frame(S.schedule(3n,1n),k)

def scan_frame(+child: W.Code,+k: Nat) ->
  {W.forwarded_frame(wrapper(B.whole(child)),k) == W.forwarded_frame(child,k) : Nat}:
  {==}

def self_frame(+k: Nat) -> {W.forwarded_frame(self_code(),k) == k : Nat}:
  %Equal.sym(W.Code,self_code(),wrapper(scan_code()),link_scan(3n,1n)) :
    {W.forwarded_frame(_,k) == k : Nat}
  %scan_body() : {W.forwarded_frame(wrapper(W.embedded(_,T.queries(),3n,1n)),k) == k : Nat}
  %Equal.sym(W.Code,W.embedded(B.raw(),T.queries(),3n,1n),B.whole(size_code()),B.linked(3n,1n)) :
    {W.forwarded_frame(wrapper(_),k) == k : Nat}
  Equal.trans(Nat,W.forwarded_frame(wrapper(B.whole(size_code())),k),
    W.forwarded_frame(size_code(),k),k,scan_frame(size_code(),k),size_frame(k))

# With one field visit, cc_image_fields has the direct array child
# followed by a single loop child. Both use the same smaller depth.
def image_layer(+child: W.Code,+k: Nat) ->
  {W.forwarded_frame(Img.whole(child,Img.step(child,W.exhausted())),k) ==
   W.forwarded_frame(child,W.forwarded_frame(child,k)) : Nat}:
  {==}

def image_fields_frame(+d: Nat,+k: Nat) -> {W.forwarded_frame(Img.linked(d,1n),k) == k : Nat}:
  match d:
    case 0n: {==}
    case 1n++n:
      +child = Img.linked(n,1n)
      +layer = Img.whole(child,Img.step(child,W.exhausted()))
      +next = W.forwarded_frame(child,k)
      %Equal.sym(W.Code,Img.linked(1n+n,1n),layer,Img.relink(1n,child)) :
        {W.forwarded_frame(_,k) == k : Nat}
      %Equal.sym(Nat,W.forwarded_frame(layer,k),W.forwarded_frame(child,next),image_layer(child,k)) :
        {_ == k : Nat}
      Equal.trans(Nat,W.forwarded_frame(child,next),next,k,image_fields_frame(n,next),image_fields_frame(n,k))

def image_calls(+size: W.Code,+fields: W.Code,+k: Nat) ->
  {W.forwarded_frame(Ty.whole(size,fields),k) == W.forwarded_frame(size,W.forwarded_frame(fields,k)) : Nat}:
  {==}

def image_code() -> W.Code:
  W.embedded(T.callee2798(),T.queries(),3n,1n)

def image_frame(+k: Nat) -> {W.forwarded_frame(image_code(),k) == k : Nat}:
  +fields = Img.linked(3n,1n)
  +both = Ty.whole(size_code(),fields)
  +next = W.forwarded_frame(fields,k)
  %Equal.sym(W.Code,image_code(),both,Ty.linked(3n,1n)) : {W.forwarded_frame(_,k) == k : Nat}
  %Equal.sym(Nat,W.forwarded_frame(both,k),W.forwarded_frame(size_code(),next),
    image_calls(size_code(),fields,k)) : {_ == k : Nat}
  Equal.trans(Nat,W.forwarded_frame(size_code(),next),next,k,size_frame(next),image_fields_frame(3n,k))

def stage_calls(+run: W.Code,+size: W.Code,+image: W.Code) ->
  {W.allowance(stage(run,size,image)) ==
   W.forwarded_frame(run,W.forwarded_frame(size,W.forwarded_frame(image,W.scratch()))) : Nat}:
  {==}

def stage_frame(+image: W.Code) ->
  {W.allowance(stage(self_code(),size_code(),image)) == W.forwarded_frame(image,W.scratch()) : Nat}:
  +next = W.forwarded_frame(image,W.scratch())
  +k = W.forwarded_frame(size_code(),next)
  %Equal.sym(Nat,W.allowance(stage(self_code(),size_code(),image)),W.forwarded_frame(self_code(),k),
    stage_calls(self_code(),size_code(),image)) : {_ == next : Nat}
  Equal.trans(Nat,W.forwarded_frame(self_code(),k),k,next,self_frame(k),size_frame(next))

def grow_budget() -> {W.allowance(code()) == W.scratch() : Nat}:
  +whole = stage(self_code(),size_code(),image_code())
  %Equal.sym(W.Code,code(),whole,linked(3n,1n)) : {W.allowance(_) == W.scratch() : Nat}
  Equal.trans(Nat,W.allowance(whole),W.forwarded_frame(image_code(),W.scratch()),W.scratch(),
    stage_frame(image_code()),image_frame(W.scratch()))

# A synthetic larger prologue in the skipped arm must still change
# the allowance. This control is separate from the quoted module.
def larger() -> W.Code:
  W.Step{W.ReadFrame{},W.Step{W.Tee{2n},W.Step{W.Small32{56n},W.Step{W.Add32{},image_code()}}}}

def wrong_frame(same: {W.allowance(stage(self_code(),size_code(),larger())) == W.scratch() : Nat}) -> Empty:
  +n = W.allowance(stage(self_code(),size_code(),larger()))
  +bad = Equal.trans(Nat,56n,n,W.scratch(),Equal.sym(Nat,n,56n,stage_frame(larger())),same)
  J.impossible((%bad : {False{} == Nat.is_eq(_,W.scratch()) : Bool} {==}))

def grow_machine() ->
  {machine([],rows(1n),1n) == S.Good{S.Pair{S.Word{1n},D.record([],rows(17n))}} : S.Value}:
  +f = O.start(entry(),rows(1n))
  +input : S.Value = S.Good{D.record([],rows(1n))}
  +out : S.Value = S.Good{S.Pair{S.Word{1n},D.record([],rows(17n))}}
  +run = W.limited(code(),f,0n,1n)
  %Equal.sym(Nat,W.allowance(code()),W.scratch(),grow_budget()) :
    {W.revision_result(W.limited_in(code(),f,0n,1n,_),5n,input) == out : S.Value}
  Equal.trans(S.Value,W.revision_result(run,5n,input),O.observe(O.finish(run),5n,input),out,
    O.result(run,5n,input),(%grow_stack() : {O.observe(_,5n,input) == out : S.Value} {==}))

# The same two-row frame also admits a variable array at key 1.
# Its own image memo is tagged 1 with code 2 in bits 2..3. Neither
# the element nor the parent changes on this path.
def image_rows() -> List<&2,List<&2,Nat>>:
  [[3n],S.set_cell(S.set_cell(array(1n,0n),24n,1n),25n,8n)]

def image_cached() -> witness(image_rows(),1n,2n,image_rows()):
  ({==},{==},{==},{==})

def image_abi() -> O.ABI:
  O.Header{1n,4n,2n,5n,3n,image_rows()}

def image_entry() -> W.Locals:
  caller(image_abi(),[],1n)

def image_kind() -> W.Locals:
  +p = O.owner(image_abi(),[])
  +h = U.header(p)
  args : W.Locals = W.SetAt{7n,W.Flag{False{}},W.SetAt{4n,W.Long{1n},W.SetAt{6n,p,image_entry()}}}
  W.SetAt{3n,W.Long{5n},W.SetAt{5n,U.table(h),W.SetAt{6n,h,W.SetAt{8n,h,args}}}}

# Both mode tests read the array. The second also saves the index.
def image_saved() -> W.Locals:
  +h = U.header(O.owner(image_abi(),[]))
  first : W.Locals = W.SetAt{3n,U.table(h),W.SetAt{6n,h,image_kind()}}
  W.SetAt{4n,W.Long{1n},W.SetAt{3n,U.table(h),W.SetAt{6n,h,first}}}

def image_start() -> W.Flow:
  O.start(Probe.params(False{},O.owner(image_abi(),[]),1n,W.BaseLocals{}),image_rows())

def image_hit() -> W.Flow:
  W.Run{W.BaseLocals{},W.Push{W.Flag{True{}},W.EmptyStack{}},O.state(image_rows())}

def image_read() ->
  {Probe.read(W.limited(Look.body(),image_start(),0n,1n)) ==
   Probe.FoundSize{W.Flag{True{}},O.state(image_rows())} : Probe.Read}:
  {==}

# A hit jumps over the remainder of cc_image_type. Keep the actual
# tail in the composition so no assumptions about other calls enter.
def image_jump(+a: W.Code,+b: W.Code,+f: W.Flow,
               ok: Probe.Holds(Probe.FoundSize{W.Flag{True{}},O.state(image_rows())},P.path(f))) ->
  {O.finish(W.limited(last(),W.leave(W.limited(A.after(11n,Ty.body(a,b)),f,0n,1n)),0n,1n)) == image_hit() : W.Flow}:
  (same,word) = ok
  +t = A.after(11n,Ty.body(a,b))
  +ls = Probe.frame(P.path(f))
  +st = O.state(image_rows())
  +jump : W.Flow = W.Jump{0n,ls,st}
  +x = W.limited(t,f,0n,1n)
  O.use(W.limited(last(),W.leave(x),0n,1n),W.limited(last(),W.leave(jump),0n,1n),image_hit(),
    P.exec_at(last(),W.leave(x),0n,1n,W.leave(jump),
      P.leave(x,jump,P.exec_at(t,f,0n,1n,jump,same))),
    (%Equal.sym(W.Slot,W.get(ls,2n),W.Flag{True{}},word) :
      {O.finish(W.limited(W.End{},W.push(_,ls,W.EmptyStack{},st),0n,1n)) == image_hit() : W.Flow} {==}))

def image_body(+a: W.Code,+b: W.Code) ->
  {O.finish(W.limited(Ty.whole(a,b),image_start(),0n,1n)) == image_hit() : W.Flow}:
  +p = Join.prefix(Look.body())
  +t = A.after(11n,Ty.body(a,b))
  +f = W.limited(Look.body(),image_start(),0n,1n)
  +lhs = W.limited(Join.emit(p,t),image_start(),0n,1n)
  +rhs = W.limited(t,f,0n,1n)
  %Equal.sym(W.Flow,lhs,rhs,Join.compose_at(p,t,image_start(),0n,1n)) :
    {O.finish(W.limited(last(),W.leave(_),0n,1n)) == image_hit() : W.Flow}
  image_jump(a,b,f,Probe.evidence(f,Probe.FoundSize{W.Flag{True{}},O.state(image_rows())},image_read()))

# Transport execution before instantiating the recursive child bodies.
def apply_image(+c: W.Code,+body: W.Code,same: {c == body : W.Code},
                proof: {O.finish(W.limited(body,image_start(),0n,1n)) == image_hit() : W.Flow}) ->
  {O.finish(W.limited(c,image_start(),0n,1n)) == image_hit() : W.Flow}:
  %Equal.sym(W.Code,c,body,same) : {O.finish(W.limited(_,image_start(),0n,1n)) == image_hit() : W.Flow}
  proof

def image_true() ->
  {O.finish(W.limited(image_code(),image_start(),0n,1n)) == image_hit() : W.Flow}:
  +size = Z.linked(3n,1n)
  +fields = Img.linked(3n,1n)
  apply_image(image_code(),Ty.whole(size,fields),Ty.linked(3n,1n),image_body(size,fields))

def image_exit() -> W.Flow:
  W.Jump{1n,W.SetAt{2n,W.Long{2n},image_saved()},O.state(image_rows())}

def image_arm(c: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{1n},W.Call{W.Groups{110n,21n},2n,c,when_true(2n,1n)}}}

def image_resume(+f: W.Flow,ok: {O.finish(f) == image_hit() : W.Flow}) ->
  {P.path(W.limited(when_true(2n,1n),W.resume(f,image_saved()),0n,1n)) == image_exit() : W.Flow}:
  +ls = image_saved()
  P.exec_at(when_true(2n,1n),W.resume(f,ls),0n,1n,O.bind(image_hit(),ls),
    (%ok : {P.path(W.resume(f,ls)) == O.bind(_,ls) : W.Flow} O.resume(f,ls)))

def image_return(+c: W.Code,ok: {O.finish(W.limited(c,image_start(),0n,1n)) == image_hit() : W.Flow}) ->
  {P.path(W.limited(image_arm(c),O.start(image_saved(),image_rows()),0n,1n)) == image_exit() : W.Flow}:
  image_resume(W.limited(c,image_start(),0n,1n),ok)

def image_skip() -> W.Flow:
  W.Jump{0n,image_saved(),O.state(image_rows())}

def image_modes() ->
  {P.path(W.limited(A.body(after_kind()),O.start(image_kind(),image_rows()),0n,1n)) == image_skip() : W.Flow}:
  +f = O.start(image_kind(),image_rows())
  prepend(Join.prefix(tags()),after_tags(code()),f,image_skip(),image_skip(),{==},{==})

# The first jump enters the image arm. The next skips the zero fallback.
def image_blocks(+left: W.Code,+right: W.Code,
                 skip: {P.path(W.limited(left,O.start(image_kind(),image_rows()),0n,1n)) == image_skip() : W.Flow},
                 done: {P.path(W.limited(right,O.start(image_saved(),image_rows()),0n,1n)) == image_exit() : W.Flow}) ->
  {P.path(W.limited(W.Block{left,W.Block{right,exit_with(0n,0n)}},O.start(image_kind(),image_rows()),0n,1n)) ==
   W.leave(image_exit()) : W.Flow}:
  +g = O.start(image_saved(),image_rows())
  +x = W.limited(left,O.start(image_kind(),image_rows()),0n,1n)
  +y = W.limited(right,g,0n,1n)
  +tail : W.Code = W.Block{right,exit_with(0n,0n)}
  Equal.trans(W.Flow,P.path(W.limited(tail,W.leave(x),0n,1n)),
    P.path(W.limited(tail,g,0n,1n)),W.leave(image_exit()),
    P.exec_at(tail,W.leave(x),0n,1n,g,P.leave(x,image_skip(),skip)),
    P.exec_at(exit_with(0n,0n),W.leave(y),0n,1n,W.leave(image_exit()),P.leave(y,image_exit(),done)))

def image_split() ->
  {after_kind() == W.Block{A.body(after_kind()),W.Block{image_arm(image_code()),exit_with(0n,0n)}} : W.Code}:
  {==}

def image_join(+c: W.Code,+left: W.Code,+right: W.Code,
               same: {c == W.Block{left,W.Block{right,exit_with(0n,0n)}} : W.Code},
               skip: {P.path(W.limited(left,O.start(image_kind(),image_rows()),0n,1n)) == image_skip() : W.Flow},
               done: {P.path(W.limited(right,O.start(image_saved(),image_rows()),0n,1n)) == image_exit() : W.Flow}) ->
  {P.path(W.limited(c,O.start(image_kind(),image_rows()),0n,1n)) == W.leave(image_exit()) : W.Flow}:
  %Equal.sym(W.Code,c,W.Block{left,W.Block{right,exit_with(0n,0n)}},same) :
    {P.path(W.limited(_,O.start(image_kind(),image_rows()),0n,1n)) == W.leave(image_exit()) : W.Flow}
  image_blocks(left,right,skip,done)

def image_branch() ->
  {P.path(W.limited(after_kind(),O.start(image_kind(),image_rows()),0n,1n)) == W.leave(image_exit()) : W.Flow}:
  image_join(after_kind(),A.body(after_kind()),image_arm(image_code()),image_split(),image_modes(),
    image_return(image_code(),image_true()))

def image_stack() ->
  {O.finish(W.limited(code(),O.start(image_entry(),image_rows()),0n,1n)) ==
   W.Run{W.BaseLocals{},O.value(2n),O.state(image_rows())} : W.Flow}:
  +f = O.start(image_entry(),image_rows())
  +g = O.start(image_kind(),image_rows())
  +x = W.limited(A.body(code()),f,0n,1n)
  +jump = W.leave(image_exit())
  +tail = A.after(1n,code())
  O.use(W.limited(code(),f,0n,1n),W.limited(tail,W.leave(jump),0n,1n),
    W.Run{W.BaseLocals{},O.value(2n),O.state(image_rows())},
    P.exec_at(tail,W.leave(x),0n,1n,W.leave(jump),
      P.leave(x,jump,prepend(Join.prefix(prefix()),after_kind(),f,g,jump,{==},image_branch()))),{==})

def image_machine() ->
  {machine([],image_rows(),1n) == S.Good{S.Pair{S.Word{2n},D.record([],image_rows())}} : S.Value}:
  +f = O.start(image_entry(),image_rows())
  +input : S.Value = S.Good{D.record([],image_rows())}
  +out : S.Value = S.Good{S.Pair{S.Word{2n},D.record([],image_rows())}}
  +run = W.limited(code(),f,0n,1n)
  %Equal.sym(Nat,W.allowance(code()),W.scratch(),grow_budget()) :
    {W.revision_result(W.limited_in(code(),f,0n,1n,_),5n,input) == out : S.Value}
  Equal.trans(S.Value,W.revision_result(run,5n,input),O.observe(O.finish(run),5n,input),out,
    O.result(run,5n,input),(%image_stack() : {O.observe(_,5n,input) == out : S.Value} {==}))
