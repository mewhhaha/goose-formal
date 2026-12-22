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
