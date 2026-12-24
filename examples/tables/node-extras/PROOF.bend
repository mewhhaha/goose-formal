import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./Capture.bend as C
import ./Contracts.bend as Q
import ./Enlarge.bend as N
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./NodeExtraAllowed.bend as A
import ./NodeExtraLaws.bend as E
import ./NodeExtraModel.bend as M
import ./NodeExtraSource.bend as F
import ./NodeExtraTree.bend as T
import ./NodeExtras.bend as X
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S

# The generated model computes what the shared program computes.
def modelled(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) ->
  E.Agrees(Model.run(nodes,slots,direct,extras,count,id),nodes,slots,direct,extras,count,S.bits64(id)):
  +r = X.record(nodes,slots,direct,extras,count)
  E.agrees(Model.run(nodes,slots,direct,extras,count,id),r,S.word64(id),F.key(S.word64(id)),E.keyed(64n,id),F.modelled(r,S.word64(id)))

# The tree sizes its own loops, whichever calls it uses.
def opened(checked: Bool, +r: S.Value, +id: S.Value) ->
  {G.eval(T.tree(checked),G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}},S.Exact{}) == T.value(15n,False{},T.tree(checked),G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}}) : S.Value}:
  match checked:
    case False{}: {==}
    case True{}: {==}

def run(+checked: Bool, +r: S.Value, +id: S.Value) ->
  {G.eval(T.tree(checked),G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}},S.Exact{}) == S.choose(S.binary(S.SignedGe{},S.Exact{},id,S.word(0n)),M.indexed(r,id),M.hashed(checked,r,id,id)) : S.Value}:
  %Equal.sym(S.Value,G.eval(T.tree(checked),G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}},S.Exact{}),T.value(15n,False{},T.tree(checked),G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}}),opened(checked,r,id)) :
    {_ == S.choose(S.binary(S.SignedGe{},S.Exact{},id,S.word(0n)),M.indexed(r,id),M.hashed(checked,r,id,id)) : S.Value}
  T.evaluated(14n,checked,r,id)

# A value that is no fault does not stop what follows it.
def sound(v: S.Value) -> Bool:
  match v:
    case S.Fault{}: False{}
    case S.Good{x}: True{}

def passed(v: S.Value, +x: S.Value, ok: {sound(v) == True{} : Bool}) -> {S.seq(v,x) == x : S.Value}:
  match v:
    case S.Fault{}: Empty.absurd({S.Fault{} == x : S.Value},N.conflict(ok))
    case S.Good{y}: {==}

def joined(+checked: Bool, +r: S.Value, +id: S.Value, first: {sound(r) == True{} : Bool}, second: {sound(id) == True{} : Bool}) ->
  {S.choose(S.binary(S.SignedGe{},S.Exact{},id,S.word(0n)),M.indexed(r,id),M.hashed(checked,r,id,id)) == M.whole(checked,r,id,id) : S.Value}:
  +rest = S.choose(S.binary(S.SignedGe{},S.Exact{},id,S.word(0n)),M.indexed(r,id),M.hashed(checked,r,id,id))
  %Equal.sym(S.Value,S.seq(r,S.seq(id,rest)),S.seq(id,rest),passed(r,S.seq(id,rest),first)) : {rest == _ : S.Value}
  %Equal.sym(S.Value,S.seq(id,rest),rest,passed(id,rest,second)) : {rest == _ : S.Value}
  {==}

# The inputs become names one at a time, or the kernel runs the tree on them.
def within(+env: G.Env, +checked: Bool, +r: S.Value, +id: S.Value, first: {sound(r) == True{} : Bool}, second: {sound(id) == True{} : Bool}, same: {G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}} == env : G.Env}) ->
  {G.eval(T.tree(checked),env,S.Exact{}) == M.whole(checked,r,id,id) : S.Value}:
  %same : {G.eval(T.tree(checked),_,S.Exact{}) == M.whole(checked,r,id,id) : S.Value}
  %joined(checked,r,id,first,second) : {G.eval(T.tree(checked),G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}},S.Exact{}) == _ : S.Value}
  run(checked,r,id)

def evaluated(+checked: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) ->
  {G.eval(T.tree(checked),C.inputs(nodes,slots,direct,extras,count,id),S.Exact{}) == M.whole(checked,X.record(nodes,slots,direct,extras,count),S.word64(id),S.word64(id)) : S.Value}:
  within(C.inputs(nodes,slots,direct,extras,count,id),checked,X.record(nodes,slots,direct,extras,count),S.word64(id),{==},{==},{==})

# The same for a tree that the program reduces to.
def sourced(+checked: Bool, +tree: G.Expr, same: {tree == T.tree(checked) : G.Expr}, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) ->
  {G.eval(tree,C.inputs(nodes,slots,direct,extras,count,id),S.Exact{}) == M.whole(checked,X.record(nodes,slots,direct,extras,count),S.word64(id),S.word64(id)) : S.Value}:
  %Equal.sym(G.Expr,tree,T.tree(checked),same) : {G.eval(_,C.inputs(nodes,slots,direct,extras,count,id),S.Exact{}) == M.whole(checked,X.record(nodes,slots,direct,extras,count),S.word64(id),S.word64(id)) : S.Value}
  evaluated(checked,nodes,slots,direct,extras,count,id)

def translation(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) ->
  {Model.run(nodes,slots,direct,extras,count,id) == G.eval(C.tree(),C.inputs(nodes,slots,direct,extras,count,id),S.Exact{}) : S.Value}:
  +whole = M.whole(False{},X.record(nodes,slots,direct,extras,count),S.word64(id),S.word64(id))
  Equal.trans(S.Value,Model.run(nodes,slots,direct,extras,count,id),whole,G.eval(C.tree(),C.inputs(nodes,slots,direct,extras,count,id),S.Exact{}),
    modelled(nodes,slots,direct,extras,count,id),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(nodes,slots,direct,extras,count,id),S.Exact{}),whole,sourced(False{},C.tree(),T.captured(),nodes,slots,direct,extras,count,id)))

# The entry condition over the fields of the record.
def Given(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> Data:
  {A.allowed(nodes,slots,direct,extras,count,S.bits64(id)) == S.bit(True{}) : S.Value}

def condition(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) ->
  {G.eval(Requires.entry(),C.inputs(nodes,slots,direct,extras,count,id),S.Exact{}) == A.allowed(nodes,slots,direct,extras,count,S.bits64(id)) : S.Value}:
  {==}

def given(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
          ok: {G.eval(Requires.entry(),C.inputs(nodes,slots,direct,extras,count,id),S.Exact{}) == S.bit(True{}) : S.Value}) -> Given(nodes,slots,direct,extras,count,id):
  %condition(nodes,slots,direct,extras,count,id) : {_ == S.bit(True{}) : S.Value}
  ok

def L.node_extra_index(nodes,slots,direct,extras,count,id,allowed):
  +nodes = nodes
  +slots = slots
  +direct = direct
  +extras = extras
  +count = count
  +id = id
  E.law_result(Model.run(nodes,slots,direct,extras,count,id),nodes,slots,direct,extras,count,S.bits64(id),modelled(nodes,slots,direct,extras,count,id),allowed)

def L.node_extra_reuse(nodes,slots,direct,extras,count,id,allowed,row,found):
  +nodes = nodes
  +slots = slots
  +direct = direct
  +extras = extras
  +count = count
  +id = id
  E.reused(X.Hash{64n,K.first()},Model.run(nodes,slots,direct,extras,count,id),nodes,slots,direct,extras,count,S.bits64(id),row,
    E.law_result(Model.run(nodes,slots,direct,extras,count,id),nodes,slots,direct,extras,count,S.bits64(id),modelled(nodes,slots,direct,extras,count,id),allowed),found)

def L.node_extra_names(nodes,slots,direct,extras,count,id,allowed,honest,after,ran):
  +nodes = nodes
  +slots = slots
  +direct = direct
  +extras = extras
  +count = count
  +id = id
  E.law_names(Model.run(nodes,slots,direct,extras,count,id),nodes,slots,direct,extras,count,S.bits64(id),after,modelled(nodes,slots,direct,extras,count,id),allowed,honest,ran)

def Safety.total(nodes,slots,direct,extras,count,id,allowed):
  +nodes = nodes
  +slots = slots
  +direct = direct
  +extras = extras
  +count = count
  +id = id
  E.law_total(Model.run(nodes,slots,direct,extras,count,id),nodes,slots,direct,extras,count,S.bits64(id),modelled(nodes,slots,direct,extras,count,id),given(nodes,slots,direct,extras,count,id,allowed))

def Safety.satisfiable():
  ([],([],([],([],(0n,(0n,{==}))))))

# Every search meets the condition of node_extra_slot.
def Safety.calls(nodes,slots,direct,extras,count,id,allowed):
  +nodes = nodes
  +slots = slots
  +direct = direct
  +extras = extras
  +count = count
  +id = id
  +checked = Q.enforce(C.tree(),Requires.rules())
  +inputs = C.inputs(nodes,slots,direct,extras,count,id)
  +one = M.whole(True{},X.record(nodes,slots,direct,extras,count),S.word64(id),S.word64(id))
  +two = M.whole(False{},X.record(nodes,slots,direct,extras,count),S.word64(id),S.word64(id))
  Equal.trans(S.Value,G.eval(checked,inputs,S.Exact{}),one,G.eval(C.tree(),inputs,S.Exact{}),sourced(True{},checked,{==},nodes,slots,direct,extras,count,id),
    Equal.trans(S.Value,one,two,G.eval(C.tree(),inputs,S.Exact{}),E.law_calls(nodes,slots,direct,extras,count,S.bits64(id),given(nodes,slots,direct,extras,count,id,allowed)),
      Equal.sym(S.Value,G.eval(C.tree(),inputs,S.Exact{}),two,sourced(False{},C.tree(),T.captured(),nodes,slots,direct,extras,count,id))))
