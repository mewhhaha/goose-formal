import Base
import ./ByteMatch.bend as B
import ./Each.bend as E
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./OptionSource.bend as N
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Sequence.bend as Q

# The two forms of same_bytes: the generated model and the captured body.
def called(+p: S.Policy, +env: G.Env, +text: List<&2,Nat>, +name: List<&2,Nat>) -> S.Value:
  Model.callee0(S.view(text),S.view(name))

def called_exact(+p: S.Policy, +env: G.Env, +text: List<&2,Nat>, +name: List<&2,Nat>) ->
  {called(p,env,text,name) == S.bit(Q.equal(text,name)) : S.Value}:
  +x = S.view(text)
  +y = S.view(name)
  Equal.trans(S.Value,Model.callee0(x,y),E.plain(x,y),S.bit(Q.equal(text,name)),
    E.shallow(~Model.traverse2,~(+a => +b => +i => {==}),~(+n => +a => +b => +i => {==}),x,y),
    B.exact(text,name))

def inlined(+p: S.Policy, +env: G.Env, +text: List<&2,Nat>, +name: List<&2,Nat>) -> S.Value:
  E.deep(~2n,p,S.view(text),S.view(name),env)

def inlined_exact(+p: S.Policy, +env: G.Env, +text: List<&2,Nat>, +name: List<&2,Nat>) ->
  {inlined(p,env,text,name) == S.bit(Q.equal(text,name)) : S.Value}:
  B.second(p,text,name,env)

def cases() -> List<&2,N.Case>:
  [N.Case{0n,L.auto(),Nil{}},
   N.Case{1n,L.wasmtime(),Nil{}},
   N.Case{2n,L.winch(),Nil{}},
   N.Case{3n,L.wtime_aot(),Nil{}},
   N.Case{4n,L.wtime_aot_fast(),Nil{}},
   N.Case{5n,L.wtime(),Nil{}},
   N.Case{6n,L.node(),Nil{}}]

def rest(bad: Bool) -> S.Atom:
  S.Field{42n,S.Bit{bad},S.Field{50n,L.quiet(),S.EmptyRecord{}}}

def other(old: Nat) -> S.Atom:
  L.options(old,True{},L.diagnostic())

def outcome(+choice: Maybe<&2,Nat>, +old: Nat, +bad: Bool) ->
  {S.Good{N.outcome(choice,18n,rest(bad),other(old))} == S.Good{L.outcome(old,bad,choice)} : S.Value}:
  match choice:
    case Some{n}: {==}
    case None{}: {==}

def L.update(old,bad,value):
  +old = old
  +bad = bad
  +value = value
  +choice = L.number(value)
  Equal.trans(S.Value,Model.run(old,bad,value),S.Good{N.outcome(choice,18n,rest(bad),other(old))},S.Good{L.outcome(old,bad,choice)},
    N.exact(~called,~called_exact,cases(),S.Exact{},G.EmptyEnv{},value,18n,rest(bad),other(old)),
    outcome(choice,old,bad))

def exact(+p: S.Policy, +old: Nat, +bad: Bool, +value: List<&2,Nat>) ->
  {G.eval(C.tree(),C.inputs(old,bad,value),p) == S.Good{L.outcome(old,bad,L.number(value))} : S.Value}:
  +choice = L.number(value)
  Equal.trans(S.Value,G.eval(C.tree(),C.inputs(old,bad,value),p),S.Good{N.outcome(choice,18n,rest(bad),other(old))},S.Good{L.outcome(old,bad,choice)},
    N.exact(~inlined,~inlined_exact,cases(),p,C.inputs(old,bad,value),value,18n,rest(bad),other(old)),
    outcome(choice,old,bad))

def translation(+old: Nat, +bad: Bool, +value: List<&2,Nat>) ->
  {Model.run(old,bad,value) == G.eval(C.tree(),C.inputs(old,bad,value),S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(old,bad,value),S.Exact{}),S.Good{L.outcome(old,bad,L.number(value))},
    exact(S.Exact{},old,bad,value)) : {Model.run(old,bad,value) == _ : S.Value}
  L.update(old,bad,value)

def Safety.total(old,bad,value):
  +old = old
  +bad = bad
  +value = value
  (L.outcome(old,bad,L.number(value)),L.update(old,bad,value))
