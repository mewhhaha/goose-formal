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
  [N.Case{0n,L.wasm_direct(),Nil{}},
   N.Case{1n,L.native(),[L.cc()]},
   N.Case{2n,L.aot(),[L.aot_x64(),L.wtime_aot(),L.wtime_aot_x64()]},
   N.Case{3n,L.aot_aarch64(),[L.wtime_aot_aarch64()]}]

def rest(bad: Bool) -> S.Atom:
  S.Field{17n,S.Bit{True{}},S.Field{42n,S.Bit{bad},S.Field{50n,L.quiet(),S.EmptyRecord{}}}}

def other(old: Nat) -> S.Atom:
  L.options(old,True{},L.diagnostic())

def outcome(+choice: Maybe<&2,Nat>, +old: Nat, +bad: Bool) ->
  {S.Good{N.outcome(choice,16n,rest(bad),other(old))} == S.Good{L.outcome(old,bad,choice)} : S.Value}:
  match choice:
    case Some{n}: {==}
    case None{}: {==}

def L.update(old,set,bad,value):
  +old = old
  +set = set
  +bad = bad
  +value = value
  +choice = L.number(value)
  Equal.trans(S.Value,Model.run(old,set,bad,value),S.Good{N.outcome(choice,16n,rest(bad),other(old))},S.Good{L.outcome(old,bad,choice)},
    N.exact(~called,~called_exact,cases(),S.Exact{},G.EmptyEnv{},value,16n,rest(bad),other(old)),
    outcome(choice,old,bad))

def exact(+p: S.Policy, +old: Nat, +set: Bool, +bad: Bool, +value: List<&2,Nat>) ->
  {G.eval(C.tree(),C.inputs(old,set,bad,value),p) == S.Good{L.outcome(old,bad,L.number(value))} : S.Value}:
  +choice = L.number(value)
  Equal.trans(S.Value,G.eval(C.tree(),C.inputs(old,set,bad,value),p),S.Good{N.outcome(choice,16n,rest(bad),other(old))},S.Good{L.outcome(old,bad,choice)},
    N.exact(~inlined,~inlined_exact,cases(),p,G.Bind{0n,S.Good{S.Field{16n,S.Word{old},rest(bad)}},C.inputs(old,set,bad,value)},value,16n,rest(bad),other(old)),
    outcome(choice,old,bad))

def translation(+old: Nat, +set: Bool, +bad: Bool, +value: List<&2,Nat>) ->
  {Model.run(old,set,bad,value) == G.eval(C.tree(),C.inputs(old,set,bad,value),S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(old,set,bad,value),S.Exact{}),S.Good{L.outcome(old,bad,L.number(value))},
    exact(S.Exact{},old,set,bad,value)) : {Model.run(old,set,bad,value) == _ : S.Value}
  L.update(old,set,bad,value)

def Safety.total(old,set,bad,value):
  +old = old
  +set = set
  +bad = bad
  +value = value
  (L.outcome(old,bad,L.number(value)),L.update(old,set,bad,value))
