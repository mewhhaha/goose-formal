import Base
import ./Capture.bend as C
import ./CursorMatch.bend as M
import ./Each.bend as E
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S

def end(p: S.Policy, v: Nat, n: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},p,S.word(v),S.word(n))

def model(+text: List<&2,Nat>, +v: Nat, +literal: List<&2,Nat>) -> S.Value:
  Model.fn421171(S.view(text),S.word(v),S.view(literal))

def meaning(+text: List<&2,Nat>, +v: Nat, +literal: List<&2,Nat>) -> S.Value:
  M.source(S.Exact{},text,v,end(S.Exact{},v,S.count(literal)),literal)

# The cursor stays an open word until the last step.
def compared(+text: List<&2,Nat>, +v: Nat, +literal: List<&2,Nat>) ->
  {model(text,v,literal) == meaning(text,v,literal) : S.Value}:
  +s = end(S.Exact{},v,S.count(literal))
  +a = M.window(text,v,s)
  +b = S.view(literal)
  %E.shallow(~Model.traverse1,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),a,b) :
    {model(text,v,literal) == M.body(v,s,M.beyond(S.Exact{},s,text),_) : S.Value}
  {==}

def words(v: Nat, +text: List<&2,Nat>, +literal: List<&2,Nat>) -> G.Env:
  G.Bind{2n,S.view(literal),G.Bind{1n,S.word(v),G.Bind{0n,S.view(text),G.EmptyEnv{}}}}

# The traversal takes its length from the unchecked sum. When the check
# fails, the first test has already faulted.
def walked(+ok: Bool, +s: Nat, +text: List<&2,Nat>, +v: Nat, +literal: List<&2,Nat>) -> S.Value:
  +end : S.Value = S.checked(ok,s)
  +a = M.window(text,v,end)
  +b = S.view(literal)
  loop = G.iteration(M.window(text,v,S.word(s)),3n,5n,6n,5n,E.compare(~3n),G.Return{G.Boolean{True{}}})
  M.body(v,end,M.beyond(S.Exact{},end,text),
    E.condition(a,b,G.execute(loop,E.frame(~3n,a,b,words(v,text,literal)),S.Exact{})))

def guarded(+ok: Bool, +s: Nat, +text: List<&2,Nat>, +v: Nat, +literal: List<&2,Nat>) ->
  {walked(ok,s,text,v,literal) == M.source(S.Exact{},text,v,S.checked(ok,s),literal) : S.Value}:
  match ok:
    case True{}:
      +a = M.window(text,v,S.word(s))
      %E.call(~3n,~(+q => +k => +i => +e => E.proof(~3n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
          ~(+q => +lo => +m => +data => +y => +e => ({==},{==},{==})),S.Exact{},a,S.view(literal),
          words(v,text,literal),M.input(True{},text,v,s)) :
        {walked(True{},s,text,v,literal) == M.body(v,S.word(s),M.beyond(S.Exact{},S.word(s),text),_) : S.Value}
      {==}
    case False{}:
      {==}

def evaluated(+text: List<&2,Nat>, +v: Nat, +literal: List<&2,Nat>) ->
  {G.eval(C.tree(),words(v,text,literal),S.Exact{}) == meaning(text,v,literal) : S.Value}:
  +n = S.count(literal)
  %guarded(S.safe(S.Plus{},63n,v,n),S.sum(64n,v,n),text,v,literal) :
    {G.eval(C.tree(),words(v,text,literal),S.Exact{}) == _ : S.Value}
  {==}

def translated(+text: List<&2,Nat>, +v: Nat, +literal: List<&2,Nat>) ->
  {model(text,v,literal) == G.eval(C.tree(),words(v,text,literal),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,model(text,v,literal),meaning(text,v,literal),G.eval(C.tree(),words(v,text,literal),S.Exact{}),
    compared(text,v,literal),
    Equal.sym(S.Value,G.eval(C.tree(),words(v,text,literal),S.Exact{}),meaning(text,v,literal),evaluated(text,v,literal)))

def translation(+text: List<&2,Nat>, pos: Nat, +literal: List<&2,Nat>) ->
  {Model.run(text,pos,literal) == G.eval(C.tree(),C.inputs(text,pos,literal),S.Exact{}) : S.Value}:
  translated(text,S.bits64(pos),literal)

def held(+text: List<&2,Nat>, +v: Nat, +literal: List<&2,Nat>, ok: M.Admitted(v,S.count(literal))) ->
  {model(text,v,literal) == S.Good{M.result(text,v,literal)} : S.Value}:
  Equal.trans(S.Value,model(text,v,literal),meaning(text,v,literal),S.Good{M.result(text,v,literal)},
    compared(text,v,literal),M.total(text,v,literal,ok))

def L.expect(text,pos,literal,allowed):
  held(text,S.bits64(pos),literal,allowed)

def Safety.total(text,pos,literal,allowed):
  (M.result(text,S.bits64(pos),literal),L.expect(text,pos,literal,allowed))

def Safety.satisfiable():
  ([7n,8n],(1n,([8n],{==})))
