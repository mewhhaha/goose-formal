import Base
import ./ByteMatch.bend as B
import ./Each.bend as E
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Sequence.bend as Q

def test(+xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {Model.callee0(S.view(xs),S.view(ys)) == S.bit(Q.equal(xs,ys)) : S.Value}:
  +x = S.view(xs)
  +y = S.view(ys)
  Equal.trans(S.Value,Model.callee0(x,y),E.plain(x,y),S.bit(Q.equal(xs,ys)),
    E.shallow(~Model.traverse1,~(+a => +b => +i => {==}),~(+n => +a => +b => +i => {==}),x,y),
    B.exact(xs,ys))

def branch(+b: Bool, +yes: List<&2,Nat>, +no: List<&2,Nat>) ->
  {S.choose(S.bit(b),S.view(yes),S.view(no)) == S.view(Bool.pick(List<&2,Nat>,b,yes,no)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def step(+b: Bool, +condition: S.Value, +tail: S.Value, +value: List<&2,Nat>, +rest: List<&2,Nat>,
         compared: {condition == S.bit(b) : S.Value}, later: {tail == S.view(rest) : S.Value}) ->
  {S.choose(condition,S.view(value),tail) == S.view(Bool.pick(List<&2,Nat>,b,value,rest)) : S.Value}:
  +answer = S.view(Bool.pick(List<&2,Nat>,b,value,rest))
  %Equal.sym(S.Value,condition,S.bit(b),compared) : {S.choose(_,S.view(value),tail) == answer : S.Value}
  %Equal.sym(S.Value,tail,S.view(rest),later) : {S.choose(S.bit(b),S.view(value),_) == answer : S.Value}
  branch(b,value,rest)

def check(+xs: List<&2,Nat>, +key: List<&2,Nat>, deep: Bool, +p: S.Policy) -> S.Value:
  match deep:
    case True{}: E.deep(~1n,p,S.view(xs),S.view(key),C.inputs(xs))
    case False{}: Model.callee0(S.view(xs),S.view(key))

def compared(+xs: List<&2,Nat>, +key: List<&2,Nat>, +deep: Bool, +p: S.Policy) ->
  {check(xs,key,deep,p) == S.bit(Q.equal(xs,key)) : S.Value}:
  match deep:
    case True{}: B.literal(p,xs,key,C.inputs(xs))
    case False{}: test(xs,key)

def run(+xs: List<&2,Nat>, rules: List<&2,L.Rule>, +deep: Bool, +p: S.Policy) -> S.Value:
  match rules:
    case Nil{}: S.view(Nil{})
    case L.Rename{key,value} <> rest:
      S.choose(check(xs,key,deep,p),S.view(value),run(xs,rest,deep,p))

def exact(+xs: List<&2,Nat>, rules: List<&2,L.Rule>, +deep: Bool, +p: S.Policy) ->
  {run(xs,rules,deep,p) == S.view(L.lookup(xs,rules)) : S.Value}:
  match rules:
    case Nil{}: {==}
    case L.Rename{+key,value} <> +rest:
      step(Q.equal(xs,key),check(xs,key,deep,p),run(xs,rest,deep,p),value,L.lookup(xs,rest),
        compared(xs,key,deep,p),exact(xs,rest,deep,p))

def L.exact_text(xs):
  exact(xs,L.rules(),False{},S.Exact{})

def captured(+xs: List<&2,Nat>, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs),p) == S.view(L.lookup(xs,L.rules())) : S.Value}:
  exact(xs,L.rules(),True{},p)

def translation(+xs: List<&2,Nat>) ->
  {Model.run(xs) == G.eval(C.tree(),C.inputs(xs),S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs),S.Exact{}),S.view(L.lookup(xs,L.rules())),captured(xs,S.Exact{})) :
    {Model.run(xs) == _ : S.Value}
  L.exact_text(xs)

def Safety.total(xs):
  +xs = xs
  +answer = L.lookup(xs,L.rules())
  (S.View{0n,S.count(answer),answer},L.exact_text(xs))
