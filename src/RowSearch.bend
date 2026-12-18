import Base
import ./RowWalk.bend as Walk
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./LAWS.bend as L
import ./RowRange.bend as D
import ./RowChoice.bend as Ch
import ./RowProjection.bend as X
import ./RowStep.bend as Step

def model(+xs: List<&2,List<&2,Nat>>, +x: Nat, i: Nat, e: G.Env) -> S.Value:
  Ch.reject(L.skip(x),L.find(x),L.scan(1n+S.rows(xs),e,S.word(i)))

def captured(+xs: List<&2,List<&2,Nat>>, +x: Nat, i: Nat, e: G.Env, p: S.Policy) -> S.Value:
  Ch.reject(L.skip(x),L.find(x),Walk.eval(1n+S.rows(xs),e,S.word(i),p))

def machine(+xs: List<&2,List<&2,Nat>>, limit: Nat, +x: Nat, i: Nat, p: S.Policy) -> S.Value:
  Ch.reject(L.skip(x),L.find(x),D.run(1n+S.rows(xs),p,L.signed(),i,L.end(xs,limit),xs,L.find(x)))

def matched(+xs: List<&2,List<&2,Nat>>, +x: Nat, +i: Nat, +e: G.Env) ->
  {model(xs,x,i,e) == captured(xs,x,i,e,S.Exact{}) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +v = S.word(i)
  %Equal.sym(S.Value,Walk.eval(n,e,v,S.Exact{}),L.scan(n,e,v),X.translate(n,e,v)) :
    {model(xs,x,i,e) == Ch.reject(L.skip(x),L.find(x),_) : S.Value} {==}

def flag(+a: S.Value, +b: S.Value, eq: {a == b : S.Value}) ->
  {S.predicate(a) == S.predicate(b) : Maybe<&2,Bool>}:
  %eq : {S.predicate(a) == S.predicate(_) : Maybe<&2,Bool>} {==}

def source(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat, +e: G.Env, +p: S.Policy,
           +owner: {G.lookup(e,0n) == L.owner(xs,limit) : S.Value}, +key: {G.lookup(e,1n) == S.word(x) : S.Value}) ->
  {captured(xs,x,i,e,p) == machine(xs,limit,x,i,p) : S.Value}:
  %Step.forward(1n+S.rows(xs),p,xs,limit,x,i,e,owner,key) :
    {captured(xs,x,i,e,p) == Ch.reject(L.skip(x),L.find(x),_) : S.Value} {==}

def result(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat, +e: G.Env,
           +owner: {G.lookup(e,0n) == L.owner(xs,limit) : S.Value}, +key: {G.lookup(e,1n) == S.word(x) : S.Value},
           small: Z.Below(i,Z.weight(63n)), valid: D.admitted(L.end(xs,limit),xs)) ->
  {model(xs,x,i,e) == S.Good{Ch.answer(L.skip(x),i,L.end(xs,limit),xs,L.find(x))} : S.Value}:
  +answer : S.Value = S.Good{Ch.answer(L.skip(x),i,L.end(xs,limit),xs,L.find(x))}
  +raw = captured(xs,x,i,e,S.Exact{})
  +out = machine(xs,limit,x,i,S.Exact{})
  %Equal.sym(S.Value,model(xs,x,i,e),raw,matched(xs,x,i,e)) : {_ == answer : S.Value}
  %Equal.sym(S.Value,raw,out,source(xs,limit,x,i,e,S.Exact{},owner,key)) : {_ == answer : S.Value}
  Ch.total(L.skip(x),L.signed(),i,L.end(xs,limit),xs,L.find(x),small,valid)
