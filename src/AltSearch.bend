import Base
import ./Bounds.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Requires.bend as R
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Sentinel.bend as N
import ./Cursor32.bend as D
import ./LinkedGuard.bend as J
import ./WalkAgreement.bend as A

def start(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +first = D.seed(xs,i,0n)
  S.seq(first,L.cursor(1n+S.rows(ys),L.inputs(xs,ys,i),first))

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == start(xs,ys,i) : S.Value}:
  +first = D.seed(xs,i,0n)
  +env = L.inputs(xs,ys,i)
  +fuel : Nat = 1n+S.rows(ys)
  %A.translate(fuel,env,first,p) :
    {G.eval(C.tree(),C.inputs(xs,ys,i),p) == S.seq(first,_) : S.Value}
  {==}

def state(n: Nat, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat, j: Nat) -> S.Value:
  L.cursor(n,L.inputs(xs,ys,i),S.word(j))

def branch(+sign: Cmp, +inside: Bool, +k: Nat, +next: Nat, f: @+v:S.Value -> S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.choose(
    S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(k)),S.word(0n)),S.bit(True{}),
    S.bind(S.within(inside,S.word(next)),f)),S.bit(False{})) ==
    N.step(Cmp.is_lt(sign),inside,Nat.is_ne(k,0n),S.bit(True{}),S.bit(False{}),f(S.word(next))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: {==}
    case GT{} True{}: {==}

def link(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {state(n,xs,ys,i,j) == L.scan(n,ys,j) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +index = D.wide(j)
      +inside = Nat.is_lt(index,S.rows(ys))
      +key = D.value(ys,index,L.key())
      +next = D.value(ys,index,4n)
      %link(k,xs,ys,i,next) :
        {state(1n+k,xs,ys,i,j) ==
         N.step(Cmp.is_lt(Z.compare(index,0n)),inside,Nat.is_ne(key,0n),S.bit(True{}),S.bit(False{}),_) : S.Value}
      %J.zero(j) :
        {state(1n+k,xs,ys,i,j) ==
         N.step(Cmp.is_lt(_),inside,Nat.is_ne(key,0n),S.bit(True{}),S.bit(False{}),state(k,xs,ys,i,next)) : S.Value}
      branch(Z.compare32(j,0n),inside,key,next,+v => L.cursor(k,L.inputs(xs,ys,i),v))

def read(+inside: Bool, +j: Nat, f: @+v:S.Value -> S.Value) ->
  {S.bind(S.within(inside,S.word(j)),f) == S.within(inside,f(S.word(j))) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def agreement(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {start(xs,ys,i) == L.result(xs,ys,i) : S.Value}:
  +fuel : Nat = 1n+S.rows(ys)
  +first = D.value(xs,i,0n)
  +inside = Nat.is_lt(i,S.rows(xs))
  %link(fuel,xs,ys,i,first) :
    {start(xs,ys,i) == S.within(inside,_) : S.Value}
  read(inside,first,+v => L.cursor(fuel,L.inputs(xs,ys,i),v))

def output(+b: Bool) ->
  {S.predicate(S.choose(S.bit(b),S.bit(True{}),S.bit(False{}))) == Some{b} : Maybe<&2,Bool>}:
  match b:
    case True{}: {==}
    case False{}: {==}

def complete(+end: S.Value, +result: S.Value, +inside: Bool, valid: B.Truth(inside),
             witness: N.Together(end,result,S.bit(True{}),S.bit(False{}))) ->
  (&answer:Bool -> {S.predicate(S.within(inside,result)) == Some{answer} : Maybe<&2,Bool>}):
  match inside:
    case False{}: match valid:
    case True{}:
      (j,b,neg,done,eq) = witness
      +out : Bool = b
      +ok : {S.predicate(result) == Some{out} : Maybe<&2,Bool>} =
        %Equal.sym(S.Value,result,S.choose(S.bit(out),S.bit(True{}),S.bit(False{})),eq) :
          {S.predicate(_) == Some{out} : Maybe<&2,Bool>}
        output(out)
      (out,ok)

def permitted(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
              valid: B.Truth(Nat.is_lt(i,S.rows(xs))) & B.Truth(D.path(ys,4n,D.value(xs,i,0n)))) ->
  (&answer:Bool -> {S.predicate(L.result(xs,ys,i)) == Some{answer} : Maybe<&2,Bool>}):
  (inside,chain) = valid
  +first = D.value(xs,i,0n)
  +fuel : Nat = 1n+S.rows(ys)
  complete(S.follow(fuel,ys,4n,True{},S.Always{},D.wide(first)),L.scan(fuel,ys,first),Nat.is_lt(i,S.rows(xs)),inside,
    N.finite(~L.hit,fuel,ys,Nil{},4n,True{},Nil{},D.wide(first),S.bit(True{}),S.bit(False{}),chain))

def total(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
          allowed: {G.eval(R.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  (&answer:Bool -> {Model.run(xs,ys,i) == Some{answer} : Maybe<&2,Bool>}):
  %Equal.sym(S.Value,start(xs,ys,i),L.result(xs,ys,i),agreement(xs,ys,i)) :
    (&answer:Bool -> {S.predicate(_) == Some{answer} : Maybe<&2,Bool>})
  permitted(xs,ys,i,D.accepted(Nat.is_lt(i,S.rows(xs)),D.value(xs,i,0n),ys,4n,allowed))
