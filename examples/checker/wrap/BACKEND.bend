import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Compiler.bend as T
import ./ConstantWrap.bend as R
import ./Goose.bend as G
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

def input(x: Nat, id: Nat) -> W.Locals:
  W.SetAt{1n,W.Long{id},W.SetAt{0n,W.Long{x},W.BaseLocals{}}}

def env(x: Nat, id: Nat) -> G.Env:
  G.Bind{1n,S.word(id),G.Bind{0n,S.word(x),G.EmptyEnv{}}}

def captured(+x: Nat, +id: Nat, +m: Nat) ->
  {G.eval(C.tree(),env(x,id),S.Modulo{m}) ==
   R.path(x,Model.callee0(S.word(id)),Model.callee1(S.word(id)),S.Modulo{m}) : S.Value}:
  {==}

# Only abstract the continuation after the first constant in the narrow
# path. The reconstructed code is checked against Target.code below.
def part(c: W.Code, k: Nat) -> W.Code:
  match c k:
    case W.Step{_,W.Step{_,W.Block{W.Step{_,W.Step{_,W.Block{a,W.Block{b,W.Step{_,tail}}}}},finish}}} 0n: a
    case W.Step{_,W.Step{_,W.Block{W.Step{_,W.Step{_,W.Block{a,W.Block{b,W.Step{_,tail}}}}},finish}}} 1n: b
    case W.Step{_,W.Step{_,W.Block{W.Step{_,W.Step{_,W.Block{a,W.Block{b,W.Step{_,tail}}}}},finish}}} 2n: tail
    case W.Step{_,W.Step{_,W.Block{W.Step{_,W.Step{_,W.Block{a,W.Block{b,W.Step{_,tail}}}}},finish}}} 3n: finish
    case _ _: W.End{}

def program(tail: W.Code) -> W.Code:
  a = part(Target.code(),0n)
  b = part(Target.code(),1n)
  finish = part(Target.code(),3n)
  body : W.Code = W.Block{a,W.Block{b,W.Step{W.Const64{1n},tail}}}
  W.Step{W.ReadSP{},W.Step{W.Set{8n},W.Block{W.Step{W.Get{1n},W.Step{W.Set{4n},body}},finish}}}

def code() -> {Target.code() == program(part(Target.code(),2n)) : W.Code}:
  {==}

def run(+x: Nat, +id: Nat, n: Nat, tail: W.Code, +m: Nat) -> S.Value:
  ls : W.Locals = W.SetAt{3n,W.Long{n},W.SetAt{4n,W.Long{id},W.SetAt{8n,W.Saved{},input(x,id)}}}
  start : W.Flow = W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}
  inner = W.exec(W.Step{W.Const64{1n},tail},start,m)
  W.observe(W.exec(part(Target.code(),3n),W.leave(inner),m))

def decision(+x: Nat, id: Nat, +n: Nat, tail: W.Code, m: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(n,64n))),run(x,id,n,tail,m),S.word(x))

def dispatch(+id: Nat, +x: Nat, +tail: W.Code, +m: Nat) ->
  {W.run(program(tail),input(x,id),m) == decision(x,id,T.bits(T.primitive(id)),tail,m) : S.Value}:
  match id:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n: {==}
    case 11n: {==}
    case 12n+rest: {==}

def low(+n: Nat, x: Nat) -> Nat:
  B.masked(64n,x,S.difference(64n,R.power(n),1n))

def sign(n: Nat) -> Nat:
  R.power(S.difference(64n,n,1n))

def numeric(+x: Nat, +n: Nat, u: Bool) -> S.Value:
  +lo = low(n,x)
  mask = S.difference(64n,R.power(n),1n)
  hi = B.word_or(64n,lo,B.xor_negative(mask,0n))
  S.choose(S.bit(u),S.word(lo),S.choose(S.bit(Nat.is_eq(B.masked(64n,lo,sign(n)),0n)),S.word(lo),S.word(hi)))

def computed(+id: Nat, +x: Nat, +n: Nat, +m: Nat) ->
  {run(x,id,n,part(Target.code(),2n),m) == numeric(x,n,T.unsigned(T.primitive(id))) : S.Value}:
  match id:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n: {==}
    case 11n: {==}
    case 12n+rest: {==}

def order(+u: Bool, +zero: Bool, +lo: Nat, +hi: Nat) ->
  {S.choose(S.bit(u),S.word(lo),S.choose(S.bit(zero),S.word(lo),S.word(hi))) ==
   R.check(u,Bool.not(zero),lo,hi) : S.Value}:
  match u zero:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def arithmetic(+x: Nat, +n: Nat, +u: Bool, +m: Nat) ->
  {numeric(x,n,u) == R.formula(n,x,u,S.Modulo{m}) : S.Value}:
  +mval = S.difference(64n,R.power(n),1n)
  +lo = low(n,x)
  %R.unroll(x,u,mval,sign(n)) : {numeric(x,n,u) == _ : S.Value}
  order(u,Nat.is_eq(B.masked(64n,lo,sign(n)),0n),lo,B.word_or(64n,lo,B.xor_negative(mval,0n)))

def exit(+o: Cmp, +x: Nat, +a: S.Value, +b: S.Value, eq: {a == b : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(o)),a,S.word(x)) == S.choose(S.bit(Cmp.is_ge(o)),S.word(x),b) : S.Value}:
  match o:
    case LT{}: eq
    case EQ{}: {==}
    case GT{}: {==}

def result(+x: Nat, +id: Nat, +n: Nat, +u: Bool, +m: Nat,
           same: {run(x,id,n,part(Target.code(),2n),m) == numeric(x,n,u) : S.Value}) ->
  {decision(x,id,n,part(Target.code(),2n),m) == R.path(x,S.word(n),S.bit(u),S.Modulo{m}) : S.Value}:
  exit(Z.compare(n,64n),x,run(x,id,n,part(Target.code(),2n),m),R.formula(n,x,u,S.Modulo{m}),
    %Equal.sym(S.Value,run(x,id,n,part(Target.code(),2n),m),numeric(x,n,u),same) :
      {_ == R.formula(n,x,u,S.Modulo{m}) : S.Value}
    arithmetic(x,n,u,m))

def bits(+id: Nat) -> {Model.callee0(S.word(id)) == S.word(T.bits(T.primitive(id))) : S.Value}:
  match id:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n: {==}
    case 11n: {==}
    case 12n+rest: {==}

def unsigned(+id: Nat) -> {Model.callee1(S.word(id)) == S.bit(T.unsigned(T.primitive(id))) : S.Value}:
  match id:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n: {==}
    case 11n: {==}
    case 12n+rest: {==}

def agreement(+x: Nat, +id: Nat, +m: Nat) ->
  {W.run(Target.code(),input(x,id),m) == G.eval(C.tree(),env(x,id),S.Modulo{m}) : S.Value}:
  +n = T.bits(T.primitive(id))
  +u = T.unsigned(T.primitive(id))
  +a = Model.callee0(S.word(id))
  +b = Model.callee1(S.word(id))
  +tail = part(Target.code(),2n)
  +goal = R.path(x,a,b,S.Modulo{m})
  %Equal.sym(S.Value,G.eval(C.tree(),env(x,id),S.Modulo{m}),goal,captured(x,id,m)) :
    {W.run(Target.code(),input(x,id),m) == _ : S.Value}
  %Equal.sym(W.Code,Target.code(),program(tail),code()) :
    {W.run(_,input(x,id),m) == goal : S.Value}
  %Equal.sym(S.Value,W.run(program(tail),input(x,id),m),decision(x,id,n,tail,m),dispatch(id,x,tail,m)) :
    {_ == goal : S.Value}
  %Equal.sym(S.Value,a,S.word(n),bits(id)) :
    {decision(x,id,n,tail,m) == R.path(x,_,b,S.Modulo{m}) : S.Value}
  %Equal.sym(S.Value,b,S.bit(u),unsigned(id)) :
    {decision(x,id,n,tail,m) == R.path(x,S.word(n),_,S.Modulo{m}) : S.Value}
  result(x,id,n,u,m,computed(id,x,n,m))

def words(+x: Nat, +id: Nat) ->
  {Target.inputs(x,id) == input(S.bits64(x),S.bits64(id)) : W.Locals}:
  {==}

def args(+x: Nat, +id: Nat) ->
  {C.inputs(x,id) == env(S.bits64(x),S.bits64(id)) : G.Env}:
  {==}

def Target.execution(x,id,m):
  +x = x
  +id = id
  +m = m
  +a = input(S.bits64(x),S.bits64(id))
  +b = env(S.bits64(x),S.bits64(id))
  %Equal.sym(W.Locals,Target.inputs(x,id),a,words(x,id)) :
    {W.run(Target.code(),_,m) == G.eval(C.tree(),C.inputs(x,id),S.Modulo{m}) : S.Value}
  %Equal.sym(G.Env,C.inputs(x,id),b,args(x,id)) :
    {W.run(Target.code(),a,m) == G.eval(C.tree(),_,S.Modulo{m}) : S.Value}
  agreement(S.bits64(x),S.bits64(id),m)
