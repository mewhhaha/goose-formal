import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as R
import ./Token.bend as T
import ./Model.bend as M

def ge(a: Nat) -> Bool:
  Cmp.is_ge(Z.compare(a,0n))

def valid(+a: Nat) -> S.Value:
  S.choose(S.bit(Nat.is_gt(a,0n)),S.bit(Nat.is_le(a,64n)),S.bit(False{}))

def full(a: Nat,b: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},valid(a),valid(b))

def permitted(a: Nat,b: Nat,safe: Bool) -> S.Value:
  S.choose(S.bit(safe),S.bit(True{}),full(a,b))

def enough(+a: Nat,+b: Nat,safe: Bool) -> S.Value:
  S.choose(S.bit(ge(a)),S.choose(S.bit(ge(b)),permitted(a,b,safe),S.bit(False{})),S.bit(False{}))

def entry(xs: List<&2,Nat>,ys: List<&2,Nat>,limit: Nat) -> S.Value:
  G.eval(R.entry(),C.inputs(xs,ys,limit),S.Exact{})

def safe(limit: Nat) -> Bool:
  S.safe(S.Plus{},63n,S.bits64(limit),1n)

def guard(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+limit: Nat) ->
  {entry(xs,ys,limit) == enough(S.count(xs),S.count(ys),safe(limit)) : S.Value}:
  {==}

def Accept(+x: Bool,+v: S.Value) -> Type:
  {x == True{} : Bool} & {v == S.bit(True{}) : S.Value}

def acceptable(+x: Bool,+v: S.Value,+ok: {S.choose(S.bit(x),v,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  Accept(x,v):
  match x:
    case True{}: ({==},ok)
    case False{}: Empty.absurd(Accept(False{},v),T.yes(S.bit(False{}),ok))

def Allowed(+a: Nat,+b: Nat,s: Bool) -> Type:
  {ge(a) == True{} : Bool} & {ge(b) == True{} : Bool} & {permitted(a,b,s) == S.bit(True{}) : S.Value}

def combine(+a: Nat,+b: Nat,+s: Bool,x: {ge(a) == True{} : Bool},rest: Accept(ge(b),permitted(a,b,s))) -> Allowed(a,b,s):
  (y,yes) = rest
  (x,(y,yes))

def lift(+a: Nat,+b: Nat,+s: Bool,
  ok: Accept(ge(a),S.choose(S.bit(ge(b)),permitted(a,b,s),S.bit(False{})))) -> Allowed(a,b,s):
  (x,more) = ok
  combine(a,b,s,x,acceptable(ge(b),permitted(a,b,s),more))

def allowed(+a: Nat,+b: Nat,+s: Bool,ok: {enough(a,b,s) == S.bit(True{}) : S.Value}) -> Allowed(a,b,s):
  lift(a,b,s,acceptable(ge(a),S.choose(S.bit(ge(b)),permitted(a,b,s),S.bit(False{})),ok))

def sure(+a: Nat,+b: Nat,+s: Bool,ok: Allowed(a,b,s)) -> {permitted(a,b,s) == S.bit(True{}) : S.Value}:
  (_,(_,yes)) = ok
  yes

def selected(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+limit: Nat,
             +ok: {entry(xs,ys,limit) == S.bit(True{}) : S.Value}) ->
  Allowed(S.count(xs),S.count(ys),safe(limit)):
  allowed(S.count(xs),S.count(ys),safe(limit),
    %guard(xs,ys,limit) : {_ == S.bit(True{}) : S.Value} ok)

def first(a: Nat,b: Nat,+s: Bool,
          miss: {full(a,b) == S.bit(False{}) : S.Value},
          ok: {permitted(a,b,s) == S.bit(True{}) : S.Value}) -> {s == True{} : Bool}:
  match s:
    case True{}: {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool},T.yes(S.bit(False{}),
        %miss : {_ == S.bit(True{}) : S.Value} ok))

def either(test: Bool) -> {S.binary(S.And{},S.Exact{},S.bit(test),S.bit(False{})) == S.bit(False{}) : S.Value}:
  match test:
    case True{}: {==}
    case False{}: {==}

def right_empty(a: Nat) -> {full(a,0n) == S.bit(False{}) : S.Value}:
  match a:
    case 0n: {==}
    case 1n+n: either(Nat.is_le(1n+n,64n))

def result(limit: Nat) -> S.Value:
  S.word(S.sum(64n,S.bits64(limit),1n))

def left(+ys: List<&2,Nat>,+limit: Nat,ok: {entry(Nil{},ys,limit) == S.bit(True{}) : S.Value}) ->
  {M.run(Nil{},ys,limit) == result(limit) : S.Value}:
  chosen = sure(0n,S.count(ys),safe(limit),selected(Nil{},ys,limit,ok))
  %Equal.sym(Bool,safe(limit),True{},first(0n,S.count(ys),safe(limit),{==},chosen)) :
    {S.checked(_,S.sum(64n,S.bits64(limit),1n)) == result(limit) : S.Value}
  {==}

def right(+x: Nat,+xs: List<&2,Nat>,+limit: Nat,ok: {entry(x <> xs,Nil{},limit) == S.bit(True{}) : S.Value}) ->
  {M.run(x <> xs,Nil{},limit) == result(limit) : S.Value}:
  +a : Nat = 1n+S.count(xs)
  chosen = sure(a,0n,safe(limit),selected(x <> xs,Nil{},limit,ok))
  %Equal.sym(Bool,safe(limit),True{},first(a,0n,safe(limit),right_empty(a),chosen)) :
    {S.checked(_,S.sum(64n,S.bits64(limit),1n)) == result(limit) : S.Value}
  {==}

def witness() -> {entry(Nil{},Nil{},0n) == S.bit(True{}) : S.Value}: {==}

# A maximum-size in-domain pair does not require the sentinel to fit.
# Empty and oversized inputs do.
def both_maximum(ok: Bool) -> {permitted(64n,64n,ok) == S.bit(True{}) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def size(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+limit: Nat,+a: Nat,+b: Nat,
         left: {S.count(xs) == a : Nat},right: {S.count(ys) == b : Nat}) ->
  {entry(xs,ys,limit) == enough(a,b,safe(limit)) : S.Value}:
  %left : {entry(xs,ys,limit) == enough(_,b,safe(limit)) : S.Value}
  %right : {entry(xs,ys,limit) == enough(S.count(xs),_,safe(limit)) : S.Value}
  guard(xs,ys,limit)

def maximum(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+limit: Nat,
            left: {S.count(xs) == 64n : Nat},right: {S.count(ys) == 64n : Nat}) ->
  {entry(xs,ys,limit) == S.bit(True{}) : S.Value}:
  %Equal.sym(S.Value,entry(xs,ys,limit),enough(64n,64n,safe(limit)),size(xs,ys,limit,64n,64n,left,right)) :
    {_ == S.bit(True{}) : S.Value}
  both_maximum(safe(limit))

def empty_overflow(+limit: Nat,bad: {safe(limit) == False{} : Bool}) ->
  {entry(Nil{},Nil{},limit) == S.bit(False{}) : S.Value}:
  %Equal.sym(S.Value,entry(Nil{},Nil{},limit),enough(0n,0n,safe(limit)),guard(Nil{},Nil{},limit)) :
    {_ == S.bit(False{}) : S.Value}
  %Equal.sym(Bool,safe(limit),False{},bad) : {enough(0n,0n,_) == S.bit(False{}) : S.Value}
  {==}

def oversized_overflow(+xs: List<&2,Nat>,+y: Nat,+limit: Nat,
                       left: {S.count(xs) == 65n : Nat},bad: {safe(limit) == False{} : Bool}) ->
  {entry(xs,[y],limit) == S.bit(False{}) : S.Value}:
  %Equal.sym(S.Value,entry(xs,[y],limit),enough(65n,1n,safe(limit)),size(xs,[y],limit,65n,1n,left,{==})) :
    {_ == S.bit(False{}) : S.Value}
  %Equal.sym(Bool,safe(limit),False{},bad) : {enough(65n,1n,_) == S.bit(False{}) : S.Value}
  {==}
