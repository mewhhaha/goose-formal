import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Requires.bend as R
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./ClassPath.bend as H
import ./Cursor32.bend as D
import ./LinkedGuard.bend as J
import ./WalkAgreement.bend as A

def start(+zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +first = D.seed(xs,i,0n)
  S.seq(first,L.cursor(1n+S.rows(ys),L.inputs(zs,xs,ys,i),first))

def source(+zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(zs,xs,ys,i),p) == start(zs,xs,ys,i) : S.Value}:
  +first = D.seed(xs,i,0n)
  +env = L.inputs(zs,xs,ys,i)
  +fuel : Nat = 1n+S.rows(ys)
  %A.translate(fuel,env,first,p) :
    {G.eval(C.tree(),C.inputs(zs,xs,ys,i),p) == S.seq(first,_) : S.Value}
  {==}

def state(n: Nat, zs: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat, j: Nat) -> S.Value:
  L.cursor(n,L.inputs(zs,xs,ys,i),S.word(j))

def lookup(+valid: Bool, +frame: Nat, +next: Nat, f: @+v:S.Value -> S.Value) ->
  {S.choose(S.binary(S.SignedGe32{},S.Exact{},S.within(valid,S.word(frame)),S.word(0n)),
      S.bit(True{}),f(S.word(next))) ==
   S.within(valid,S.choose(S.bit(Cmp.is_ge(Z.compare32(frame,0n))),S.bit(True{}),f(S.word(next)))) : S.Value}:
  match valid:
    case True{}: {==}
    case False{}: {==}

def branch(+sign: Cmp, +inside: Bool, +zs: List<&2,List<&2,Nat>>, +root: Nat, +next: Nat,
           f: @+v:S.Value -> S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.choose(
     S.binary(S.SignedGe32{},S.Exact{},S.apply(~S.column,S.table(zs),S.apply(~S.pair,
       S.widen32(S.within(inside,S.word(root))),S.word(13n))),S.word(0n)),
     S.bit(True{}),S.bind(S.within(inside,S.word(next)),f)),S.bit(False{})) ==
   H.step(Cmp.is_lt(sign),inside,Nat.is_lt(D.wide(root),S.rows(zs)),H.hit(zs,D.wide(root)),f(S.word(next))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}:
      lookup(Nat.is_lt(D.wide(root),S.rows(zs)),D.value(zs,D.wide(root),13n),next,f)
    case GT{} True{}:
      lookup(Nat.is_lt(D.wide(root),S.rows(zs)),D.value(zs,D.wide(root),13n),next,f)

def link(n: Nat, +zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {state(n,zs,xs,ys,i,j) == L.scan(n,zs,ys,j) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +index = D.wide(j)
      +inside = Nat.is_lt(index,S.rows(ys))
      +root = D.value(ys,index,0n)
      +r = D.wide(root)
      +valid = Nat.is_lt(r,S.rows(zs))
      +next = D.value(ys,index,4n)
      %link(k,zs,xs,ys,i,next) :
        {state(1n+k,zs,xs,ys,i,j) == H.step(Cmp.is_lt(Z.compare(index,0n)),inside,valid,H.hit(zs,r),_) : S.Value}
      %J.zero(j) :
        {state(1n+k,zs,xs,ys,i,j) ==
         H.step(Cmp.is_lt(_),inside,valid,H.hit(zs,r),state(k,zs,xs,ys,i,next)) : S.Value}
      branch(Z.compare32(j,0n),inside,zs,root,next,+v => L.cursor(k,L.inputs(zs,xs,ys,i),v))

def read(+inside: Bool, +j: Nat, f: @+v:S.Value -> S.Value) ->
  {S.bind(S.within(inside,S.word(j)),f) == S.within(inside,f(S.word(j))) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def agreement(+zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {start(zs,xs,ys,i) == L.result(zs,xs,ys,i) : S.Value}:
  +fuel : Nat = 1n+S.rows(ys)
  +first = D.value(xs,i,0n)
  +inside = Nat.is_lt(i,S.rows(xs))
  %link(fuel,zs,xs,ys,i,first) :
    {start(zs,xs,ys,i) == S.within(inside,_) : S.Value}
  read(inside,first,+v => L.cursor(fuel,L.inputs(zs,xs,ys,i),v))

def total(+zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
          allowed: {G.eval(R.entry(),C.inputs(zs,xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  (&answer:Bool -> {Model.run(zs,xs,ys,i) == Some{answer} : Maybe<&2,Bool>}):
  %Equal.sym(S.Value,start(zs,xs,ys,i),L.result(zs,xs,ys,i),agreement(zs,xs,ys,i)) :
    (&answer:Bool -> {S.predicate(_) == Some{answer} : Maybe<&2,Bool>})
  H.accepted(Nat.is_lt(i,S.rows(xs)),D.value(xs,i,0n),zs,ys,allowed)
