import Base
import ./Capture.bend as C
import ./ComponentCases.bend as E
import ./ComponentRoot.bend as P
import ./FrameCases.bend as O
import ./FrameRule.bend as R
import ./Goose.bend as G
import ./LAWS.bend as Laws
import ./Model.bend as M
import ./RegionCache.bend as W
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as U

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +v = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  +r = P.result(U.Plain{S.Exact{}},xs,ys,S.bits64(id))
  Equal.trans(S.Value,M.run(xs,ys,id),r,v,P.model(xs,ys,id),Equal.sym(S.Value,v,r,P.source(S.Exact{},xs,ys,id)))

def Laws.component(xs,ys,id):
  P.model(xs,ys,id)

# One case of the rule at a time. The tests stay variables.
def ten(+a: Bool,+b: Bool,+c: Bool,+w: W.Reply,+r: W.Reply,sign: {a == True{} : Bool},inside: {b == True{} : Bool},kind: {c == True{} : Bool}) ->
  {Bool.pick(W.Reply,a,Bool.pick(W.Reply,b,Bool.pick(W.Reply,c,w,r),W.Failed{}),r) == w : W.Reply}:
  %Equal.sym(Bool,a,True{},sign) : {Bool.pick(W.Reply,_,Bool.pick(W.Reply,b,Bool.pick(W.Reply,c,w,r),W.Failed{}),r) == w : W.Reply}
  %Equal.sym(Bool,b,True{},inside) : {Bool.pick(W.Reply,_,Bool.pick(W.Reply,c,w,r),W.Failed{}) == w : W.Reply}
  %Equal.sym(Bool,c,True{},kind) : {Bool.pick(W.Reply,_,w,r) == w : W.Reply}
  {==}

def either(a: Bool,+r: W.Reply) -> {Bool.pick(W.Reply,a,r,r) == r : W.Reply}:
  match a:
    case False{}: {==}
    case True{}: {==}

def same(+a: Bool,+b: Bool,+c: Bool,+w: W.Reply,+r: W.Reply,inside: {b == True{} : Bool},kind: {c == False{} : Bool}) ->
  {Bool.pick(W.Reply,a,Bool.pick(W.Reply,b,Bool.pick(W.Reply,c,w,r),W.Failed{}),r) == r : W.Reply}:
  %Equal.sym(Bool,b,True{},inside) : {Bool.pick(W.Reply,a,Bool.pick(W.Reply,_,Bool.pick(W.Reply,c,w,r),W.Failed{}),r) == r : W.Reply}
  %Equal.sym(Bool,c,False{},kind) : {Bool.pick(W.Reply,a,Bool.pick(W.Reply,_,w,r),r) == r : W.Reply}
  either(a,r)

def below(+a: Bool,+w: W.Reply,+r: W.Reply,sign: {a == False{} : Bool}) -> {Bool.pick(W.Reply,a,w,r) == r : W.Reply}:
  %Equal.sym(Bool,a,False{},sign) : {Bool.pick(W.Reply,_,w,r) == r : W.Reply}
  {==}

def valued(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+r: W.Reply,
           by: {P.reply(U.Plain{S.Exact{}},xs,ys,S.bits64(id)) == r : W.Reply}) -> {M.run(xs,ys,id) == W.value(xs,r) : S.Value}:
  %by : {M.run(xs,ys,id) == W.value(xs,_) : S.Value}
  P.model(xs,ys,id)

def Laws.encoded(xs,ys,id,sign,inside,kind):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  valued(xs,ys,id,W.Width{10n,ys},
    ten(D.nonnegative(i),Nat.is_lt(i,S.rows(ys)),R.encoded(S.row_at(ys,i)),W.Width{10n,ys},O.reply(U.Plain{S.Exact{}},xs,ys,i),sign,inside,kind))

def Laws.framed(xs,ys,id,inside,kind):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +r = O.reply(U.Plain{S.Exact{}},xs,ys,i)
  valued(xs,ys,id,r,same(D.nonnegative(i),Nat.is_lt(i,S.rows(ys)),R.encoded(S.row_at(ys,i)),W.Width{10n,ys},r,inside,kind))

def Laws.negative(xs,ys,id,sign):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +r = O.reply(U.Plain{S.Exact{}},xs,ys,i)
  valued(xs,ys,id,r,below(D.nonnegative(i),
    Bool.pick(W.Reply,Nat.is_lt(i,S.rows(ys)),Bool.pick(W.Reply,R.encoded(S.row_at(ys,i)),W.Width{10n,ys},r),W.Failed{}),r,sign))

def Laws.succeeds(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  +ok = ok
  +i = S.bits64(id)
  O.observe(xs,ys,E.bound(xs,ys,i),M.run(xs,ys,id),P.reply(U.Plain{S.Exact{}},xs,ys,i),
    E.total(xs,ys,i,E.listed(xs,ys,id,E.entered(xs,ys,id,ok)),E.accepted(xs,ys,id,E.entered(xs,ys,id,ok))),P.model(xs,ys,id))

def answer(+xs: List<&2,List<&2,Nat>>,+n: Nat,+v: S.Value,good: O.Output(xs,n,v)) -> (&a:S.Atom -> {v == S.Good{a} : S.Value}):
  (+w,+zs,same,_) = good
  (S.Pair{S.Word{w},D.record(xs,zs)},same)

def Safety.total(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  answer(xs,E.bound(xs,ys,S.bits64(id)),M.run(xs,ys,id),Laws.succeeds(xs,ys,id,ok))

def Safety.satisfiable():
  ([],[[3n]],0n,{==})
