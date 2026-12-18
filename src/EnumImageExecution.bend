import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./ImageTypeRule.bend as X
import ./ImageTypePublish.bend as Pub
import ./ImageTypeCache.bend as Cache
import ./ImageTypeExpr.bend as E
import ./ImageTypeDispatch.bend as Tag
import ./EnumImageSource.bend as Source
import ./EnumImageCode.bend as B
import ./EnumImageReturn.bend as Return

def pick(+ys: List<&2,List<&2,Nat>>,out: Bool,inside: Bool,en: Bool,r: X.Reply) -> X.Reply:
  +no : X.Reply = X.Flagged{False{},ys}
  Bool.pick(X.Reply,out,no,Bool.pick(X.Reply,inside,Bool.pick(X.Reply,en,r,no),X.Failed{}))

def run(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> X.Reply:
  pick(ys,X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),Nat.is_eq(Tag.key(ys,i),9n),X.run(p,xs,ys,i))

def branch(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+en: Bool,+r: X.Reply) ->
  {X.value(xs,Bool.pick(X.Reply,en,r,X.Flagged{False{},ys})) ==
   S.choose(S.bit(en),X.value(xs,r),X.value(xs,X.Flagged{False{},ys})) : S.Value}:
  match en:
    case True{}: {==}
    case False{}: {==}

def choose(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+out: Bool,+inside: Bool,+k: Nat,+r: X.Reply) ->
  {X.value(xs,pick(ys,out,inside,Nat.is_eq(k,9n),r)) ==
   S.choose(E.eq(S.choose(S.bit(out),S.word(0n),S.within(inside,S.word(k))),9n),
     X.value(xs,r),X.value(xs,X.Flagged{False{},ys})) : S.Value}:
  match out inside:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}: branch(xs,ys,Nat.is_eq(k,9n),r)

def result(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {X.value(xs,run(p,xs,ys,i)) == Source.result(p,xs,ys,i) : S.Value}:
  +v = X.value(xs,run(p,xs,ys,i))
  %Equal.sym(S.Value,E.guard(i,ys),S.bit(X.outside(i,ys)),Cache.guard(i,ys)) :
    {v == S.choose(E.eq(S.choose(_,S.word(0n),E.column(ys,i,0n)),9n),X.result(p,xs,ys,i),X.value(xs,X.Flagged{False{},ys})) : S.Value}
  choose(xs,ys,X.outside(i,ys),Nat.is_lt(i,S.rows(ys)),Tag.key(ys,i),X.run(p,xs,ys,i))

def finish(+ys: List<&2,List<&2,Nat>>,+neg: Bool,+large: Bool,+inside: Bool,+en: Bool,+r: X.Reply) ->
  {B.choice(ys,neg,large,inside,en,Pub.end(r)) == Pub.end(pick(ys,Bool.or(neg,large),inside,en,r)) : W.Flow}:
  match neg large inside en:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} False{} _: {==}
    case False{} False{} True{} False{}: {==}
    case False{} False{} True{} True{}: {==}

def execute(+body: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            ok: {R.finish(W.exec(body,R.start(K.params(False{},R.owner(a,xs),i,W.BaseLocals{}),R.initial(a)),m)) ==
                 Pub.end(X.run(S.Modulo{m},xs,R.initial(a),i)) : W.Flow}) ->
  {R.finish(W.exec(B.whole(body),R.start(B.params(R.owner(a,xs),i),R.initial(a)),m)) ==
   Pub.end(run(S.Modulo{m},xs,R.initial(a),i)) : W.Flow}:
  +ys = R.initial(a)
  +p = R.owner(a,xs)
  +r = X.run(S.Modulo{m},xs,ys,i)
  +out = Pub.end(run(S.Modulo{m},xs,ys,i))
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +large = Cmp.is_ge(Z.compare(i,S.rows(ys)))
  +inside = Nat.is_lt(i,S.rows(ys))
  +en = Nat.is_eq(Tag.key(ys,i),9n)
  +child = R.finish(B.post(B.invoke(body,p,i,ys,m),m))
  +flow = R.finish(W.exec(B.whole(body),R.start(B.params(p,i),ys),m))
  %Equal.sym(W.Flow,flow,B.choice(ys,neg,large,inside,en,child),B.execute(a,xs,i,body,m)) : {_ == out : W.Flow}
  %Equal.sym(W.Flow,child,Pub.end(r),Return.finish(body,a,xs,i,ys,m,r,ok)) :
    {B.choice(ys,neg,large,inside,en,_) == out : W.Flow}
  finish(ys,neg,large,inside,en,r)
