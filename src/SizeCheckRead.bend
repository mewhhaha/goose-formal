import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Contracts.bend as K
import ./Requires.bend as T
import ./SizeCheckWrite.bend as H
import ./SizeCheckRoot.bend as R
import ./SizeWidth.bend as W
import ./SizeBounds.bend as B
import ./SizeStart.bend as A
import ./SizeDecision.bend as F
import ./SizeQuery.bend as V
import ./SizePlan.bend as P
import ./SizeClass.bend as D
import ./MemoRows.bend as M
import ./Signed.bend as Z

def region() -> G.Expr:
  K.enforce(P.template(),T.rules())

def code(s: S.Schedule) -> G.Expr:
  P.expand(N.checks(),region(),s)

def begin(fields: G.Expr,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,+i: Nat,
          e: G.Env,neg: Bool,ok: Bool,lookup: S.Value) -> S.Value:
  +r = P.input(xs,ys)
  S.choose(S.bit(neg),S.apply(~S.pair,S.word(0n),r),
    S.bind(lookup,+v => S.choose(A.unequal(v,0n),A.hit(r,v),
      S.bind(A.fetch(ys,i,ok),+at =>
        H.save(i,A.compute(R.helper(),fields,S.Exact{},xs,ys,i,A.base(e,v,at),at))))))

def stage(fields: G.Expr,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,+i: Nat,
          e: G.Env,neg: Bool,+ok: Bool,small: Bool,lookup: S.Value) -> S.Value:
  begin(fields,xs,ys,i,P.environment(xs,ys,i,e),neg,ok,S.choose(M.valid(ok,small),lookup,S.Fault{}))

def split(+fields: G.Expr,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,+i: Nat,+e: G.Env) ->
  {G.execute(G.Block{G.plug(region(),0n,fields)},P.environment(xs,ys,i,e),S.Exact{}) ==
    stage(fields,xs,ys,i,e,Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys)),B.small(i),
      A.read(ys,i,Nat.is_lt(i,S.rows(ys)),S.cast32(S.Exact{},S.word(i)))) : S.Value}:
  {==}

def miss(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
         +i: Nat,+e: G.Env,ih: P.Walk(N.checks(),code(s),s,S.Exact{},xs),
         +sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
         inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         width: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  {stage(code(s),xs,ys,i,e,False{},True{},B.small(i),S.word(0n)) ==
    V.result(N.checks(),s,S.Exact{},xs,ys,i,False{},True{},True{},None{}) : S.Value}:
  +base = A.base(P.environment(xs,ys,i,e),S.word(0n),S.word(i))
  +reply = D.route(N.checks(),s,S.Exact{},xs,ys,i,D.choose(xs,S.row_at(ys,i)))
  +computed = A.compute(R.helper(),code(s),S.Exact{},xs,ys,i,base,S.word(i))
  +small = W.small(i,sign,width)
  +out = D.value(xs,D.write(i,reply))
  %Equal.sym(Bool,B.small(i),True{},small) :
    {stage(code(s),xs,ys,i,e,False{},True{},_,S.word(0n)) == out : S.Value}
  %Equal.sym(S.Value,computed,D.value(xs,reply),F.classify(N.checks(),R.helper(),code(s),s,S.Exact{},xs,ys,i,base,
     ih,+r => positive => R.promote(xs,i,r,positive),{==},sign,inside)) :
    {H.save(i,_) == out : S.Value}
  H.commit(xs,i,reply,small)

def stored(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,+i: Nat,+e: G.Env,+fields: G.Expr,+c: D.Class) ->
  {stage(fields,xs,ys,i,e,False{},True{},True{},V.encode(Some{c})) == D.value(xs,D.Sized{c,ys}) : S.Value}:
  match c:
    case D.Class0{}: {==}
    case D.Class1{}: {==}
    case D.Class2{}: {==}

def hit(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,+i: Nat,+e: G.Env,+fields: G.Expr,+c: D.Class,
        ok: {B.small(i) == True{} : Bool}) ->
  {stage(fields,xs,ys,i,e,False{},True{},B.small(i),V.encode(Some{c})) == D.value(xs,D.Sized{c,ys}) : S.Value}:
  %Equal.sym(Bool,B.small(i),True{},ok) :
    {stage(fields,xs,ys,i,e,False{},True{},_,V.encode(Some{c})) == D.value(xs,D.Sized{c,ys}) : S.Value}
  stored(xs,ys,i,e,fields,c)

def fail(+fields: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+e: G.Env,+small: Bool) ->
  {stage(fields,xs,ys,i,e,False{},True{},small,S.Fault{}) == S.Fault{} : S.Value}:
  match small:
    case True{}: {==}
    case False{}: {==}

def apply(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
          +i: Nat,+e: G.Env,+neg: Bool,+ok: Bool,+fits: Bool,+h: Maybe<&2,D.Class>,
          ih: P.Walk(N.checks(),code(s),s,S.Exact{},xs),
          sign: {Cmp.is_lt(Z.compare(i,0n)) == neg : Bool},
          inside: {Nat.is_lt(i,S.rows(ys)) == ok : Bool},
          width: {D.valid_key(S.Exact{},i) == fits : Bool}) ->
  {stage(code(s),xs,ys,i,e,neg,ok,B.small(i),S.within(Bool.and(ok,fits),V.encode(h))) ==
    V.result(N.checks(),s,S.Exact{},xs,ys,i,neg,ok,fits,h) : S.Value}:
  match neg ok fits h:
    case True{} _ _ _: {==}
    case False{} False{} _ _: {==}
    case False{} True{} False{} _: fail(code(s),xs,ys,i,e,B.small(i))
    case False{} True{} True{} None{}: miss(s,xs,ys,i,e,ih,sign,inside,width)
    case False{} True{} True{} Some{+c}: hit(xs,ys,i,e,code(s),c,W.small(i,sign,width))

def simulate(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,ih: P.Walk(N.checks(),code(s),s,S.Exact{},xs)) ->
  P.Call(N.checks(),region(),S.Query{s},S.Exact{},xs):
  +ys => +i => +e =>
    +env = P.environment(xs,ys,i,e)
    +fields = code(s)
    +neg = Cmp.is_lt(Z.compare(i,0n))
    +ok = Nat.is_lt(i,S.rows(ys))
    +fits = D.valid_key(S.Exact{},i)
    +tag = S.cast32(S.Exact{},S.word(i))
    +h = D.lookup(ys,i)
    +want = V.result(N.checks(),s,S.Exact{},xs,ys,i,neg,ok,fits,h)
    +small = B.small(i)
    %Equal.sym(S.Value,G.execute(G.Block{G.plug(region(),0n,fields)},env,S.Exact{}),
      stage(fields,xs,ys,i,e,neg,ok,small,A.read(ys,i,ok,tag)),split(fields,xs,ys,i,e)) :
      {_ == want : S.Value}
    %Equal.sym(S.Value,A.read(ys,i,ok,tag),S.within(Bool.and(ok,fits),V.encode(h)),V.read(ys,i,ok,fits)) :
      {stage(fields,xs,ys,i,e,neg,ok,small,_) == want : S.Value}
    apply(s,xs,ys,i,e,neg,ok,fits,h,ih,{==},{==},{==})
