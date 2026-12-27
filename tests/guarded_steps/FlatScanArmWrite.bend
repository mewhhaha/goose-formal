import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./FlatScanArmCount.bend as T
import ./FlatScanEntry.bend as E
import ./FlatScanFold.bend as F
import ./FlatScanPlain.bend as P
import ./FlatScanPlainWrap.bend as W
import ./FlatScanRegion.bend as R
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as L
import ./Semantics.bend as S
import ./SizeMemo.bend as J
import ./TailRule.bend as K

# An image reference can make the final flag true. On either result
# the memo setter must receive the rows of the last selected query.
def setter(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+env: G.Env,+m: Nat,+b: Bool) ->
  {G.execute(C.body10(),P.args(xs,ys,S.word(i),b,env),S.Modulo{m}) ==
   I.after(J.prepare(xs,ys,i,S.word(B.low(32n,i)),Nat.is_lt(i,S.rows(ys))),i,6n,X.code(b)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def update(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+env: G.Env,+m: Nat,+b: Bool,
           +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {P.done(b,G.execute(C.body10(),P.args(xs,ys,S.word(i),b,env),S.Modulo{m})) == X.value(xs,Z.write(ys,i,b)) : S.Value}:
  +live = Nat.is_lt(i,S.rows(ys))
  +tag = B.low(32n,i)
  +w = X.code(b)
  +call = G.execute(C.body10(),P.args(xs,ys,S.word(i),b,env),S.Modulo{m})
  +revised = I.replace(L.clean(ys,i,tag),i,6n,w)
  %Equal.sym(S.Value,call,I.after(J.prepare(xs,ys,i,S.word(tag),live),i,6n,w),setter(xs,ys,i,env,m,b)) :
    {P.done(b,_) == X.value(xs,Z.write(ys,i,b)) : S.Value}
  %Equal.sym(Bool,live,True{},inside) :
    {P.done(b,I.after(J.prepare(xs,ys,i,S.word(tag),_),i,6n,w)) ==
     X.value(xs,Bool.pick(X.Reply,_,X.Flagged{b,revised},X.Failed{})) : S.Value}
  %Equal.sym(S.Value,I.after(J.prepare(xs,ys,i,S.word(tag),True{}),i,6n,w),E.record(xs,revised),
    J.written(xs,ys,i,tag,6n,w,inside)) :
    {P.done(b,_) == X.value(xs,X.Flagged{b,revised}) : S.Value}
  {==}

def put(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,+b: Bool,+e: G.Env,+code: G.Expr,+out: S.Value,
        key: {G.lookup(e,1n) == S.word(i) : S.Value},
        assigned: {P.done(b,G.execute(code,P.args(xs,ys,S.word(i),b,P.context(xs,ys,b,e)),S.Modulo{m})) == out : S.Value}) ->
  {P.publish(e,X.value(xs,X.Flagged{b,ys}),code,S.Modulo{m}) == out : S.Value}:
  +p : S.Policy = S.Modulo{m}
  +v = X.value(xs,X.Flagged{b,ys})
  +read = P.reading(xs,ys,b,e,code,p,G.lookup(e,1n))
  %Equal.sym(S.Value,P.publish(e,v,code,p),P.done(b,read),P.selected(xs,ys,b,e,code,p)) :
    {_ == out : S.Value}
  %Equal.sym(S.Value,G.lookup(e,1n),S.word(i),key) : {P.done(b,P.reading(xs,ys,b,e,code,p,_)) == out : S.Value}
  assigned

def write(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,+b: Bool,+e: G.Env,
          present: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          key: {G.lookup(e,1n) == S.word(i) : S.Value}) ->
  {W.publish(e,X.value(xs,X.Flagged{b,ys}),m) == X.value(xs,Z.write(ys,i,b)) : S.Value}:
  put(xs,ys,i,m,b,e,C.body10(),X.value(xs,Z.write(ys,i,b)),key,
    update(xs,ys,i,P.context(xs,ys,b,e),m,b,present))

def settled(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,+e: G.Env,+j: Nat,+b: Bool,+ok: Bool,
            present: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},key: {G.lookup(e,1n) == S.word(i) : S.Value}) ->
  {W.publish(e,F.answer(False{},xs,ys,j,b,ok),m) == X.value(xs,Z.write(ys,i,Bool.and(ok,b))) : S.Value}:
  match ok:
    case True{}: write(xs,ys,i,m,b,e,present,key)
    case False{}: write(xs,ys,i,m,False{},e,present,key)

def stored(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,+a: Z.Action,
           present: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
           kept: T.Kept(S.rows(zs),a)) ->
  {W.publish(R.base(xs,ys,zs,id),F.value(False{},xs,a),m) == X.value(xs,Z.finish(S.bits64(id),a)) : S.Value}:
  match a:
    case Z.Fault{}: {==}
    case Z.More{j,b,ts}: {==}
    case Z.Finished{+j,+b,+ok,+ts}:
      +i = S.bits64(id)
      +inside : {Nat.is_lt(i,S.rows(ts)) == True{} : Bool} =
        %Equal.sym(Nat,S.rows(ts),S.rows(zs),kept) : {Nat.is_lt(i,_) == True{} : Bool}
        present
      settled(xs,ts,i,m,R.base(xs,ys,zs,id),j,b,ok,inside,{==})
