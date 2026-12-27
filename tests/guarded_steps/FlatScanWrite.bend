import Base
import ./Bits.bend as B
import ./FlatScanEntry.bend as E
import ./FlatScanRule.bend as Z
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as L
import ./Model.bend as M
import ./Semantics.bend as S
import ./SizeMemo.bend as H
import ./SizeClass.bend as D
import ./TailRule.bend as K

# The flag setter delegates to the two-bit memo update at shift 6.
def setter(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+v: Bool) ->
  {M.callee6(E.record(xs,ys),S.word(i),S.word(6n),S.bit(v)) ==
   I.after(H.prepare(xs,ys,i,S.cast32(S.Exact{},S.word(i)),Nat.is_lt(i,S.rows(ys))),i,6n,X.code(v)) : S.Value}:
  match v:
    case True{}: {==}
    case False{}: {==}

# Work on the rows returned by the last query. A tag mismatch clears
# the memo word first. The other fields, including frame and region
# width, are left untouched.
def save(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+v: Bool,
         +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         fits: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  {E.save(S.word(i),X.value(xs,X.Flagged{v,ys})) == X.value(xs,Z.write(ys,i,v)) : S.Value}:
  +tag = B.low(32n,i)
  +t = S.cast32(S.Exact{},S.word(i))
  +b = Nat.is_lt(i,S.rows(ys))
  +w = X.code(v)
  +result = X.value(xs,Z.write(ys,i,v))
  +r = E.record(xs,ys)
  +revised = I.replace(L.clean(ys,i,tag),i,6n,w)
  +call = M.callee6(r,S.word(i),S.word(6n),S.bit(v))
  %Equal.sym(S.Value,call,I.after(H.prepare(xs,ys,i,t,b),i,6n,w),setter(xs,ys,i,v)) :
    {S.chain(_,+next => S.apply(~S.pair,S.bit(v),next)) == result : S.Value}
  %Equal.sym(S.Value,t,S.word(tag),H.fits(S.Exact{},i,fits)) :
    {S.chain(I.after(H.prepare(xs,ys,i,_,b),i,6n,w),+next => S.apply(~S.pair,S.bit(v),next)) == result : S.Value}
  %Equal.sym(Bool,b,True{},inside) :
    {S.chain(I.after(H.prepare(xs,ys,i,S.word(tag),_),i,6n,w),+next => S.apply(~S.pair,S.bit(v),next)) ==
     X.value(xs,Bool.pick(X.Reply,_,X.Flagged{v,revised},X.Failed{})) : S.Value}
  %Equal.sym(S.Value,I.after(H.prepare(xs,ys,i,S.word(tag),True{}),i,6n,w),E.record(xs,revised),
    H.written(xs,ys,i,tag,6n,w,inside)) :
    {S.chain(_,+next => S.apply(~S.pair,S.bit(v),next)) == X.value(xs,X.Flagged{v,revised}) : S.Value}
  {==}

# If a returned table loses the key, both sides must fault.
def checked(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+v: Bool,+inside: Bool,
            +in_range: {Nat.is_lt(i,S.rows(ys)) == inside : Bool},
            fits: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  {E.save(S.word(i),X.value(xs,X.Flagged{v,ys})) == X.value(xs,Z.write(ys,i,v)) : S.Value}:
  match inside:
    case True{}: save(xs,ys,i,v,in_range,fits)
    case False{}:
      +b = Nat.is_lt(i,S.rows(ys))
      +t = S.cast32(S.Exact{},S.word(i))
      +w = X.code(v)
      +r = E.record(xs,ys)
      +revised = I.replace(L.clean(ys,i,B.low(32n,i)),i,6n,w)
      +call = M.callee6(r,S.word(i),S.word(6n),S.bit(v))
      %Equal.sym(S.Value,call,I.after(H.prepare(xs,ys,i,t,b),i,6n,w),setter(xs,ys,i,v)) :
        {S.chain(_,+next => S.apply(~S.pair,S.bit(v),next)) == X.value(xs,Z.write(ys,i,v)) : S.Value}
      %Equal.sym(Bool,b,False{},in_range) :
        {S.chain(I.after(H.prepare(xs,ys,i,t,_),i,6n,w),+next => S.apply(~S.pair,S.bit(v),next)) ==
         X.value(xs,Bool.pick(X.Reply,_,X.Flagged{v,revised},X.Failed{})) : S.Value}
      {==}

def commit(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+v: Bool,
           fits: {D.valid_key(S.Exact{},i) == True{} : Bool}) ->
  {E.save(S.word(i),X.value(xs,X.Flagged{v,ys})) == X.value(xs,Z.write(ys,i,v)) : S.Value}:
  checked(xs,ys,i,v,Nat.is_lt(i,S.rows(ys)),{==},fits)
