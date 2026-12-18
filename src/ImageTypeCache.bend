import Base
import ./Semantics.bend as S
import ./ImageTypeRule.bend as X
import ./ImageTypeExpr.bend as E
import ./MemoRows.bend as M
import ./MemoInsert.bend as A
import ./Bits.bend as B
import ./SizeClass.bend as D
import ./SizePlan.bend as P
import ./SizeMemo.bend as H
import ./SizeQuery.bend as C
import ./SizeDecision.bend as J
import ./Signed.bend as Z

def guard(+i: Nat,+ys: List<&2,List<&2,Nat>>) ->
  {E.guard(i,ys) == S.bit(X.outside(i,ys)) : S.Value}:
  J.either(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))))

def decode(+ys: List<&2,List<&2,Nat>>,+i: Nat,+inside: Bool,+fits: Bool) ->
  {E.get(ys,i,inside,S.within(fits,S.word(B.low(32n,i)))) ==
   S.within(Bool.and(inside,fits),C.encode(X.lookup(ys,i))) : S.Value}:
  match inside fits:
    case True{} True{}:
      +old = B.half(B.half(M.bits(ys,i)))
      C.unpack(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))
    case True{} False{}: {==}
    case False{} _: {==}

def read(+p: S.Policy,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {E.read(p,ys,i) ==
   S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),C.encode(X.lookup(ys,i))) : S.Value}:
  %Equal.sym(S.Value,S.cast32(p,S.word(i)),S.within(D.valid_key(p,i),S.word(B.low(32n,i))),C.cast(p,i)) :
    {E.get(ys,i,Nat.is_lt(i,S.rows(ys)),_) ==
     S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),C.encode(X.lookup(ys,i))) : S.Value}
  decode(ys,i,Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i))

def pair(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,answer: Maybe<&2,Bool>) -> S.Value:
  match answer:
    case None{}: S.Fault{}
    case Some{b}: S.Good{S.Pair{S.Bit{b},D.record(xs,ys)}}

def put(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat) ->
  {E.put(p,P.input(xs,ys),i,v) ==
   A.after(H.prepare(xs,ys,i,S.cast32(p,S.word(i)),Nat.is_lt(i,S.rows(ys))),i,2n,v) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def select(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool) ->
  {E.save(p,i,pair(xs,ys,Some{b})) ==
   S.chain(E.put(p,P.input(xs,ys),i,X.code(b)),+r => E.pair(S.bit(b),r)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def finish(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,+inside: Bool,
           ok: {Nat.is_lt(i,S.rows(ys)) == inside : Bool}) ->
  {S.chain(A.after(H.prepare(xs,ys,i,S.word(B.low(32n,i)),inside),i,2n,X.code(b)),+r => E.pair(S.bit(b),r)) ==
   X.value(xs,Bool.pick(X.Reply,inside,X.Flagged{b,X.changed(ys,i,b)},X.Failed{})) : S.Value}:
  match inside:
    case True{}:
      +tag = B.low(32n,i)
      +zs = X.changed(ys,i,b)
      %Equal.sym(S.Value,A.after(H.prepare(xs,ys,i,S.word(tag),True{}),i,2n,X.code(b)),P.input(xs,zs),
        H.written(xs,ys,i,tag,2n,X.code(b),ok)) :
        {S.chain(_,+r => E.pair(S.bit(b),r)) == X.value(xs,X.Flagged{b,zs}) : S.Value}
      {==}
    case False{}: {==}

def write(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+out: Maybe<&2,Bool>,
          valid: {D.valid_key(p,i) == True{} : Bool}) ->
  {E.save(p,i,pair(xs,ys,out)) == X.value(xs,X.write(ys,i,out)) : S.Value}:
  match out:
    case None{}: {==}
    case Some{+b}:
      +v = X.code(b)
      +inside = Nat.is_lt(i,S.rows(ys))
      +tag = S.cast32(p,S.word(i))
      +target = X.value(xs,X.write(ys,i,Some{b}))
      %Equal.sym(S.Value,E.save(p,i,pair(xs,ys,Some{b})),
        S.chain(E.put(p,P.input(xs,ys),i,v),+r => E.pair(S.bit(b),r)),select(p,xs,ys,i,b)) :
        {_ == target : S.Value}
      %Equal.sym(S.Value,E.put(p,P.input(xs,ys),i,v),A.after(H.prepare(xs,ys,i,tag,inside),i,2n,v),
        put(p,xs,ys,i,v)) :
        {S.chain(_,+r => E.pair(S.bit(b),r)) == target : S.Value}
      %Equal.sym(S.Value,tag,S.word(B.low(32n,i)),H.fits(p,i,valid)) :
        {S.chain(A.after(H.prepare(xs,ys,i,_,inside),i,2n,v),+r => E.pair(S.bit(b),r)) == target : S.Value}
      finish(xs,ys,i,b,inside,{==})
