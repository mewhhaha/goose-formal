import Base
import ./Bits.bend as B
import ./FlagField.bend as F
import ./FrameCache.bend as K
import ./Grid.bend as L
import ./ImageTypeRule.bend as X
import ./Mask.bend as Q
import ./MemoRows.bend as M
import ./RegionCache.bend as C
import ./RegionJoin.bend as A
import ./Semantics.bend as S
import ./SizeFrame.bend as H
import ./TailRule.bend as R
import ./TwoBits.bend as T

def Rows() -> Data:
  List<&2,List<&2,Nat>>

# A stored entry replaces the one of its own row and of no other row. A
# bound on both therefore holds afterwards, whatever the row was before.
def framed(+key: Nat,+row: List<&2,Nat>) -> Nat:
  Bool.pick(Nat,H.gate(key,21n,row),S.frame_size(S.cell(row,26n)),0n)

def tailed(+key: Nat,+row: List<&2,Nat>) -> Nat:
  Bool.pick(Nat,H.gate(key,25n,row),1n,0n)

def nothing(n: Nat) -> L.Le(0n,n):
  Unit{}

def limited(+t: Bool,+x: Nat,+c: Nat,ok: L.Le(x,c)) -> L.Le(Bool.pick(Nat,t,x,0n),c):
  match t:
    case True{}: ok
    case False{}: nothing(c)

def both(+a: Bool,+b: Bool,+c: Nat,ok: L.Le(Bool.pick(Nat,b,1n,0n),c)) -> L.Le(Bool.pick(Nat,Bool.and(a,b),1n,0n),c):
  match a:
    case True{}: ok
    case False{}: nothing(c)

def successor(+i: Nat,+j: Nat,same: {i == j : Nat}) -> {1n+i == 1n+j : Nat}:
  %same : {1n+i == 1n+_ : Nat}
  {==}

def frame_row(+ys: Rows(),+i: Nat,+j: Nat,+key: Nat,+n: Nat,+v: Nat,+c: Nat,
              own: @+same: {i == j : Nat} -> L.Le(S.frame_size(n),c),old: L.Le(framed(key,S.row_at(ys,j)),c)) ->
  L.Le(framed(key,S.row_at(S.replaced(S.replaced(ys,i,26n,n),i,25n,v),j)),c):
  match ys i j:
    case Nil{} _ _: old
    case +h <> _ 0n 0n:
      +mid = S.set_cell(h,26n,n)
      +new = S.set_cell(mid,25n,v)
      %Equal.sym(Nat,S.cell(new,26n),S.cell(mid,26n),H.preserve(26n,25n,mid,v,Unit{})) :
        L.Le(Bool.pick(Nat,H.gate(key,21n,new),S.frame_size(_),0n),c)
      %Equal.sym(Nat,S.cell(mid,26n),n,H.stored(26n,h,n)) : L.Le(Bool.pick(Nat,H.gate(key,21n,new),S.frame_size(_),0n),c)
      limited(H.gate(key,21n,new),S.frame_size(n),c,own({==}))
    case _ <> _ 0n 1n+_: old
    case _ <> _ 1n+_ 0n: old
    case _ <> +t 1n+ +a 1n+ +b: frame_row(t,a,b,key,n,v,c,+same => own(successor(a,b,same)),old)

def tail_row(+ys: Rows(),+i: Nat,+j: Nat,+key: Nat,+v: Nat,+c: Nat,
             own: @+same: {i == j : Nat} -> L.Le(Bool.pick(Nat,B.test(25n,v),1n,0n),c),old: L.Le(tailed(key,S.row_at(ys,j)),c)) ->
  L.Le(tailed(key,S.row_at(S.replaced(ys,i,25n,v),j)),c):
  match ys i j:
    case Nil{} _ _: old
    case +h <> _ 0n 0n:
      +new = S.set_cell(h,25n,v)
      %Equal.sym(Nat,S.cell(new,25n),v,H.stored(25n,h,v)) :
        L.Le(Bool.pick(Nat,Bool.and(Nat.is_eq(S.cell(new,24n),key),B.test(25n,_)),1n,0n),c)
      both(Nat.is_eq(S.cell(new,24n),key),B.test(25n,v),c,own({==}))
    case _ <> _ 0n 1n+_: old
    case _ <> _ 1n+_ 0n: old
    case _ <> +t 1n+ +a 1n+ +b: tail_row(t,a,b,key,v,c,+same => own(successor(a,b,same)),old)

def frame(+ys: Rows(),+i: Nat,+j: Nat,+n: Nat,+c: Nat,own: @+same: {i == j : Nat} -> L.Le(S.frame_size(n),c),
          old: L.Le(H.read(H.Frame{j},ys),c)) -> L.Le(H.read(H.Frame{j},K.changed(ys,i,n)),c):
  frame_row(C.prepared(ys,i),i,j,B.low(32n,j),n,F.marked_word(21n,M.bits(K.stored(ys,i,n),i)),c,own,
    %Equal.sym(Nat,H.read(H.Frame{j},C.prepared(ys,i)),H.read(H.Frame{j},ys),H.prepared(H.Frame{j},ys,i,{==})) : L.Le(_,c) old)

# The upper bit of the stored pair is set exactly for a positive answer.
def upper(+k: Nat,+more: Nat,+x: Nat,+v: Nat) ->
  {B.test(1n+k,B.value(T.patch(Nat.add(k,2n+more),k,x,v))) == B.odd(B.half(v)) : Bool}:
  match k:
    case 0n:
      +b = B.odd(B.half(v))
      +rest = B.union(B.digits(more,B.half(B.half(x))),B.digits(more,B.half(B.half(v))))
      Equal.trans(Bool,B.test(1n,B.value(B.odd(v) <> b <> rest)),B.odd(B.value(b <> rest)),b,H.next_bit(0n,B.odd(v),b <> rest),
        %Equal.sym(Nat,B.value(b <> rest),B.push(b,B.value(rest)),B.prepend(b,rest)) : {B.odd(_) == b : Bool}
        Q.low_bit(b,B.value(rest)))
    case 1n+ +n:
      +rest = T.patch(Nat.add(n,2n+more),n,B.half(x),v)
      Equal.trans(Bool,B.test(2n+n,B.value(B.odd(x) <> rest)),B.test(1n+n,B.value(rest)),B.odd(B.half(v)),
        H.next_bit(1n+n,B.odd(x),rest),upper(n,more,B.half(x),v))

def coded(+b: Bool,+c: Nat,ok: @+yes: {b == True{} : Bool} -> L.Le(1n,c)) ->
  L.Le(Bool.pick(Nat,B.odd(B.half(X.code(b))),1n,0n),c):
  match b:
    case True{}: ok({==})
    case False{}: nothing(c)

def denied(+x: Nat,+b: Bool,+c: Nat,ok: @+yes: {b == True{} : Bool} -> L.Le(1n,c)) ->
  L.Le(Bool.pick(Nat,B.test(25n,B.value(T.patch(32n,24n,x,X.code(b)))),1n,0n),c):
  %Equal.sym(Bool,B.test(25n,B.value(T.patch(32n,24n,x,X.code(b)))),B.odd(B.half(X.code(b))),upper(24n,6n,x,X.code(b))) :
    L.Le(Bool.pick(Nat,_,1n,0n),c)
  coded(b,c,ok)

def tail(+ys: Rows(),+i: Nat,+j: Nat,+b: Bool,+c: Nat,own: @+same: {i == j : Nat} -> @+yes: {b == True{} : Bool} -> L.Le(1n,c),
         old: L.Le(H.read(H.Tail{j},ys),c)) -> L.Le(H.read(H.Tail{j},R.changed(ys,i,b)),c):
  +old_word = M.bits(C.prepared(ys,i),i)
  tail_row(C.prepared(ys,i),i,j,B.low(32n,j),B.value(T.patch(32n,B.low(5n,24n),old_word,X.code(b))),c,
    +same => denied(old_word,b,c,own(same)),
    %Equal.sym(Nat,H.read(H.Tail{j},C.prepared(ys,i)),H.read(H.Tail{j},ys),H.prepared(H.Tail{j},ys,i,{==})) : L.Le(_,c) old)
