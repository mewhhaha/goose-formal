import Base
import ./BINDINGS.bend as Site
import ./Bits.bend as B
import ./ListLinks.bend as Edit
import ./ListProbe.bend as P
import ./ListWindow.bend as W
import ./MemoRows.bend as R
import ./Model.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z

def cell(xs: S.Value, j: S.Value, col: Nat, v: S.Value) -> S.Value:
  S.apply(~S.revise,xs,S.apply(~S.pair,j,S.apply(~S.pair,S.word(col),v)))

# The captured assignment revises three fields, then replaces one
# field of the outer record. Keep the saved list_count unchanged.
def three(xs: S.Value, +j: S.Value, +r: S.Value) -> S.Value:
  cell(cell(cell(xs,j,0n,S.member(r,0n)),j,1n,S.member(r,1n)),j,2n,S.member(r,2n))

def item(r: List<&2,Nat>) -> S.Value:
  S.Good{S.Row{r}}

def three_stored(+xs: W.Rows(), +j: Nat, +r: List<&2,Nat>, +ok: W.Less(j,S.rows(xs))) ->
  {three(S.table(xs),S.word(j),item(r)) == S.table(W.update(xs,j,r)) : S.Value}:
  +a = S.cell(r,0n)
  +b = S.cell(r,1n)
  +c = S.cell(r,2n)
  +ys = S.replaced(xs,j,0n,a)
  +zs = S.replaced(ys,j,1n,b)
  +out = S.table(W.update(xs,j,r))
  +one : W.Less(j,S.rows(ys)) = %Equal.sym(Nat,S.rows(ys),S.rows(xs),R.length(xs,j,0n,a)) : W.Less(j,_) ok
  +two : W.Less(j,S.rows(zs)) = %Equal.sym(Nat,S.rows(zs),S.rows(ys),R.length(ys,j,1n,b)) : W.Less(j,_) one
  %Equal.sym(S.Value,S.set_row(xs,j,0n,a),S.table(ys),Edit.allowed(xs,j,0n,a,ok)) :
    {cell(cell(_,S.word(j),1n,S.word(b)),S.word(j),2n,S.word(c)) == out : S.Value}
  %Equal.sym(S.Value,S.set_row(ys,j,1n,b),S.table(zs),Edit.allowed(ys,j,1n,b,one)) :
    {cell(_,S.word(j),2n,S.word(c)) == out : S.Value}
  Edit.allowed(zs,j,2n,c,two)

def scan(n: Nat, +m: Nat, r: S.Value, +old: W.Rows(), c: Nat, i: S.Value) -> S.Value:
  M.loop0_1(n,r,P.record(old,c),S.word(1n+m),S.word(1n+m),S.table(old),S.word(m),i)

def bumped(i: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},S.word(i),S.word(1n))

def after(n: Nat, m: Nat, +v: S.Value, old: W.Rows(), c: Nat, i: Nat, r: List<&2,Nat>, j: S.Value) -> S.Value:
  S.bind(j,+at => S.chain(S.update(three(S.member(v,Site.slots()),at,item(r)),v,Site.slots()),+next => scan(n,m,next,old,c,bumped(i))))

def find(+n: Nat, +m: Nat, +xs: W.Rows(), +old: W.Rows(), +c: Nat, +i: Nat, +r: List<&2,Nat>, start: S.Value) -> S.Value:
  S.chain(start,+p => S.chain(P.loop(1n+S.rows(old),m,xs,old,c,i,r,p),+j => after(n,m,P.record(xs,c),old,c,i,r,j)))

def install(+n: Nat, +k: Nat, +xs: W.Rows(), +old: W.Rows(), +c: Nat, +i: Nat, +r: List<&2,Nat>, +j: Nat,
            width: {S.rows(xs) == Z.weight(k) : Nat}, +cap: W.Less(k,63n),
            free: P.Free(Z.mask(k),xs,j,P.loop(1n+S.rows(old),Z.mask(k),xs,old,c,i,r,S.word(B.low(k,S.cell(r,0n)))))) ->
  {find(n,Z.mask(k),xs,old,c,i,r,S.binary(S.BitAnd{64n},S.Exact{},S.word(S.cell(r,0n)),S.word(Z.mask(k)))) ==
   scan(n,Z.mask(k),P.record(W.update(xs,j,r),c),old,c,bumped(i)) : S.Value}:
  (p,vacant,found) = free
  +m = Z.mask(k)
  +key = S.cell(r,0n)
  +at = S.word(B.low(k,key))
  +v = P.record(xs,c)
  +ys = W.update(xs,j,r)
  +result = scan(n,m,P.record(ys,c),old,c,bumped(i))
  %Equal.sym(S.Value,S.binary(S.BitAnd{64n},S.Exact{},S.word(key),S.word(m)),at,P.home(k,key,cap)) :
    {find(n,m,xs,old,c,i,r,_) == result : S.Value}
  %Equal.sym(S.Value,P.loop(1n+S.rows(old),m,xs,old,c,i,r,at),S.word(j),found) :
    {S.chain(_,+p => after(n,m,v,old,c,i,r,p)) == result : S.Value}
  %Equal.sym(S.Value,three(S.table(xs),S.word(j),item(r)),S.table(ys),three_stored(xs,j,r,
    %Equal.sym(Nat,S.rows(xs),Z.weight(k),width) : W.Less(j,_) p)) :
    {S.chain(S.update(_,v,Site.slots()),+next => scan(n,m,next,old,c,bumped(i))) == result : S.Value}
  {==}
