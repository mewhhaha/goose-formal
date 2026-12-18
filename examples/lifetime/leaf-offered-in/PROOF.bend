import Base
import ./LAWS.bend as Laws
import ./LeafStamp.bend as L
import ./Product.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

def Laws.offered(xs,leaf,a,e,ok):
  +xs = xs
  +i = S.bits64(leaf)
  +a = S.bits64(a)
  +e = S.bits64(e)
  +inside = Nat.is_lt(i,S.rows(xs))
  +cell = S.cell(S.row_at(xs,i),0n)
  L.answer(L.compare(inside,cell,P.term(L.fits(a),L.base(a),e)),Nat.is_eq(cell,L.stamp(a,e)),
    L.selected(inside,cell,L.fits(a),L.base(a),e,T.yes(L.valid(inside,a,e),ok)))

def Safety.total(xs,leaf,a,e,ok):
  +xs = xs
  +leaf = leaf
  +a = a
  +e = e
  (Laws.matches(xs,leaf,a,e),Laws.offered(xs,leaf,a,e,ok))

def Safety.satisfiable():
  ([[0n]],(0n,(0n,(0n,{==}))))
