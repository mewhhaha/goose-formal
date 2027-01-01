import Base
import ./ListCapacity.bend as C
import ./ListGuard.bend as G
import ./ListProbe.bend as P
import ./ListResult.bend as Build
import ./ListWindow.bend as W
import ./Model.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z

def spare(n: Nat, c: Nat) -> Bool:
  Cmp.is_gt(Nat.cmp(n,Z.twice(1n+c)))

def size(+old: W.Rows(), +c: Nat) -> S.Value:
  C.loop(1n+S.rows(old),P.record(old,c),2048n)

# If the original array is large enough, the whole record stays unchanged.
# Otherwise the power-of-two table contains the old live rows, inserted in
# their original order with linear probing. Both paths preserve the count.
def Reserved(+old: W.Rows(), +c: Nat, enough: Bool, +v: S.Value) -> Type:
  match enough:
    case True{}: {v == P.record(old,c) : S.Value}
    case False{}: Build.Rebuilt(old,c,size(old,c),v)

law rebuild:
  for +old: W.Rows()
  for +c: Nat
  for allowed: G.Allow(old,c)
  Reserved(old,c,spare(S.rows(old),c),M.run(old,c))
