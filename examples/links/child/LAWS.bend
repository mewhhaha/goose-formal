import Base
import ./Bounds.bend as A
import ./Bits.bend as B
import ./Capture.bend as T
import ./Chains.bend as C
import ./Goose.bend as G
import ./ListLinks.bend as L
import ./Model.bend as Model
import ./Requires.bend as Req
import ./Semantics.bend as S
import ./Signed.bend as Z

def cell(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat) -> Nat:
  S.cell(S.row_at(xs,i),k)

def gate() -> S.Gate:
  S.WhileLink32{6n}

# The walk reads the table AFTER the first store, including if the
# chosen index aliases a row on the path. Only a negative next ends it.
def Linked(+ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, out: S.Atom) -> Type:
  (&ids:List<&2,Nat> -> &j:Nat ->
    C.Path(ids,ys,6n,True{},gate(),Nil{},b,j) &
    Z.Below(S.count(ids),1n+S.rows(ys)) &
    {S.fits32(S.word(j)) == True{} : Bool} &
    {out == S.Table{L.replace(ys,a,5n,B.low(32n,j))} : S.Atom})

def Update(empty: Bool, xs: List<&2,List<&2,Nat>>, a: Nat, +b: Nat, t: Nat, out: S.Atom) -> Type:
  match empty:
    case True{}:
      +a = a
      Linked(L.replace(xs,a,4n,B.low(32n,b)),a,b,out)
    case False{}:
      Linked(L.replace(xs,S.link(True{},t),6n,B.low(32n,b)),a,b,out)

def Post(skip: Bool, +xs: List<&2,List<&2,Nat>>, +a: Nat, b: Nat, out: S.Atom) -> Type:
  match skip:
    case True{}:
      {out == S.Table{xs} : S.Atom}
    case False{}:
      +t = cell(xs,a,5n)
      Update(Cmp.is_lt(Z.compare32(t,0n)),xs,a,b,t,out)

law transition:
  for +xs: List<&2,List<&2,Nat>>
  for +a: Nat
  for +b: Nat
  for ok: {G.eval(Req.entry(),T.inputs(xs,a,b),S.Exact{}) == S.bit(True{}) : S.Value}
  (&out:S.Atom -> {Model.run(xs,a,b) == S.Good{out} : S.Value} &
    Post(Cmp.is_lt(Z.compare(b,0n)),xs,a,b,out))
