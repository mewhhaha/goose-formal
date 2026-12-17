import Base
import ./Bits.bend as B
import ./EncodedScalar.bend as E
import ./PackedMemo.bend as P
import ./Revision.bend as V
import ./Semantics.bend as S
import ./Sentinel.bend as N
import ./Signed.bend as Z
import ./TypeQuery.bend as K

def cell(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat) -> Nat:
  S.cell(S.row_at(xs,i),k)

def owner(xs: List<&2,List<&2,Nat>>, types: S.Atom) -> S.Atom:
  S.Field{4n,S.Table{xs},types}

def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Atom:
  owner(xs,V.owner(5n,ys))

def keep(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, v: Bool) -> S.Atom:
  S.Pair{S.Bit{v},record(xs,ys)}

def write(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat, f: Bool, +v: Bool) -> S.Atom:
  S.Pair{S.Bit{v},owner(xs,P.result(ys,i,0n,P.payload(v),f))}

def early(i: Nat) -> Bool:
  Cmp.is_lt(Z.compare(i,13n))

def valid(+ys: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  +n = S.rows(ys)
  K.valid(Z.high(63n,i),Z.high(63n,n),Nat.is_lt(i,n))

def skip(+ys: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  Bool.or(early(i),Bool.or(Bool.not(valid(ys,i)),Nat.is_ne(cell(ys,i,0n),8n)))

# A matching key and validity bit authorize reading bit 1. In
# particular a matching key alone does not establish a correct answer.
def hit(+old: Nat, tag: Nat) -> Bool:
  Bool.and(Bool.not(Nat.is_ne(S.signed_shift(old,16n),tag)),B.odd(old))

def saved(old: Nat) -> Bool:
  B.odd(B.half(old))

def root(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  +decl = cell(ys,i,3n)
  +node = S.row_at(xs,decl)
  Bool.and(Cmp.is_ge(Z.compare(i,0n)),
    Bool.and(Nat.is_eq(cell(ys,i,0n),8n),Bool.and(Cmp.is_ge(Z.compare(decl,0n)),
      Bool.and(Nat.is_eq(S.link(True{},S.cell(node,2n)),5n),
        Nat.is_ne(B.single(43n,S.cell(node,1n)),0n)))))

def field(+ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(B.single(19n,S.cell(row,1n)),0n),E.answer(ys,S.link(True{},S.cell(row,10n))))

def scan(n: Nat, xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, i: Nat,
         yes: S.Value, no: S.Value) -> S.Value:
  N.scan(~field,n,xs,ys,6n,True{},i,yes,no)

def miss(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool) -> S.Value:
  +no : S.Value = S.Good{write(xs,ys,i,f,False{})}
  S.choose(S.bit(root(xs,ys,i)),no,
    scan(1n+S.rows(xs),xs,ys,cell(ys,i,4n),S.Good{write(xs,ys,i,f,True{})},no))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool) -> S.Value:
  +old = cell(ys,i,23n)
  S.choose(S.bit(skip(ys,i)),S.Good{keep(xs,ys,False{})},
    S.choose(S.bit(hit(old,S.sum(64n,i,1n))),S.Good{keep(xs,ys,saved(old))},miss(xs,ys,i,f)))
