import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./NumericRange.bend as NR
import ./NumericModel.bend as NM

def unsigned(row: List<&2,Nat>) -> Bool:
  Nat.is_ne(B.masked(64n,S.cell(row,5n),1n),0n)

def search(flag: Bool,+n: Nat,+xs: List<&2,List<&2,Nat>>,+id: Nat,+w: Nat,+p: S.Policy) -> S.Value:
  S.choose(S.bit(flag),NR.scan(n,xs,id,w,6n,6n,p),NR.scan(n,xs,id,w,2n,2n,p))

def choose(+id: Nat,+r: List<&2,Nat>,tail: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_eq(S.cell(r,0n),4n)),
    S.choose(S.bit(Nat.is_eq(S.cell(r,2n),32n)),S.word(10n),S.word(11n)),
    S.choose(S.bit(Nat.is_ne(S.cell(r,0n),3n)),S.word(id),
      S.choose(S.bit(Nat.is_eq(S.cell(r,10n),1n)),S.word(5n),tail)))

def read(+xs: List<&2,List<&2,Nat>>,+id: Nat,+r: List<&2,Nat>,p: S.Policy) -> S.Value:
  choose(id,r,search(unsigned(r),1n+S.rows(xs),xs,id,S.cell(r,2n),p))

def early(+id: Nat,tail: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(id,0n))),S.word(id),
    S.choose(S.bit(Cmp.is_le(Z.compare(id,11n))),S.word(id),tail))

def run(+xs: List<&2,List<&2,Nat>>,+id: Nat,p: S.Policy) -> S.Value:
  early(id,S.within(Nat.is_lt(id,S.rows(xs)),read(xs,id,S.row_at(xs,id),p)))

def by_flag(+flag: Bool,+n: Nat,+xs: List<&2,List<&2,Nat>>,+id: Nat,+w: Nat,+p: S.Policy) ->
  {S.bind(S.choose(S.bit(flag),S.word(6n),S.word(2n)),+f =>
     S.seq(f,NR.run(n,S.table(xs),S.word(id),S.word(w),f,f,p))) ==
   search(flag,n,xs,id,w,p) : S.Value}:
  match flag:
    case True{}: {==}
    case False{}: {==}

def by_index(+ok: Bool,+xs: List<&2,List<&2,Nat>>,+id: Nat,+r: List<&2,Nat>,+p: S.Policy) ->
  {NM.body(id,S.within(ok,S.Good{S.Row{r}}),p,
    NR.run(1n+S.rows(xs),S.table(xs),S.word(id),S.member(S.within(ok,S.Good{S.Row{r}}),2n),
      NM.first(S.within(ok,S.Good{S.Row{r}}),p),NM.first(S.within(ok,S.Good{S.Row{r}}),p),p)) ==
   early(id,S.within(ok,read(xs,id,r,p))) : S.Value}:
  match ok:
    case False{}: {==}
    case True{}:
      +v : S.Value = S.Good{S.Row{r}}
      +f = NM.first(v,p)
      +tail = NR.run(1n+S.rows(xs),S.table(xs),S.word(id),S.member(v,2n),f,f,p)
      %by_flag(unsigned(r),1n+S.rows(xs),xs,id,S.cell(r,2n),p) :
        {NM.body(id,v,p,tail) == early(id,choose(id,r,_)) : S.Value}
      {==}

def normal(+xs: List<&2,List<&2,Nat>>,+id: Nat,+p: S.Policy) ->
  {NM.run(xs,id,p) == run(xs,id,p) : S.Value}:
  by_index(Nat.is_lt(id,S.rows(xs)),xs,id,S.row_at(xs,id),p)
