import Base
import ./Semantics.bend as S
import ./Query.bend as Q
import ./Lookup.bend as D
import ./LAWS.bend as L
import ./PROOF.bend as P
import ./Target.bend as Target

def same(+order: Cmp, +island: Nat, +current: Nat, +p: S.Policy) ->
  {Q.load(1n,order,S.bit(Nat.is_eq(island,current))) ==
    S.binary(S.Eq{},p,S.within(Cmp.is_lt(order),S.word(island)),S.word(current)) : S.Value}:
  match order:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def lookup(+global: Bool, +cell: Cmp, +link: Nat, +frames: List<&2,List<&2,Nat>>, +current: Nat,
           +p: S.Policy) ->
  {S.choose(S.bit(global),S.bit(True{}),Q.load(1n,cell,
    Q.load(1n,Nat.cmp(L.wide(link),S.rows(frames)),
      S.bit(Nat.is_eq(D.field(frames,L.wide(link),38n),current))))) ==
    S.choose(S.bit(global),S.bit(True{}),P.compare(Cmp.is_lt(cell),link,frames,current,p)) : S.Value}:
  match global cell:
    case True{} _:
      {==}
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      {==}
    case False{} LT{}:
      same(Nat.cmp(L.wide(link),S.rows(frames)),D.field(frames,L.wide(link),38n),current,p)

def entry(+zero: Bool, +key: Cmp, +global: Nat, +cell: Cmp, +link: Nat,
          +frames: List<&2,List<&2,Nat>>, +current: Nat, +p: S.Policy) ->
  {S.choose(S.bit(zero),S.bit(True{}),
    Q.load(1n,key,S.choose(S.bit(Nat.is_ne(global,0n)),S.bit(True{}),Q.load(1n,cell,
      Q.load(1n,Nat.cmp(L.wide(link),S.rows(frames)),
        S.bit(Nat.is_eq(D.field(frames,L.wide(link),38n),current))))))) ==
    P.source(zero,Cmp.is_lt(key),global,Cmp.is_lt(cell),link,frames,current,p) : S.Value}:
  match zero key:
    case True{} _:
      {==}
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      {==}
    case False{} LT{}:
      lookup(Nat.is_ne(global,0n),cell,link,frames,current,p)

def Target.execution(cells,frames,keys,current,id,l,cs,fs,ks,m):
  +cells = cells
  +keys = keys
  +id = id
  +current = current
  entry(Nat.is_eq(current,0n),Nat.cmp(id,S.rows(keys)),D.field(keys,id,5n),Nat.cmp(id,S.rows(cells)),
    D.field(cells,id,1n),frames,current,S.Modulo{m})
