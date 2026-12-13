import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Lookup.bend as D
import ./Model.bend as Model
import ./LAWS.bend as L
import ./Safety.bend as Safety

def flag(v: S.Value, +p: S.Policy) -> S.Value:
  S.binary(S.Ne{},p,S.binary(S.BitAnd{64n},p,v,S.word(16n)),S.word(0n))

def source(positive: Bool, +hit: Bool, rec: Nat, fn: Nat, nodes: List<&2,List<&2,Nat>>, +p: S.Policy) -> S.Value:
  S.choose(S.bit(positive),
    S.binary(S.Or{},p,S.binary(S.Ne{},p,S.within(hit,S.word(rec)),S.word(0n)),
      flag(D.read(nodes,S.within(hit,S.word(fn)),1n),p)),S.bit(False{}))

def branch(+rec: Bool, +hit: Bool, +v: Nat) ->
  {S.predicate(S.choose(S.bit(rec),S.bit(True{}),flag(S.within(hit,S.word(v)),S.Exact{}))) ==
    Q.needed(Bool.or(rec,hit),L.answer(True{},rec,v)) : Maybe<&2,Bool>}:
  match rec hit:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      %Equal.sym(S.Value,flag(S.word(v),S.Exact{}),S.bit(Q.matches(Q.BitAt{v,4n,59n})),
        Q.present_as(Q.BitAt{v,4n,59n},S.Exact{})) :
        {S.predicate(_) == Some{L.answer(True{},False{},v)} : Maybe<&2,Bool>}
      {==}

def choose(+pos: Bool, +hit: Bool, +rec: Nat, +fn: Nat, +nodes: List<&2,List<&2,Nat>>) ->
  {S.predicate(source(pos,hit,rec,fn,nodes,S.Exact{})) ==
    Q.needed(L.valid(pos,hit,Nat.is_ne(rec,0n),D.inside(nodes,fn)),
      L.answer(pos,Nat.is_ne(rec,0n),D.field(nodes,fn,1n))) : Maybe<&2,Bool>}:
  match pos hit:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      branch(Nat.is_ne(rec,0n),D.inside(nodes,fn),D.field(nodes,fn,1n))

def L.cyclic(nodes,frames,id):
  +id = id
  +frames = frames
  choose(Cmp.is_gt(Z.compare(id,0n)),D.inside(frames,id),D.field(frames,id,27n),D.field(frames,id,0n),nodes)

def condition(pos: Bool, +hit: Bool, rec: Nat, fn: Nat, rows: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(pos)),S.bit(True{}),S.choose(S.bit(hit),
    S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},S.within(hit,S.word(rec)),S.word(0n)),
      S.binary(S.Lt{},S.Exact{},S.within(hit,S.word(fn)),S.word(rows))),S.bit(False{})))

def condition_ok(+pos: Bool, +hit: Bool, +rec: Nat, +fn: Nat, +rows: Nat) ->
  {condition(pos,hit,rec,fn,rows) == S.bit(L.valid(pos,hit,Nat.is_ne(rec,0n),Nat.is_lt(fn,rows))) : S.Value}:
  match pos hit:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      Q.disjunction(Nat.is_ne(rec,0n),Nat.is_lt(fn,rows))

def Safety.total(nodes,frames,id,ok):
  +nodes = nodes
  +frames = frames
  +id = id
  +pos = Cmp.is_gt(Z.compare(id,0n))
  +hit = D.inside(frames,id)
  +rec = D.field(frames,id,27n)
  +fn = D.field(frames,id,0n)
  +answer = L.answer(pos,Nat.is_ne(rec,0n),D.field(nodes,fn,1n))
  (answer,D.predicate(Model.run(nodes,frames,id),L.valid(pos,hit,Nat.is_ne(rec,0n),D.inside(nodes,fn)),
    answer,condition(pos,hit,rec,fn,S.rows(nodes)),L.cyclic(nodes,frames,id),
    condition_ok(pos,hit,rec,fn,S.rows(nodes)),ok))

def Safety.satisfiable():
  (Nil{},(Nil{},(0n,{==})))
