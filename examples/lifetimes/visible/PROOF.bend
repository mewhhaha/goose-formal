import Base
import ./Semantics.bend as S
import ./Query.bend as Q
import ./Lookup.bend as D
import ./Model.bend as Model
import ./LAWS.bend as L
import ./Safety.bend as Safety

def compare(cell: Bool, link: Nat, frames: List<&2,List<&2,Nat>>, current: Nat, p: S.Policy) -> S.Value:
  S.binary(S.Eq{},p,D.read(frames,S.widen32(S.within(cell,S.word(link))),38n),S.word(current))

def source(zero: Bool, key: Bool, global: Nat, cell: Bool, link: Nat,
           frames: List<&2,List<&2,Nat>>, current: Nat, +p: S.Policy) -> S.Value:
  S.binary(S.Or{},p,S.choose(S.bit(zero),S.bit(True{}),S.binary(S.Ne{},p,S.within(key,S.word(global)),S.word(0n))),
    compare(cell,link,frames,current,p))

def same(+frame: Bool, +island: Nat, +current: Nat) ->
  {S.predicate(S.binary(S.Eq{},S.Exact{},S.within(frame,S.word(island)),S.word(current))) ==
    Q.needed(frame,Nat.is_eq(island,current)) : Maybe<&2,Bool>}:
  match frame:
    case True{}:
      {==}
    case False{}:
      {==}

def local(+global: Bool, +cell: Bool, +link: Nat, +frames: List<&2,List<&2,Nat>>, +current: Nat) ->
  {S.predicate(S.choose(S.bit(global),S.bit(True{}),compare(cell,link,frames,current,S.Exact{}))) ==
    Q.needed(Bool.or(global,Bool.and(cell,D.inside(frames,L.wide(link)))),
      L.answer(False{},global,D.field(frames,L.wide(link),38n),current)) : Maybe<&2,Bool>}:
  match global cell:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      same(D.inside(frames,L.wide(link)),D.field(frames,L.wide(link),38n),current)

def select(+zero: Bool, +key: Bool, +global: Nat, +cell: Bool, +link: Nat,
           +frames: List<&2,List<&2,Nat>>, +current: Nat) ->
  {S.predicate(source(zero,key,global,cell,link,frames,current,S.Exact{})) ==
    Q.needed(L.valid(zero,key,Nat.is_ne(global,0n),cell,D.inside(frames,L.wide(link))),
      L.answer(zero,Nat.is_ne(global,0n),D.field(frames,L.wide(link),38n),current)) : Maybe<&2,Bool>}:
  match zero key:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      local(Nat.is_ne(global,0n),cell,link,frames,current)

def L.visible(cells,frames,keys,current,id):
  +cells = cells
  +keys = keys
  +id = id
  +current = current
  select(Nat.is_eq(current,0n),D.inside(keys,id),D.field(keys,id,5n),D.inside(cells,id),
    D.field(cells,id,1n),frames,current)

def bounds(+cell: Bool, link: Nat, rows: Nat) -> S.Value:
  S.choose(S.bit(cell),S.binary(S.Lt{},S.Exact{},S.widen32(S.within(cell,S.word(link))),S.word(rows)),
    S.bit(False{}))

def bounds_ok(+global: Bool, +cell: Bool, +link: Nat, +rows: Nat) ->
  {S.choose(S.bit(global),S.bit(True{}),bounds(cell,link,rows)) ==
    S.bit(Bool.or(global,Bool.and(cell,Nat.is_lt(L.wide(link),rows)))) : S.Value}:
  match global cell:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}

def condition(zero: Bool, +key: Bool, global: Nat, cell: Bool, link: Nat, rows: Nat) -> S.Value:
  S.choose(S.bit(zero),S.bit(True{}),S.choose(S.bit(key),
    S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},S.within(key,S.word(global)),S.word(0n)),
      bounds(cell,link,rows)),S.bit(False{})))

def condition_ok(+zero: Bool, +key: Bool, +global: Nat, +cell: Bool, +link: Nat, +rows: Nat) ->
  {condition(zero,key,global,cell,link,rows) ==
    S.bit(L.valid(zero,key,Nat.is_ne(global,0n),cell,Nat.is_lt(L.wide(link),rows))) : S.Value}:
  match zero key:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      bounds_ok(Nat.is_ne(global,0n),cell,link,rows)

def Safety.total(cells,frames,keys,current,id,ok):
  +cells = cells
  +frames = frames
  +keys = keys
  +id = id
  +current = current
  +zero = Nat.is_eq(current,0n)
  +key = D.inside(keys,id)
  +global = D.field(keys,id,5n)
  +cell = D.inside(cells,id)
  +link = D.field(cells,id,1n)
  +answer = L.answer(zero,Nat.is_ne(global,0n),D.field(frames,L.wide(link),38n),current)
  (answer,D.predicate(Model.run(cells,frames,keys,current,id),
    L.valid(zero,key,Nat.is_ne(global,0n),cell,D.inside(frames,L.wide(link))),answer,
    condition(zero,key,global,cell,link,S.rows(frames)),L.visible(cells,frames,keys,current,id),
    condition_ok(zero,key,global,cell,link,S.rows(frames)),ok))

def Safety.satisfiable():
  (Nil{},(Nil{},(Nil{},(0n,(0n,{==})))))
