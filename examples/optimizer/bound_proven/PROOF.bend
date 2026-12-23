import Base
import ./LAWS.bend as L
import ./ListLinks.bend as N
import ./Model.bend as Model
import ./ScanFlags.bend as F
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

# The two paths of the source, with each table access left open.
def flag(rows: S.Value,+xs: List<&2,List<&2,Nat>>,+ps: S.Atom) -> S.Value:
  S.chain(S.update(rows,S.Good{F.owner(4n,xs)},4n),+r => S.apply(~S.pair,r,S.Good{ps}))

def either(old: S.Value,+policy: S.Policy) -> S.Value:
  S.binary(S.BitOr{64n},policy,old,S.power(14n))

def mark(+xs: List<&2,List<&2,Nat>>,+i: Nat,+ps: S.Atom,+policy: S.Policy) -> S.Value:
  flag(S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(1n),
    either(S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.word(i),S.word(1n))),policy)))),xs,ps)

def save(full: Bool,rows: S.Value,+next: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+used: Nat,
         +need: Bool) -> S.Value:
  S.choose(S.bit(full),S.Good{S.Pair{L.program(xs),L.sink(ys,used,False{},True{})}},
    S.chain(S.update(rows,S.Good{L.sink(ys,used,False{},need)},0n),+r =>
      S.bind(S.update(next,r,1n),+r => S.apply(~S.pair,S.Good{L.program(xs)},r))))

# The source reads the count again after the store.
def update(full: Bool,rows: S.Value,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+used: Nat,+need: Bool,
           +policy: S.Policy) -> S.Value:
  S.choose(S.bit(full),S.Good{S.Pair{L.program(xs),L.sink(ys,used,False{},True{})}},
    S.chain(S.update(rows,S.Good{L.sink(ys,used,False{},need)},0n),+r =>
      S.bind(S.update(S.calculate(S.Plus{},False{},policy,S.member(r,1n),S.word(1n)),r,1n),+r =>
        S.apply(~S.pair,S.Good{L.program(xs)},r))))

def next(+used: Nat,+policy: S.Policy) -> S.Value:
  S.calculate(S.Plus{},False{},policy,S.word(used),S.word(1n))

def counted(+full: Bool,+slot: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
            +used: Nat,+need: Bool,+policy: S.Policy) ->
  {update(full,S.within(slot,S.table(zs)),xs,ys,used,need,policy) ==
    save(full,S.within(slot,S.table(zs)),next(used,policy),xs,ys,used,need) : S.Value}:
  match full slot:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def stores(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+used: Nat,+need: Bool,+node: Nat,+policy: S.Policy) ->
  {update(L.full(used,ys),S.set_row(ys,used,0n,node),xs,ys,used,need,policy) ==
    save(L.full(used,ys),S.within(Nat.is_lt(used,S.rows(ys)),S.table(S.replaced(ys,used,0n,node))),next(used,policy),
      xs,ys,used,need) : S.Value}:
  +slot = Nat.is_lt(used,S.rows(ys))
  +zs = S.replaced(ys,used,0n,node)
  %Equal.sym(S.Value,S.set_row(ys,used,0n,node),S.within(slot,S.table(zs)),N.edit(ys,used,0n,node)) :
    {update(L.full(used,ys),_,xs,ys,used,need,policy) ==
      save(L.full(used,ys),S.within(slot,S.table(zs)),next(used,policy),xs,ys,used,need) : S.Value}
  counted(L.full(used,ys),slot,xs,ys,zs,used,need,policy)

def source(serial: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+used: Nat,+need: Bool,+node: Nat,
           +policy: S.Policy) -> S.Value:
  match serial:
    case True{}: mark(xs,node,L.sink(ys,used,True{},need),policy)
    case False{}: update(L.full(used,ys),S.set_row(ys,used,0n,node),xs,ys,used,need,policy)

# The load and the store of the flags fail together.
def revised(+b: Bool,+xs: List<&2,List<&2,Nat>>,+i: Nat,+policy: S.Policy) ->
  {S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(1n),
     either(S.within(b,S.word(S.cell(S.row_at(xs,i),1n))),policy)))) ==
   S.within(b,S.set_row(xs,i,1n,L.proven(S.cell(S.row_at(xs,i),1n)))) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def marks(+xs: List<&2,List<&2,Nat>>,+i: Nat,+ps: S.Atom,+policy: S.Policy) ->
  {mark(xs,i,ps,policy) == F.edited(Nat.is_lt(i,S.rows(xs)),4n,L.marked(xs,i),ps) : S.Value}:
  +b = Nat.is_lt(i,S.rows(xs))
  +v = L.proven(S.cell(S.row_at(xs,i),1n))
  %Equal.sym(S.Value,S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(1n),
     either(S.within(b,S.word(S.cell(S.row_at(xs,i),1n))),policy)))),S.within(b,S.set_row(xs,i,1n,v)),revised(b,xs,i,policy)) :
    {flag(_,xs,ps) == F.edited(b,4n,L.marked(xs,i),ps) : S.Value}
  %Equal.sym(S.Value,S.set_row(xs,i,1n,v),S.within(b,S.table(L.marked(xs,i))),N.edit(xs,i,1n,v)) :
    {flag(S.within(b,_),xs,ps) == F.edited(b,4n,L.marked(xs,i),ps) : S.Value}
  F.saved(b,4n,xs,L.marked(xs,i),ps)

def saves(+full: Bool,+slot: Bool,+room: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+used: Nat,
          +need: Bool,+node: Nat,ok: T.Active(L.allowed(False{},False{},full,slot,room))) ->
  {save(full,S.within(slot,S.table(S.replaced(ys,used,0n,node))),S.checked(room,S.sum(64n,used,1n)),xs,ys,used,need) ==
    S.Good{L.outcome(False{},full,xs,ys,used,need,node)} : S.Value}:
  match full slot room:
    case True{} _ _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: match ok:
    case False{} False{} _: match ok:

def correct(+serial: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+used: Nat,+need: Bool,+node: Nat,
            ok: {L.requires(serial,xs,ys,used,node) == S.bit(True{}) : S.Value}) ->
  {source(serial,xs,ys,used,need,node,S.Exact{}) ==
    S.Good{L.outcome(serial,L.full(used,ys),xs,ys,used,need,node)} : S.Value}:
  match serial:
    case True{}:
      +inside = Nat.is_lt(node,S.rows(xs))
      +ps = L.sink(ys,used,True{},need)
      +out : S.Value = S.Good{S.Pair{L.program(L.marked(xs,node)),ps}}
      %Equal.sym(S.Value,mark(xs,node,ps,S.Exact{}),F.edited(inside,4n,L.marked(xs,node),ps),marks(xs,node,ps,S.Exact{})) :
        {_ == out : S.Value}
      F.present(inside,out,T.yes(S.bit(inside),ok))
    case False{}:
      +full = L.full(used,ys)
      +slot = Nat.is_lt(used,S.rows(ys))
      +room = S.safe(S.Plus{},63n,used,1n)
      %Equal.sym(S.Value,update(full,S.set_row(ys,used,0n,node),xs,ys,used,need,S.Exact{}),
         save(full,S.within(slot,S.table(S.replaced(ys,used,0n,node))),next(used,S.Exact{}),xs,ys,used,need),
         stores(xs,ys,used,need,node,S.Exact{})) :
        {_ == S.Good{L.outcome(False{},full,xs,ys,used,need,node)} : S.Value}
      saves(full,slot,room,xs,ys,used,need,node,T.yes(L.allowed(False{},False{},full,slot,room),ok))

def L.bound_proven(xs,ys,used,serial,need,node,ok):
  match serial:
    case True{}: correct(True{},xs,ys,used,need,S.bits64(node),ok)
    case False{}: correct(False{},xs,ys,used,need,S.bits64(node),ok)

def Safety.total(xs,ys,used,serial,need,node,ok):
  (L.outcome(serial,L.full(used,ys),xs,ys,used,need,S.bits64(node)),L.bound_proven(xs,ys,used,serial,need,node,ok))

def Safety.satisfiable():
  ([[0n,0n]],[[0n]],0n,False{},False{},0n,{==})
