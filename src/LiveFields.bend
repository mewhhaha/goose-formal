import Base
import ./Bits.bend as B
import ./DirtyList.bend as I
import ./ListLinks.bend as K
import ./LiveCell.bend as V
import ./LiveSource.bend as L
import ./LiveState.bend as D
import ./PairWrites.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Trailing.bend as T

def On(b: Bool) -> Data: {b == True{} : Bool}
def state(c: D.Fixed, l: D.Life) -> S.Value: S.Good{D.record(c,l)}

# A read of an existing row, and the edits of one element.
def read_in(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +ok: On(Nat.is_lt(i,S.rows(xs)))) ->
  {S.word(D.at(xs,i,k)) == S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.word(i),S.word(k))) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},ok) : {S.word(D.at(xs,i,k)) == S.within(_,S.word(D.at(xs,i,k))) : S.Value}
  {==}

def put_in(+xs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat, +ok: On(Nat.is_lt(i,S.rows(xs)))) ->
  {S.table(S.replaced(xs,i,k,v)) == L.put(S.table(xs),S.word(i),k,S.word(v)) : S.Value}:
  %Equal.sym(S.Value,S.set_row(xs,i,k,v),S.within(Nat.is_lt(i,S.rows(xs)),S.table(S.replaced(xs,i,k,v))),K.edit(xs,i,k,v)) :
    {S.table(S.replaced(xs,i,k,v)) == _ : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},ok) : {S.table(S.replaced(xs,i,k,v)) == S.within(_,S.table(S.replaced(xs,i,k,v))) : S.Value}
  {==}

def turned_in(+on: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +m: Nat, +ok: On(Nat.is_lt(i,S.rows(xs)))) ->
  {S.table(P.edited(D.edit(on),xs,i,m)) == L.put(S.table(xs),S.word(i),0n,S.binary(P.operator(D.edit(on)),S.Exact{},S.word(D.at(xs,i,0n)),S.word(m))) : S.Value}:
  match on:
    case True{}: put_in(xs,i,0n,P.word(P.Mark{},P.cell(xs,i),m),ok)
    case False{}: put_in(xs,i,0n,P.word(P.Clear{},P.cell(xs,i),m),ok)

def turn_in(+on: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +m: Nat, +ok: On(Nat.is_lt(i,S.rows(xs)))) ->
  {S.table(P.edited(D.edit(on),xs,i,m)) ==
   L.put(S.table(xs),S.word(i),0n,S.binary(P.operator(D.edit(on)),S.Exact{},S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.word(i),S.word(0n))),S.word(m))) : S.Value}:
  %read_in(xs,i,0n,ok) : {S.table(P.edited(D.edit(on),xs,i,m)) == L.put(S.table(xs),S.word(i),0n,S.binary(P.operator(D.edit(on)),S.Exact{},_,S.word(m))) : S.Value}
  turned_in(on,xs,i,m,ok)

def next_in(+x: Nat, +ok: On(S.safe(S.Plus{},63n,x,1n))) ->
  {S.word(D.more(x)) == S.calculate(S.Plus{},False{},S.Exact{},S.word(x),S.word(1n)) : S.Value}:
  %Equal.sym(Bool,S.safe(S.Plus{},63n,x,1n),True{},ok) : {S.word(D.more(x)) == S.checked(_,S.sum(64n,x,1n)) : S.Value}
  {==}

def count_fits(+i: Nat) ->
  {S.word(B.masked(64n,i,63n)) == S.checked_signed(S.Exact{},6n,S.binary(S.BitAnd{64n},S.Exact{},S.word(i),S.word(63n))) : S.Value}:
  +n = B.masked(64n,i,63n)
  %T.count(i) : {S.word(n) == S.within(Bool.not(_),S.word(n)) : S.Value}
  {==}

def one_bit(+x: Nat) -> {S.word(V.mask(x)) == L.bit_of(S.Exact{},S.word(1n),S.word(x)) : S.Value}:
  %count_fits(x) :
    {S.word(V.mask(x)) == S.binary(S.ShiftLeft{64n},S.Exact{},S.word(1n),S.apply(~S.narrow,S.word(6n),_)) : S.Value}
  {==}

# Choosing between two states is choosing the state.
def settle(+c: D.Fixed, +b: Bool, +new: D.Life, +old: D.Life) ->
  {state(c,D.pick(b,new,old)) == S.choose(S.bit(b),state(c,new),state(c,old)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

# Each field of the record on its own.
def get_roots(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.roots(l)) ==
   S.member(state(c,l),1n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_cells(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.cells(l)) ==
   S.member(state(c,l),7n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_frames(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.frames(l)) ==
   S.member(state(c,l),9n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_clock(+c: D.Fixed, +l: D.Life) ->
  {S.word(D.clock(l)) ==
   S.member(state(c,l),72n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_globals(+c: D.Fixed, +l: D.Life) ->
  {S.word(D.globals(l)) ==
   S.member(state(c,l),81n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_bits(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.bits(l)) ==
   S.member(state(c,l),85n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_words(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.words(l)) ==
   S.member(state(c,l),86n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_holding(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.holding(l)) ==
   S.member(state(c,l),88n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_groups(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.groups(l)) ==
   S.member(state(c,l),89n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_live(+c: D.Fixed, +l: D.Life) ->
  {S.word(D.live(l)) ==
   S.member(state(c,l),121n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_grown(+c: D.Fixed, +l: D.Life) ->
  {S.word(D.grown(l)) ==
   S.member(state(c,l),129n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_epoch(+c: D.Fixed, +l: D.Life) ->
  {S.word(D.epoch(l)) ==
   S.member(state(c,l),130n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_local(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.local(l)) ==
   S.member(state(c,l),214n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_nearby(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.nearby(l)) ==
   S.member(state(c,l),215n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_dirty(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.dirty(l)) ==
   S.member(state(c,l),248n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_marked(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.marked(l)) ==
   S.member(state(c,l),249n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_slots(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.slots(l)) ==
   S.member(state(c,l),265n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_mutated(+c: D.Fixed, +l: D.Life) ->
  {S.word(D.mutated(l)) ==
   S.member(state(c,l),290n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_keys(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.keys(c)) ==
   S.member(state(c,l),60n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_holders(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.holders(c)) ==
   S.member(state(c,l),87n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_discovery(+c: D.Fixed, +l: D.Life) ->
  {S.bit(D.discovery(c)) ==
   S.member(state(c,l),143n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_island(+c: D.Fixed, +l: D.Life) ->
  {S.word(D.island(c)) ==
   S.member(state(c,l),155n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_worker(+c: D.Fixed, +l: D.Life) ->
  {S.bit(D.worker(c)) ==
   S.member(state(c,l),287n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def get_places(+c: D.Fixed, +l: D.Life) ->
  {S.table(D.places(c)) ==
   S.member(state(c,l),315n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_roots(+c: D.Fixed, +l: D.Life, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_roots(l,v)) ==
   S.update(S.table(v),state(c,l),1n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_cells(+c: D.Fixed, +l: D.Life, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_cells(l,v)) ==
   S.update(S.table(v),state(c,l),7n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_frames(+c: D.Fixed, +l: D.Life, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_frames(l,v)) ==
   S.update(S.table(v),state(c,l),9n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_clock(+c: D.Fixed, +l: D.Life, +v: Nat) ->
  {state(c,D.with_clock(l,v)) ==
   S.update(S.word(v),state(c,l),72n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_globals(+c: D.Fixed, +l: D.Life, +v: Nat) ->
  {state(c,D.with_globals(l,v)) ==
   S.update(S.word(v),state(c,l),81n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_bits(+c: D.Fixed, +l: D.Life, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_bits(l,v)) ==
   S.update(S.table(v),state(c,l),85n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_words(+c: D.Fixed, +l: D.Life, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_words(l,v)) ==
   S.update(S.table(v),state(c,l),86n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_holding(+c: D.Fixed, +l: D.Life, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_holding(l,v)) ==
   S.update(S.table(v),state(c,l),88n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_groups(+c: D.Fixed, +l: D.Life, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_groups(l,v)) ==
   S.update(S.table(v),state(c,l),89n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_live(+c: D.Fixed, +l: D.Life, +v: Nat) ->
  {state(c,D.with_live(l,v)) ==
   S.update(S.word(v),state(c,l),121n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_grown(+c: D.Fixed, +l: D.Life, +v: Nat) ->
  {state(c,D.with_grown(l,v)) ==
   S.update(S.word(v),state(c,l),129n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_epoch(+c: D.Fixed, +l: D.Life, +v: Nat) ->
  {state(c,D.with_epoch(l,v)) ==
   S.update(S.word(v),state(c,l),130n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_local(+c: D.Fixed, +l: D.Life, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_local(l,v)) ==
   S.update(S.table(v),state(c,l),214n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_nearby(+c: D.Fixed, +l: D.Life, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_nearby(l,v)) ==
   S.update(S.table(v),state(c,l),215n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_dirty(+c: D.Fixed, +l: D.Life, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_dirty(l,v)) ==
   S.update(S.table(v),state(c,l),248n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_marked(+c: D.Fixed, +l: D.Life, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_marked(l,v)) ==
   S.update(S.table(v),state(c,l),249n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_slots(+c: D.Fixed, +l: D.Life, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_slots(l,v)) ==
   S.update(S.table(v),state(c,l),265n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def set_mutated(+c: D.Fixed, +l: D.Life, +v: Nat) ->
  {state(c,D.with_mutated(l,v)) ==
   S.update(S.word(v),state(c,l),290n) : S.Value}:
  match c l:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: {==}

def more_clock(+c: D.Fixed, +l: D.Life, +ok: On(S.safe(S.Plus{},63n,D.clock(l),1n))) ->
  {state(c,D.with_clock(l,D.more(D.clock(l)))) ==
   L.more(S.Exact{},state(c,l),72n) : S.Value}:
  %get_clock(c,l) : {state(c,D.with_clock(l,D.more(D.clock(l)))) == S.update(S.calculate(S.Plus{},False{},S.Exact{},_,S.word(1n)),state(c,l),72n) : S.Value}
  %next_in(D.clock(l),ok) : {state(c,D.with_clock(l,D.more(D.clock(l)))) == S.update(_,state(c,l),72n) : S.Value}
  set_clock(c,l,D.more(D.clock(l)))

def more_globals(+c: D.Fixed, +l: D.Life, +ok: On(S.safe(S.Plus{},63n,D.globals(l),1n))) ->
  {state(c,D.with_globals(l,D.more(D.globals(l)))) ==
   L.more(S.Exact{},state(c,l),81n) : S.Value}:
  %get_globals(c,l) : {state(c,D.with_globals(l,D.more(D.globals(l)))) == S.update(S.calculate(S.Plus{},False{},S.Exact{},_,S.word(1n)),state(c,l),81n) : S.Value}
  %next_in(D.globals(l),ok) : {state(c,D.with_globals(l,D.more(D.globals(l)))) == S.update(_,state(c,l),81n) : S.Value}
  set_globals(c,l,D.more(D.globals(l)))

def more_live(+c: D.Fixed, +l: D.Life, +ok: On(S.safe(S.Plus{},63n,D.live(l),1n))) ->
  {state(c,D.with_live(l,D.more(D.live(l)))) ==
   L.more(S.Exact{},state(c,l),121n) : S.Value}:
  %get_live(c,l) : {state(c,D.with_live(l,D.more(D.live(l)))) == S.update(S.calculate(S.Plus{},False{},S.Exact{},_,S.word(1n)),state(c,l),121n) : S.Value}
  %next_in(D.live(l),ok) : {state(c,D.with_live(l,D.more(D.live(l)))) == S.update(_,state(c,l),121n) : S.Value}
  set_live(c,l,D.more(D.live(l)))

def more_grown(+c: D.Fixed, +l: D.Life, +ok: On(S.safe(S.Plus{},63n,D.grown(l),1n))) ->
  {state(c,D.with_grown(l,D.more(D.grown(l)))) ==
   L.more(S.Exact{},state(c,l),129n) : S.Value}:
  %get_grown(c,l) : {state(c,D.with_grown(l,D.more(D.grown(l)))) == S.update(S.calculate(S.Plus{},False{},S.Exact{},_,S.word(1n)),state(c,l),129n) : S.Value}
  %next_in(D.grown(l),ok) : {state(c,D.with_grown(l,D.more(D.grown(l)))) == S.update(_,state(c,l),129n) : S.Value}
  set_grown(c,l,D.more(D.grown(l)))

def more_epoch(+c: D.Fixed, +l: D.Life, +ok: On(S.safe(S.Plus{},63n,D.epoch(l),1n))) ->
  {state(c,D.with_epoch(l,D.more(D.epoch(l)))) ==
   L.more(S.Exact{},state(c,l),130n) : S.Value}:
  %get_epoch(c,l) : {state(c,D.with_epoch(l,D.more(D.epoch(l)))) == S.update(S.calculate(S.Plus{},False{},S.Exact{},_,S.word(1n)),state(c,l),130n) : S.Value}
  %next_in(D.epoch(l),ok) : {state(c,D.with_epoch(l,D.more(D.epoch(l)))) == S.update(_,state(c,l),130n) : S.Value}
  set_epoch(c,l,D.more(D.epoch(l)))

def more_mutated(+c: D.Fixed, +l: D.Life, +ok: On(S.safe(S.Plus{},63n,D.mutated(l),1n))) ->
  {state(c,D.with_mutated(l,D.more(D.mutated(l)))) ==
   L.more(S.Exact{},state(c,l),290n) : S.Value}:
  %get_mutated(c,l) : {state(c,D.with_mutated(l,D.more(D.mutated(l)))) == S.update(S.calculate(S.Plus{},False{},S.Exact{},_,S.word(1n)),state(c,l),290n) : S.Value}
  %next_in(D.mutated(l),ok) : {state(c,D.with_mutated(l,D.more(D.mutated(l)))) == S.update(_,state(c,l),290n) : S.Value}
  set_mutated(c,l,D.more(D.mutated(l)))

def read_roots(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.roots(l))))) ->
  {S.word(D.at(D.roots(l),i,j)) ==
   L.read(state(c,l),1n,S.word(i),j) : S.Value}:
  %get_roots(c,l) : {S.word(D.at(D.roots(l),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.roots(l),i,j,ok)

def read_cells(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.cells(l))))) ->
  {S.word(D.at(D.cells(l),i,j)) ==
   L.read(state(c,l),7n,S.word(i),j) : S.Value}:
  %get_cells(c,l) : {S.word(D.at(D.cells(l),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.cells(l),i,j,ok)

def read_frames(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.frames(l))))) ->
  {S.word(D.at(D.frames(l),i,j)) ==
   L.read(state(c,l),9n,S.word(i),j) : S.Value}:
  %get_frames(c,l) : {S.word(D.at(D.frames(l),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.frames(l),i,j,ok)

def read_bits(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.bits(l))))) ->
  {S.word(D.at(D.bits(l),i,j)) ==
   L.read(state(c,l),85n,S.word(i),j) : S.Value}:
  %get_bits(c,l) : {S.word(D.at(D.bits(l),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.bits(l),i,j,ok)

def read_words(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.words(l))))) ->
  {S.word(D.at(D.words(l),i,j)) ==
   L.read(state(c,l),86n,S.word(i),j) : S.Value}:
  %get_words(c,l) : {S.word(D.at(D.words(l),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.words(l),i,j,ok)

def read_holding(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.holding(l))))) ->
  {S.word(D.at(D.holding(l),i,j)) ==
   L.read(state(c,l),88n,S.word(i),j) : S.Value}:
  %get_holding(c,l) : {S.word(D.at(D.holding(l),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.holding(l),i,j,ok)

def read_groups(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.groups(l))))) ->
  {S.word(D.at(D.groups(l),i,j)) ==
   L.read(state(c,l),89n,S.word(i),j) : S.Value}:
  %get_groups(c,l) : {S.word(D.at(D.groups(l),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.groups(l),i,j,ok)

def read_local(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.local(l))))) ->
  {S.word(D.at(D.local(l),i,j)) ==
   L.read(state(c,l),214n,S.word(i),j) : S.Value}:
  %get_local(c,l) : {S.word(D.at(D.local(l),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.local(l),i,j,ok)

def read_nearby(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.nearby(l))))) ->
  {S.word(D.at(D.nearby(l),i,j)) ==
   L.read(state(c,l),215n,S.word(i),j) : S.Value}:
  %get_nearby(c,l) : {S.word(D.at(D.nearby(l),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.nearby(l),i,j,ok)

def read_dirty(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.dirty(l))))) ->
  {S.word(D.at(D.dirty(l),i,j)) ==
   L.read(state(c,l),248n,S.word(i),j) : S.Value}:
  %get_dirty(c,l) : {S.word(D.at(D.dirty(l),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.dirty(l),i,j,ok)

def read_marked(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.marked(l))))) ->
  {S.word(D.at(D.marked(l),i,j)) ==
   L.read(state(c,l),249n,S.word(i),j) : S.Value}:
  %get_marked(c,l) : {S.word(D.at(D.marked(l),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.marked(l),i,j,ok)

def read_slots(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.slots(l))))) ->
  {S.word(D.at(D.slots(l),i,j)) ==
   L.read(state(c,l),265n,S.word(i),j) : S.Value}:
  %get_slots(c,l) : {S.word(D.at(D.slots(l),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.slots(l),i,j,ok)

def read_keys(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.keys(c))))) ->
  {S.word(D.at(D.keys(c),i,j)) ==
   L.read(state(c,l),60n,S.word(i),j) : S.Value}:
  %get_keys(c,l) : {S.word(D.at(D.keys(c),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.keys(c),i,j,ok)

def read_holders(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.holders(c))))) ->
  {S.word(D.at(D.holders(c),i,j)) ==
   L.read(state(c,l),87n,S.word(i),j) : S.Value}:
  %get_holders(c,l) : {S.word(D.at(D.holders(c),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.holders(c),i,j,ok)

def read_places(+c: D.Fixed, +l: D.Life, +i: Nat, +j: Nat, +ok: On(Nat.is_lt(i,S.rows(D.places(c))))) ->
  {S.word(D.at(D.places(c),i,j)) ==
   L.read(state(c,l),315n,S.word(i),j) : S.Value}:
  %get_places(c,l) : {S.word(D.at(D.places(c),i,j)) == S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(j))) : S.Value}
  read_in(D.places(c),i,j,ok)

def edit_bits(+c: D.Fixed, +l: D.Life, +on: Bool, +i: Nat, +m: Nat, +ok: On(Nat.is_lt(i,S.rows(D.bits(l))))) ->
  {state(c,D.with_bits(l,P.edited(D.edit(on),D.bits(l),i,m))) ==
   L.edit(S.Exact{},P.operator(D.edit(on)),state(c,l),85n,S.word(i),S.word(m)) : S.Value}:
  %get_bits(c,l) : {state(c,D.with_bits(l,P.edited(D.edit(on),D.bits(l),i,m))) ==
     S.update(L.put(_,S.word(i),0n,S.binary(P.operator(D.edit(on)),S.Exact{},S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(0n))),S.word(m))),state(c,l),85n) : S.Value}
  %turn_in(on,D.bits(l),i,m,ok) : {state(c,D.with_bits(l,P.edited(D.edit(on),D.bits(l),i,m))) == S.update(_,state(c,l),85n) : S.Value}
  set_bits(c,l,P.edited(D.edit(on),D.bits(l),i,m))

def edit_words(+c: D.Fixed, +l: D.Life, +on: Bool, +i: Nat, +m: Nat, +ok: On(Nat.is_lt(i,S.rows(D.words(l))))) ->
  {state(c,D.with_words(l,P.edited(D.edit(on),D.words(l),i,m))) ==
   L.edit(S.Exact{},P.operator(D.edit(on)),state(c,l),86n,S.word(i),S.word(m)) : S.Value}:
  %get_words(c,l) : {state(c,D.with_words(l,P.edited(D.edit(on),D.words(l),i,m))) ==
     S.update(L.put(_,S.word(i),0n,S.binary(P.operator(D.edit(on)),S.Exact{},S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(0n))),S.word(m))),state(c,l),86n) : S.Value}
  %turn_in(on,D.words(l),i,m,ok) : {state(c,D.with_words(l,P.edited(D.edit(on),D.words(l),i,m))) == S.update(_,state(c,l),86n) : S.Value}
  set_words(c,l,P.edited(D.edit(on),D.words(l),i,m))

def edit_holding(+c: D.Fixed, +l: D.Life, +on: Bool, +i: Nat, +m: Nat, +ok: On(Nat.is_lt(i,S.rows(D.holding(l))))) ->
  {state(c,D.with_holding(l,P.edited(D.edit(on),D.holding(l),i,m))) ==
   L.edit(S.Exact{},P.operator(D.edit(on)),state(c,l),88n,S.word(i),S.word(m)) : S.Value}:
  %get_holding(c,l) : {state(c,D.with_holding(l,P.edited(D.edit(on),D.holding(l),i,m))) ==
     S.update(L.put(_,S.word(i),0n,S.binary(P.operator(D.edit(on)),S.Exact{},S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(0n))),S.word(m))),state(c,l),88n) : S.Value}
  %turn_in(on,D.holding(l),i,m,ok) : {state(c,D.with_holding(l,P.edited(D.edit(on),D.holding(l),i,m))) == S.update(_,state(c,l),88n) : S.Value}
  set_holding(c,l,P.edited(D.edit(on),D.holding(l),i,m))

def edit_groups(+c: D.Fixed, +l: D.Life, +on: Bool, +i: Nat, +m: Nat, +ok: On(Nat.is_lt(i,S.rows(D.groups(l))))) ->
  {state(c,D.with_groups(l,P.edited(D.edit(on),D.groups(l),i,m))) ==
   L.edit(S.Exact{},P.operator(D.edit(on)),state(c,l),89n,S.word(i),S.word(m)) : S.Value}:
  %get_groups(c,l) : {state(c,D.with_groups(l,P.edited(D.edit(on),D.groups(l),i,m))) ==
     S.update(L.put(_,S.word(i),0n,S.binary(P.operator(D.edit(on)),S.Exact{},S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(0n))),S.word(m))),state(c,l),89n) : S.Value}
  %turn_in(on,D.groups(l),i,m,ok) : {state(c,D.with_groups(l,P.edited(D.edit(on),D.groups(l),i,m))) == S.update(_,state(c,l),89n) : S.Value}
  set_groups(c,l,P.edited(D.edit(on),D.groups(l),i,m))

def edit_local(+c: D.Fixed, +l: D.Life, +on: Bool, +i: Nat, +m: Nat, +ok: On(Nat.is_lt(i,S.rows(D.local(l))))) ->
  {state(c,D.with_local(l,P.edited(D.edit(on),D.local(l),i,m))) ==
   L.edit(S.Exact{},P.operator(D.edit(on)),state(c,l),214n,S.word(i),S.word(m)) : S.Value}:
  %get_local(c,l) : {state(c,D.with_local(l,P.edited(D.edit(on),D.local(l),i,m))) ==
     S.update(L.put(_,S.word(i),0n,S.binary(P.operator(D.edit(on)),S.Exact{},S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(0n))),S.word(m))),state(c,l),214n) : S.Value}
  %turn_in(on,D.local(l),i,m,ok) : {state(c,D.with_local(l,P.edited(D.edit(on),D.local(l),i,m))) == S.update(_,state(c,l),214n) : S.Value}
  set_local(c,l,P.edited(D.edit(on),D.local(l),i,m))

def edit_nearby(+c: D.Fixed, +l: D.Life, +on: Bool, +i: Nat, +m: Nat, +ok: On(Nat.is_lt(i,S.rows(D.nearby(l))))) ->
  {state(c,D.with_nearby(l,P.edited(D.edit(on),D.nearby(l),i,m))) ==
   L.edit(S.Exact{},P.operator(D.edit(on)),state(c,l),215n,S.word(i),S.word(m)) : S.Value}:
  %get_nearby(c,l) : {state(c,D.with_nearby(l,P.edited(D.edit(on),D.nearby(l),i,m))) ==
     S.update(L.put(_,S.word(i),0n,S.binary(P.operator(D.edit(on)),S.Exact{},S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(0n))),S.word(m))),state(c,l),215n) : S.Value}
  %turn_in(on,D.nearby(l),i,m,ok) : {state(c,D.with_nearby(l,P.edited(D.edit(on),D.nearby(l),i,m))) == S.update(_,state(c,l),215n) : S.Value}
  set_nearby(c,l,P.edited(D.edit(on),D.nearby(l),i,m))

def edit_slots(+c: D.Fixed, +l: D.Life, +on: Bool, +i: Nat, +m: Nat, +ok: On(Nat.is_lt(i,S.rows(D.slots(l))))) ->
  {state(c,D.with_slots(l,P.edited(D.edit(on),D.slots(l),i,m))) ==
   L.edit(S.Exact{},P.operator(D.edit(on)),state(c,l),265n,S.word(i),S.word(m)) : S.Value}:
  %get_slots(c,l) : {state(c,D.with_slots(l,P.edited(D.edit(on),D.slots(l),i,m))) ==
     S.update(L.put(_,S.word(i),0n,S.binary(P.operator(D.edit(on)),S.Exact{},S.apply(~S.column,_,S.apply(~S.pair,S.word(i),S.word(0n))),S.word(m))),state(c,l),265n) : S.Value}
  %turn_in(on,D.slots(l),i,m,ok) : {state(c,D.with_slots(l,P.edited(D.edit(on),D.slots(l),i,m))) == S.update(_,state(c,l),265n) : S.Value}
  set_slots(c,l,P.edited(D.edit(on),D.slots(l),i,m))

def pick_roots(+c: D.Fixed, +l: D.Life, +b: Bool, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_roots(l,Bool.pick(List<&2,List<&2,Nat>>,b,v,D.roots(l)))) ==
   S.choose(S.bit(b),state(c,D.with_roots(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_cells(+c: D.Fixed, +l: D.Life, +b: Bool, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_cells(l,Bool.pick(List<&2,List<&2,Nat>>,b,v,D.cells(l)))) ==
   S.choose(S.bit(b),state(c,D.with_cells(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_frames(+c: D.Fixed, +l: D.Life, +b: Bool, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_frames(l,Bool.pick(List<&2,List<&2,Nat>>,b,v,D.frames(l)))) ==
   S.choose(S.bit(b),state(c,D.with_frames(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_clock(+c: D.Fixed, +l: D.Life, +b: Bool, +v: Nat) ->
  {state(c,D.with_clock(l,Bool.pick(Nat,b,v,D.clock(l)))) ==
   S.choose(S.bit(b),state(c,D.with_clock(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_globals(+c: D.Fixed, +l: D.Life, +b: Bool, +v: Nat) ->
  {state(c,D.with_globals(l,Bool.pick(Nat,b,v,D.globals(l)))) ==
   S.choose(S.bit(b),state(c,D.with_globals(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_bits(+c: D.Fixed, +l: D.Life, +b: Bool, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_bits(l,Bool.pick(List<&2,List<&2,Nat>>,b,v,D.bits(l)))) ==
   S.choose(S.bit(b),state(c,D.with_bits(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_words(+c: D.Fixed, +l: D.Life, +b: Bool, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_words(l,Bool.pick(List<&2,List<&2,Nat>>,b,v,D.words(l)))) ==
   S.choose(S.bit(b),state(c,D.with_words(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_holding(+c: D.Fixed, +l: D.Life, +b: Bool, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_holding(l,Bool.pick(List<&2,List<&2,Nat>>,b,v,D.holding(l)))) ==
   S.choose(S.bit(b),state(c,D.with_holding(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_groups(+c: D.Fixed, +l: D.Life, +b: Bool, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_groups(l,Bool.pick(List<&2,List<&2,Nat>>,b,v,D.groups(l)))) ==
   S.choose(S.bit(b),state(c,D.with_groups(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_live(+c: D.Fixed, +l: D.Life, +b: Bool, +v: Nat) ->
  {state(c,D.with_live(l,Bool.pick(Nat,b,v,D.live(l)))) ==
   S.choose(S.bit(b),state(c,D.with_live(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_grown(+c: D.Fixed, +l: D.Life, +b: Bool, +v: Nat) ->
  {state(c,D.with_grown(l,Bool.pick(Nat,b,v,D.grown(l)))) ==
   S.choose(S.bit(b),state(c,D.with_grown(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_epoch(+c: D.Fixed, +l: D.Life, +b: Bool, +v: Nat) ->
  {state(c,D.with_epoch(l,Bool.pick(Nat,b,v,D.epoch(l)))) ==
   S.choose(S.bit(b),state(c,D.with_epoch(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_local(+c: D.Fixed, +l: D.Life, +b: Bool, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_local(l,Bool.pick(List<&2,List<&2,Nat>>,b,v,D.local(l)))) ==
   S.choose(S.bit(b),state(c,D.with_local(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_nearby(+c: D.Fixed, +l: D.Life, +b: Bool, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_nearby(l,Bool.pick(List<&2,List<&2,Nat>>,b,v,D.nearby(l)))) ==
   S.choose(S.bit(b),state(c,D.with_nearby(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_dirty(+c: D.Fixed, +l: D.Life, +b: Bool, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_dirty(l,Bool.pick(List<&2,List<&2,Nat>>,b,v,D.dirty(l)))) ==
   S.choose(S.bit(b),state(c,D.with_dirty(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_marked(+c: D.Fixed, +l: D.Life, +b: Bool, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_marked(l,Bool.pick(List<&2,List<&2,Nat>>,b,v,D.marked(l)))) ==
   S.choose(S.bit(b),state(c,D.with_marked(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_slots(+c: D.Fixed, +l: D.Life, +b: Bool, +v: List<&2,List<&2,Nat>>) ->
  {state(c,D.with_slots(l,Bool.pick(List<&2,List<&2,Nat>>,b,v,D.slots(l)))) ==
   S.choose(S.bit(b),state(c,D.with_slots(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

def pick_mutated(+c: D.Fixed, +l: D.Life, +b: Bool, +v: Nat) ->
  {state(c,D.with_mutated(l,Bool.pick(Nat,b,v,D.mutated(l)))) ==
   S.choose(S.bit(b),state(c,D.with_mutated(l,v)),state(c,l)) : S.Value}:
  match c l b:
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} True{}: {==}
    case D.Fixed{keys,holders,discovery,island,worker,places} D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated} False{}: {==}

