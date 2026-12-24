import Base
import ./Bits.bend as B
import ./DirtyList.bend as I
import ./LiveCell.bend as V
import ./LiveFields.bend as A
import ./LiveSource.bend as L
import ./LiveState.bend as D
import ./MemoRows.bend as M
import ./PairWrites.bend as P
import ./RowPush.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeFrame.bend as N
import ./Token.bend as T

import ./LiveSteps.bend as K

def On(b: Bool) -> Data: {b == True{} : Bool}
def In(i: Nat, xs: List<&2,List<&2,Nat>>) -> Data: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}
def Next(x: Nat) -> Data: {S.safe(S.Plus{},63n,x,1n) == True{} : Bool}
def Fewer(+x: Nat) -> Data: {S.binary(S.SignedSub{},S.Exact{},S.word(x),S.word(1n)) == S.word(D.fewer(x)) : S.Value}
def Both(A: Data, B: Data) -> Data: +Sigma<A, _ => B>
def state(c: D.Fixed, l: D.Life) -> S.Value: S.Good{D.record(c,l)}

# The first statements with any number of bits in a word. Written out, the
# product of 64 and a length of a table is too large to check.
def tick_by(+u: Nat, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(L.more(p,v,72n),+v => L.assign_by(L.fit_src,u,p,v,x,y,r,w,b,q,h))

def visible_by(+u: Nat, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.choose(S.binary(S.And{},p,S.invert(S.member(v,143n)),L.at_root(p,v,x)),L.more(p,v,130n),v),+v => tick_by(u,p,v,x,y,r,w,b,q,h))

def shared_by(+u: Nat, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.choose(L.global(p,r),L.globals_src(p,v,x,y,r,w,b,q,h),v),+v => visible_by(u,p,v,x,y,r,w,b,q,h))

def keyed_by(+u: Nat, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.apply(~S.index,S.member(v,60n),x),+r => shared_by(u,p,v,x,y,r,w,b,q,h))

def worked_by(+u: Nat, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.choose(S.binary(S.And{},p,S.member(v,287n),L.at_root(p,v,x)),L.more(p,v,290n),v),+v => keyed_by(u,p,v,x,y,r,w,b,q,h))

def guard_by(+u: Nat, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.seq(v,S.seq(x,S.seq(y,S.choose(S.binary(S.Eq{},p,S.binary(S.Ne{},p,L.read(v,7n,x,13n),S.word(0n)),y),v,worked_by(u,p,v,x,y,r,w,b,q,h)))))

# What the statements after the clock need.
def Ready(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat) -> Data:
  Both(K.Listed(l,x),Both(K.Growing(c,l,x),Both(K.Held(c,x),Both(K.Long(l,x),K.Wide(u,l)))))

def ticked(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +next: Next(D.clock(l)), +ready: Ready(u,c,l,x)) ->
  {state(c,D.written(c,D.with_cells(D.with_clock(l,D.more(D.clock(l))),S.replaced(D.cells(l),x,13n,V.byte(on))),x,on)) == tick_by(u,S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (listed,rest) = ready
      (more,rest) = rest
      (has,rest) = rest
      (long,wide) = rest
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.with_clock(l,D.more(clock))
      %A.more_clock(c,l,next) : {state(c,D.written(c,D.with_cells(t,S.replaced(cells,x,13n,V.byte(on))),x,on)) == S.bind(_,+v => L.assign_by(L.fit_src,u,S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
      K.assigned(u,c,t,x,on,listed,more,has,long,wide)

def both_bits(+a: Bool, +b: Bool) -> {S.bit(Bool.and(a,b)) == S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def visible_asked(+c: D.Fixed, +l: D.Life, +x: Nat, +inside: In(x,D.cells(l))) ->
  {S.bit(D.visible(c,l,x)) == S.binary(S.And{},S.Exact{},S.invert(S.member(state(c,l),143n)),L.at_root(S.Exact{},state(c,l),S.word(x))) : S.Value}:
  +new = S.bit(D.visible(c,l,x))
  %A.get_discovery(c,l) : {new == S.binary(S.And{},S.Exact{},S.invert(_),L.at_root(S.Exact{},state(c,l),S.word(x))) : S.Value}
  %K.in_frame_zero(c,l,x,inside) : {new == S.binary(S.And{},S.Exact{},S.bit(Bool.not(D.discovery(c))),_) : S.Value}
  both_bits(Bool.not(D.discovery(c)),D.outermost(l,x))

def seen(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +inside: In(x,D.cells(l)), +up: Next(D.epoch(l)), +next: Next(D.clock(l)),
         +ready: Ready(u,c,D.with_epoch(l,D.raised(D.visible(c,l,x),D.epoch(l))),x)) ->
  {state(c,D.written(c,D.entered(c,l,x,on),x,on)) == visible_by(u,S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +b = D.visible(c,l,x)
      +t : D.Life = D.with_epoch(l,D.raised(b,epoch))
      +new = state(c,D.written(c,D.entered(c,l,x,on),x,on))
      %visible_asked(c,l,x,inside) : {new == S.bind(S.choose(_,L.more(S.Exact{},state(c,l),130n),state(c,l)),+v => tick_by(u,S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
      %A.more_epoch(c,l,up) : {new == S.bind(S.choose(S.bit(b),_,state(c,l)),+v => tick_by(u,S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
      %A.pick_epoch(c,l,b,D.more(epoch)) : {new == S.bind(_,+v => tick_by(u,S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
      ticked(u,c,t,x,on,next,ready)

# The bit of the symbol's slot, when the cell has a symbol with one.
def stored_when(+c: D.Fixed, +l: D.Life, +b: Bool, +xs: List<&2,List<&2,Nat>>, +y: S.Value, yes: @e:On(b) -> {state(c,D.with_slots(l,xs)) == y : S.Value}) ->
  {state(c,D.with_slots(l,D.stored(b,xs,D.slots(l)))) == S.choose(S.bit(b),y,state(c,l)) : S.Value}:
  match b:
    case True{}: yes({==})
    case False{}: A.pick_slots(c,l,False{},xs)

def stored_both(+c: D.Fixed, +l: D.Life, +a: Bool, +b: Bool, +xs: List<&2,List<&2,Nat>>, +y: S.Value, yes: @e:On(a) -> {state(c,D.with_slots(l,D.stored(b,xs,D.slots(l)))) == y : S.Value}) ->
  {state(c,D.with_slots(l,D.stored(Bool.and(a,b),xs,D.slots(l)))) == S.choose(S.bit(a),y,state(c,l)) : S.Value}:
  match a:
    case True{}: yes({==})
    case False{}: A.pick_slots(c,l,False{},xs)

def slot_turned(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +i: Nat, +ok: In(P.group(i),D.slots(l))) ->
  {state(c,D.with_slots(l,D.turned(on,D.slots(l),i))) == L.slot_bit_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(i),S.word(V.mask(i)),S.blank(),S.blank()) : S.Value}:
  match on:
    case True{}: A.edit_slots(c,l,True{},P.group(i),V.mask(i),ok)
    case False{}: A.edit_slots(c,l,False{},P.group(i),V.mask(i),ok)

def at_least_zero(i: Nat) -> Bool:
  +i = i
  Cmp.is_ge(D.signed(i,0n))
def Slotted(+l: D.Life, +i: Nat) -> Data: On(Bool.or(Bool.not(at_least_zero(i)),Nat.is_lt(P.group(i),S.rows(D.slots(l)))))

def slotted(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +i: Nat, +ok: Slotted(l,i)) ->
  {state(c,D.with_slots(l,D.stored(at_least_zero(i),D.turned(on,D.slots(l),i),D.slots(l)))) == L.slot_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(i),S.blank(),S.blank(),S.blank()) : S.Value}:
  +b = at_least_zero(i)
  +new = state(c,D.with_slots(l,D.stored(b,D.turned(on,D.slots(l),i),D.slots(l))))
  %A.one_bit(i) : {new == S.choose(S.binary(S.SignedGe{},S.Exact{},S.word(i),S.word(0n)),S.bind(_,+b => L.slot_bit_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(i),b,S.blank(),S.blank())),state(c,l)) : S.Value}
  stored_when(c,l,b,D.turned(on,D.slots(l),i),L.slot_bit_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(i),S.word(V.mask(i)),S.blank(),S.blank()),
    e => slot_turned(c,l,x,on,i,K.meant(b,Nat.is_lt(P.group(i),S.rows(D.slots(l))),e,ok)))

def place_at(c: D.Fixed, s: Nat) -> Nat: D.wide(D.at(D.places(c),s,0n))
def Placed(+c: D.Fixed, +l: D.Life, +s: Nat) -> Data:
  Both(In(s,D.places(c)),Slotted(l,place_at(c,s)))

def hidden(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +s: Nat, +ok: Placed(c,l,s)) ->
  {state(c,D.with_slots(l,D.stored(at_least_zero(place_at(c,s)),D.turned(on,D.slots(l),place_at(c,s)),D.slots(l)))) ==
   L.hidden_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(s),S.blank(),S.blank(),S.blank()) : S.Value}:
  (inside,far) = ok
  +i = place_at(c,s)
  %A.read_places(c,l,s,0n,inside) : {state(c,D.with_slots(l,D.stored(at_least_zero(i),D.turned(on,D.slots(l),i),D.slots(l)))) ==
    S.bind(S.widen32(_),+w => L.slot_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},w,S.blank(),S.blank(),S.blank())) : S.Value}
  slotted(c,l,x,on,i,far)

def in_places(+c: D.Fixed, +s: Nat) -> Bool: Bool.and(at_least_zero(s),Cmp.is_lt(D.signed(s,S.rows(D.places(c)))))

def placed(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +s: Nat, ok: @e:On(in_places(c,s)) -> Placed(c,l,s)) ->
  {state(c,D.with_slots(l,D.stored(Bool.and(in_places(c,s),at_least_zero(place_at(c,s))),D.turned(on,D.slots(l),place_at(c,s)),D.slots(l)))) ==
   L.placed_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(s),S.blank(),S.blank(),S.blank()) : S.Value}:
  +i = place_at(c,s)
  +a = in_places(c,s)
  +y = L.hidden_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(s),S.blank(),S.blank(),S.blank())
  +new = state(c,D.with_slots(l,D.stored(Bool.and(a,at_least_zero(i)),D.turned(on,D.slots(l),i),D.slots(l))))
  %A.get_places(c,l) : {new == S.choose(S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},S.word(s),S.word(0n)),S.binary(S.SignedLt{},S.Exact{},S.word(s),S.length(_))),y,state(c,l)) : S.Value}
  %both_bits(at_least_zero(s),Cmp.is_lt(D.signed(s,S.rows(D.places(c))))) : {new == S.choose(_,y,state(c,l)) : S.Value}
  stored_both(c,l,a,at_least_zero(i),D.turned(on,D.slots(l),i),y,e => hidden(c,l,x,on,s,ok(e)))

# A cell outside the table of symbols has no slot.
def Symbol(+c: D.Fixed, +l: D.Life, +x: Nat) -> Type:
  @e:On(in_places(c,D.symbol(l,x))) -> Placed(c,l,D.symbol(l,x))

def symbolled(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +inside: In(x,D.cells(l)), ok: Symbol(c,l,x)) ->
  {state(c,D.with_slots(l,D.stored(D.chosen(c,l,x),D.turned(on,D.slots(l),D.place(c,l,x)),D.slots(l)))) == L.symbol_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  %A.read_cells(c,l,x,0n,inside) : {state(c,D.with_slots(l,D.stored(D.chosen(c,l,x),D.turned(on,D.slots(l),D.place(c,l,x)),D.slots(l)))) ==
    S.bind(S.widen32(_),+w => L.placed_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},w,S.blank(),S.blank(),S.blank())) : S.Value}
  placed(c,l,x,on,D.symbol(l,x),ok)

# The number of live cells that other files can see. It must have room to
# go up, or be at least one when it goes down. b tells if x is such a cell.
def Countable(on: Bool, b: Bool, n: Nat) -> Data:
  match on b:
    case True{} b: Next(n)
    case False{} True{}: Fewer(n)
    case False{} False{}: Unit

def slot_of(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> D.Life:
  D.with_slots(l,D.stored(D.chosen(c,l,x),D.turned(on,D.slots(l),D.place(c,l,x)),D.slots(l)))

def lived(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +inside: In(x,D.cells(l)), +count: Countable(on,True{},D.live(l)), ok: Symbol(c,l,x)) ->
  {state(c,slot_of(c,D.with_live(l,Bool.pick(Nat,on,D.more(D.live(l)),D.fewer(D.live(l)))),x,on)) == L.counted_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  match l on:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated} True{}:
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +on : Bool = True{}
      +t : D.Life = D.with_live(l,D.more(live))
      %A.more_live(c,l,count) : {state(c,slot_of(c,t,x,on)) == S.bind(_,+v => L.symbol_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
      symbolled(c,t,x,on,inside,ok)
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated} False{}:
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +on : Bool = False{}
      +t : D.Life = D.with_live(l,D.fewer(live))
      %A.get_live(c,l) : {state(c,slot_of(c,t,x,on)) == S.bind(S.update(S.binary(S.SignedSub{},S.Exact{},_,S.word(1n)),state(c,l),121n),+v => L.symbol_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
      %Equal.sym(S.Value,S.binary(S.SignedSub{},S.Exact{},S.word(live),S.word(1n)),S.word(D.fewer(live)),count) :
        {state(c,slot_of(c,t,x,on)) == S.bind(S.update(_,state(c,l),121n),+v => L.symbol_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
      %A.set_live(c,l,D.fewer(live)) : {state(c,slot_of(c,t,x,on)) == S.bind(_,+v => L.symbol_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
      symbolled(c,t,x,on,inside,ok)

def counted_if(+b: Bool, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> D.Life:
  +l : D.Life = D.with_globals(l,D.raised(b,D.globals(l)))
  +l : D.Life = D.with_live(l,D.counting(b,on,D.live(l)))
  D.with_slots(l,D.stored(Bool.and(b,D.chosen(c,l,x)),D.turned(on,D.slots(l),D.place(c,l,x)),D.slots(l)))

def counted(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +b: Bool, +inside: In(x,D.cells(l)), +next: Next(D.globals(l)), +count: Countable(on,b,D.live(l)), ok: Symbol(c,l,x)) ->
  {state(c,counted_if(b,c,l,x,on)) == S.choose(S.bit(b),L.globals_src(S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()),state(c,l)) : S.Value}:
  match l b:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated} True{}:
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.with_globals(l,D.more(globals))
      %A.more_globals(c,l,next) : {state(c,counted_if(True{},c,l,x,on)) == S.bind(_,+v => L.counted_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
      lived(c,t,x,on,inside,count,ok)
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated} False{}: {==}

# What the update needs, apart from the row of the symbol.
def Fits(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> Data:
  Both(In(x,D.cells(l)),Both(In(x,D.keys(c)),Both(Next(D.globals(l)),Both(Countable(on,D.shared(c,x),D.live(l)),
    Both(Next(D.epoch(l)),Both(Next(D.clock(l)),Ready(u,c,D.with_epoch(l,D.raised(D.visible(c,l,x),D.epoch(l))),x)))))))

def after_count(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> D.Life:
  D.written(c,D.entered(c,D.counted(c,l,x,on),x,on),x,on)

def shared(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +fits: Fits(u,c,l,x,on), ok: Symbol(c,l,x)) ->
  {state(c,after_count(c,l,x,on)) == shared_by(u,S.Exact{},state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (inside,rest) = fits
      (keyed,rest) = rest
      (next,rest) = rest
      (count,rest) = rest
      (up,rest) = rest
      (tick,ready) = rest
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      %counted(c,l,x,on,D.shared(c,x),inside,next,count,ok) : {state(c,after_count(c,l,x,on)) == S.bind(_,+v => visible_by(u,S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
      seen(u,c,D.counted(c,l,x,on),x,on,inside,up,tick,ready)

def keyed(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +fits: Fits(u,c,l,x,on), ok: Symbol(c,l,x)) ->
  {state(c,after_count(c,l,x,on)) == keyed_by(u,S.Exact{},state(c,l),S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  (inside,rest) = fits
  (here,rest) = rest
  %A.get_keys(c,l) : {state(c,after_count(c,l,x,on)) == S.bind(S.apply(~S.index,_,S.word(x)),+r => shared_by(u,S.Exact{},state(c,l),S.word(x),S.bit(on),r,S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(x,S.rows(D.keys(c))),True{},here) :
    {state(c,after_count(c,l,x,on)) == S.bind(S.within(_,S.Good{S.Row{S.row_at(D.keys(c),x)}}),+r => shared_by(u,S.Exact{},state(c,l),S.word(x),S.bit(on),r,S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
  shared(u,c,l,x,on,fits,ok)

def worked_asked(+c: D.Fixed, +l: D.Life, +x: Nat, +inside: In(x,D.cells(l))) ->
  {S.bit(Bool.and(D.worker(c),D.outermost(l,x))) == S.binary(S.And{},S.Exact{},S.member(state(c,l),287n),L.at_root(S.Exact{},state(c,l),S.word(x))) : S.Value}:
  +new = S.bit(Bool.and(D.worker(c),D.outermost(l,x)))
  %A.get_worker(c,l) : {new == S.binary(S.And{},S.Exact{},_,L.at_root(S.Exact{},state(c,l),S.word(x))) : S.Value}
  %K.in_frame_zero(c,l,x,inside) : {new == S.binary(S.And{},S.Exact{},S.bit(D.worker(c)),_) : S.Value}
  both_bits(D.worker(c),D.outermost(l,x))

def worked(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +work: Next(D.mutated(l)), +fits: Fits(u,c,l,x,on), ok: Symbol(c,l,x)) ->
  {state(c,D.changed(c,l,x,on)) == worked_by(u,S.Exact{},state(c,l),S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (inside,rest) = fits
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +b = Bool.and(D.worker(c),D.outermost(l,x))
      +t : D.Life = D.with_mutated(l,D.raised(b,mutated))
      %worked_asked(c,l,x,inside) : {state(c,D.changed(c,l,x,on)) == S.bind(S.choose(_,L.more(S.Exact{},state(c,l),290n),state(c,l)),+v => keyed_by(u,S.Exact{},v,S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
      %A.more_mutated(c,l,work) : {state(c,D.changed(c,l,x,on)) == S.bind(S.choose(S.bit(b),_,state(c,l)),+v => keyed_by(u,S.Exact{},v,S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
      %A.pick_mutated(c,l,b,D.more(mutated)) : {state(c,D.changed(c,l,x,on)) == S.bind(_,+v => keyed_by(u,S.Exact{},v,S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank())) : S.Value}
      keyed(u,c,t,x,on,fits,ok)

# An unchanged cell ends the call, so only a change needs the rest.
def turned_to(+a: Bool, +on: Bool, +new: S.Value, +src: S.Value, +old: S.Value, same: @yes:On(V.differs(a,on)) -> {new == src : S.Value}) ->
  {S.choose(S.bit(V.differs(a,on)),new,old) == S.choose(S.binary(S.Eq{},S.Exact{},S.bit(a),S.bit(on)),old,src) : S.Value}:
  match a on:
    case True{} True{}: {==}
    case True{} False{}: same({==})
    case False{} True{}: same({==})
    case False{} False{}: {==}

# The whole source reaches the final state.
def reached(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +inside: In(x,D.cells(l)), +work: Next(D.mutated(l)),
            fits: @yes:On(D.changes(l,x,on)) -> Fits(u,c,l,x,on), ok: Symbol(c,l,x)) ->
  {state(c,D.final(c,l,x,on)) == guard_by(u,S.Exact{},state(c,l),S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  +a = Bool.not(Nat.is_eq(D.at(D.cells(l),x,13n),0n))
  +src = worked_by(u,S.Exact{},state(c,l),S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank())
  %A.read_cells(c,l,x,13n,inside) : {state(c,D.final(c,l,x,on)) ==
    S.choose(S.binary(S.Eq{},S.Exact{},S.binary(S.Ne{},S.Exact{},_,S.word(0n)),S.bit(on)),state(c,l),src) : S.Value}
  %turned_to(a,on,state(c,D.changed(c,l,x,on)),src,state(c,l),yes => worked(u,c,l,x,on,work,fits(yes),ok)) : {state(c,D.final(c,l,x,on)) == _ : S.Value}
  A.settle(c,D.changes(l,x,on),D.changed(c,l,x,on),l)

def words_of_64(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {guard_by(64n,p,v,x,y,r,w,b,q,h) == L.guard_src(p,v,x,y,r,w,b,q,h) : S.Value}: {==}
