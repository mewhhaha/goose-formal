import Base
import ./Bits.bend as B
import ./DirtyList.bend as I
import ./LiveCell.bend as V
import ./PairWrites.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z

# The fields of the lifetime state that life_set_live can write.
type Life is Data:
  Life{roots: List<&2,List<&2,Nat>>, cells: List<&2,List<&2,Nat>>, frames: List<&2,List<&2,Nat>>, clock: Nat, globals: Nat, bits: List<&2,List<&2,Nat>>, words: List<&2,List<&2,Nat>>, holding: List<&2,List<&2,Nat>>, groups: List<&2,List<&2,Nat>>, live: Nat, grown: Nat, epoch: Nat, local: List<&2,List<&2,Nat>>, nearby: List<&2,List<&2,Nat>>, dirty: List<&2,List<&2,Nat>>, marked: List<&2,List<&2,Nat>>, slots: List<&2,List<&2,Nat>>, mutated: Nat}

# The fields that it only reads.
type Fixed is Data:
  Fixed{keys: List<&2,List<&2,Nat>>, holders: List<&2,List<&2,Nat>>, discovery: Bool, island: Nat, worker: Bool, places: List<&2,List<&2,Nat>>}

def record(c: Fixed, l: Life) -> S.Atom:
  match c l:
    case Fixed{keys,holders,discovery,island,worker,places} Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}:
      S.Field{1n,S.Table{roots},S.Field{7n,S.Table{cells},S.Field{9n,S.Table{frames},S.Field{60n,S.Table{keys},S.Field{72n,S.Word{clock},S.Field{81n,S.Word{globals},S.Field{85n,S.Table{bits},S.Field{86n,S.Table{words},S.Field{87n,S.Table{holders},S.Field{88n,S.Table{holding},S.Field{89n,S.Table{groups},S.Field{121n,S.Word{live},S.Field{129n,S.Word{grown},S.Field{130n,S.Word{epoch},S.Field{143n,S.Bit{discovery},S.Field{155n,S.Word{island},S.Field{214n,S.Table{local},S.Field{215n,S.Table{nearby},S.Field{248n,S.Table{dirty},S.Field{249n,S.Table{marked},S.Field{265n,S.Table{slots},S.Field{287n,S.Bit{worker},S.Field{290n,S.Word{mutated},S.Field{315n,S.Table{places},S.EmptyRecord{}}}}}}}}}}}}}}}}}}}}}}}}}

def roots(l: Life) -> List<&2,List<&2,Nat>>:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: roots

def cells(l: Life) -> List<&2,List<&2,Nat>>:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: cells

def frames(l: Life) -> List<&2,List<&2,Nat>>:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: frames

def clock(l: Life) -> Nat:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: clock

def globals(l: Life) -> Nat:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: globals

def bits(l: Life) -> List<&2,List<&2,Nat>>:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: bits

def words(l: Life) -> List<&2,List<&2,Nat>>:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: words

def holding(l: Life) -> List<&2,List<&2,Nat>>:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: holding

def groups(l: Life) -> List<&2,List<&2,Nat>>:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: groups

def live(l: Life) -> Nat:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: live

def grown(l: Life) -> Nat:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: grown

def epoch(l: Life) -> Nat:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: epoch

def local(l: Life) -> List<&2,List<&2,Nat>>:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: local

def nearby(l: Life) -> List<&2,List<&2,Nat>>:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: nearby

def dirty(l: Life) -> List<&2,List<&2,Nat>>:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: dirty

def marked(l: Life) -> List<&2,List<&2,Nat>>:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: marked

def slots(l: Life) -> List<&2,List<&2,Nat>>:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: slots

def mutated(l: Life) -> Nat:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: mutated

def keys(c: Fixed) -> List<&2,List<&2,Nat>>:
  match c:
    case Fixed{keys,holders,discovery,island,worker,places}: keys

def holders(c: Fixed) -> List<&2,List<&2,Nat>>:
  match c:
    case Fixed{keys,holders,discovery,island,worker,places}: holders

def discovery(c: Fixed) -> Bool:
  match c:
    case Fixed{keys,holders,discovery,island,worker,places}: discovery

def island(c: Fixed) -> Nat:
  match c:
    case Fixed{keys,holders,discovery,island,worker,places}: island

def worker(c: Fixed) -> Bool:
  match c:
    case Fixed{keys,holders,discovery,island,worker,places}: worker

def places(c: Fixed) -> List<&2,List<&2,Nat>>:
  match c:
    case Fixed{keys,holders,discovery,island,worker,places}: places

# Every statement stores one field, or leaves the state as it is.
def with_roots(l: Life, next: List<&2,List<&2,Nat>>) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{next,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}

def with_cells(l: Life, next: List<&2,List<&2,Nat>>) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,next,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}

def with_frames(l: Life, next: List<&2,List<&2,Nat>>) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,next,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}

def with_clock(l: Life, next: Nat) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,next,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}

def with_globals(l: Life, next: Nat) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,clock,next,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}

def with_bits(l: Life, next: List<&2,List<&2,Nat>>) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,clock,globals,next,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}

def with_words(l: Life, next: List<&2,List<&2,Nat>>) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,clock,globals,bits,next,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}

def with_holding(l: Life, next: List<&2,List<&2,Nat>>) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,clock,globals,bits,words,next,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}

def with_groups(l: Life, next: List<&2,List<&2,Nat>>) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,clock,globals,bits,words,holding,next,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}

def with_live(l: Life, next: Nat) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,clock,globals,bits,words,holding,groups,next,grown,epoch,local,nearby,dirty,marked,slots,mutated}

def with_grown(l: Life, next: Nat) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,next,epoch,local,nearby,dirty,marked,slots,mutated}

def with_epoch(l: Life, next: Nat) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,next,local,nearby,dirty,marked,slots,mutated}

def with_local(l: Life, next: List<&2,List<&2,Nat>>) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,next,nearby,dirty,marked,slots,mutated}

def with_nearby(l: Life, next: List<&2,List<&2,Nat>>) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,next,dirty,marked,slots,mutated}

def with_dirty(l: Life, next: List<&2,List<&2,Nat>>) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,next,marked,slots,mutated}

def with_marked(l: Life, next: List<&2,List<&2,Nat>>) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,next,slots,mutated}

def with_slots(l: Life, next: List<&2,List<&2,Nat>>) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,next,mutated}

def with_mutated(l: Life, next: Nat) -> Life:
  match l:
    case Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}: Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,next}

def at(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat) -> Nat:
  S.cell(S.row_at(xs,i),k)

def more(x: Nat) -> Nat: S.sum(64n,x,1n)
def fewer(x: Nat) -> Nat: Nat.sub(x,1n)
def wide(x: Nat) -> Nat: B.extend(31n,32n,x)
def signed(+a: Nat, +b: Nat) -> Cmp: Z.order(Z.high(63n,a),Z.high(63n,b),a,b)

def raised(b: Bool, +x: Nat) -> Nat: Bool.pick(Nat,b,more(x),x)
def stored(b: Bool, new: List<&2,List<&2,Nat>>, old: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,b,new,old)

def edit(live: Bool) -> P.Edit:
  match live:
    case True{}: P.Mark{}
    case False{}: P.Clear{}

# One bit of a table of 64-bit words.
def turned(live: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> List<&2,List<&2,Nat>>:
  P.edited(edit(live),xs,P.group(i),V.mask(i))

# The summary has one bit for each word that is not zero.
def summed(live: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +w: Nat) -> List<&2,List<&2,Nat>>:
  match live:
    case True{}: turned(True{},ys,w)
    case False{}: stored(Nat.is_eq(at(xs,w,0n),0n),turned(False{},ys,w),ys)

# The tests of the function.
def changes(l: Life, x: Nat, on: Bool) -> Bool:
  V.differs(Bool.not(Nat.is_eq(at(cells(l),x,13n),0n)),on)

def outermost(l: Life, x: Nat) -> Bool: Nat.is_eq(at(cells(l),x,1n),0n)
def shared(c: Fixed, x: Nat) -> Bool: Bool.not(Nat.is_eq(at(keys(c),x,5n),0n))
def symbol(l: Life, x: Nat) -> Nat: wide(at(cells(l),x,0n))
def place(c: Fixed, l: Life, x: Nat) -> Nat: wide(at(places(c),symbol(l,x),0n))
def placed(+c: Fixed, +l: Life, +x: Nat) -> Bool:
  Bool.and(Cmp.is_ge(signed(symbol(l,x),0n)),Cmp.is_lt(signed(symbol(l,x),S.rows(places(c)))))
def chosen(+c: Fixed, +l: Life, +x: Nat) -> Bool: Bool.and(placed(c,l,x),Cmp.is_ge(signed(place(c,l,x),0n)))
def visible(+c: Fixed, +l: Life, +x: Nat) -> Bool: Bool.and(Bool.not(discovery(c)),outermost(l,x))
def holder(+c: Fixed, +x: Nat) -> Bool:
  Bool.and(Cmp.is_lt(signed(P.group(x),S.rows(holders(c)))),
    Bool.not(Nat.is_eq(B.masked(64n,at(holders(c),P.group(x),0n),V.mask(x)),0n)))
def dirty_cell(+l: Life, +x: Nat) -> Bool:
  Bool.and(Nat.is_eq(at(cells(l),x,14n),0n),Bool.not(Nat.is_eq(at(cells(l),x,5n),at(cells(l),x,4n))))
def dirty_root(+l: Life, +i: Nat) -> Bool:
  Bool.and(Bool.and(Bool.and(Nat.is_eq(at(roots(l),i,1n),0n),I.sign(at(roots(l),i,13n))),
    Nat.is_eq(B.masked(8n,at(roots(l),i,16n),2n),0n)),Bool.not(Nat.is_eq(at(roots(l),i,5n),at(roots(l),i,4n))))

# The statements in order. A test always reads the state of its statement.
def worked(+c: Fixed, +l: Life, +x: Nat) -> Life:
  with_mutated(l,raised(Bool.and(worker(c),outermost(l,x)),mutated(l)))

def counting(+b: Bool, +on: Bool, +n: Nat) -> Nat:
  Bool.pick(Nat,b,Bool.pick(Nat,on,more(n),fewer(n)),n)

def counted(+c: Fixed, +l: Life, +x: Nat, +on: Bool) -> Life:
  +b = shared(c,x)
  +l : Life = with_globals(l,raised(b,globals(l)))
  +l : Life = with_live(l,counting(b,on,live(l)))
  with_slots(l,stored(Bool.and(b,chosen(c,l,x)),turned(on,slots(l),place(c,l,x)),slots(l)))

def entered(+c: Fixed, +l: Life, +x: Nat, +on: Bool) -> Life:
  +l : Life = with_epoch(l,raised(visible(c,l,x),epoch(l)))
  +l : Life = with_clock(l,more(clock(l)))
  with_cells(l,S.replaced(cells(l),x,13n,V.byte(on)))

def listed(+l: Life, +x: Nat, +on: Bool) -> Life:
  +l : Life = with_bits(l,turned(on,bits(l),x))
  with_words(l,summed(on,bits(l),words(l),P.group(x)))

def held(+l: Life, +x: Nat, +on: Bool) -> Life:
  +l : Life = with_holding(l,turned(on,holding(l),x))
  with_groups(l,summed(on,holding(l),groups(l),P.group(x)))

def kept(+l: Life, +x: Nat, +on: Bool) -> Life:
  +l : Life = with_local(l,turned(on,local(l),x))
  with_nearby(l,summed(on,local(l),nearby(l),P.group(x)))

def grew(+c: Fixed, +l: Life) -> Life:
  +l : Life = with_grown(l,more(grown(l)))
  with_frames(l,stored(Cmp.is_gt(signed(island(c),0n)),S.replaced(frames(l),island(c),95n,more(at(frames(l),island(c),95n))),frames(l)))

def cell_marked(+l: Life, +x: Nat) -> Life:
  +l : Life = with_cells(l,S.replaced(cells(l),x,14n,1n))
  with_dirty(l,I.appended(dirty(l),x))

def root_marked(+l: Life, +i: Nat) -> Life:
  +l : Life = with_roots(l,S.replaced(roots(l),i,16n,I.raised(at(roots(l),i,16n))))
  with_marked(l,I.appended(marked(l),i))

def pick(b: Bool, new: Life, old: Life) -> Life: Bool.pick(Life,b,new,old)

def marked_both(+l: Life, +x: Nat) -> Life:
  +l : Life = pick(dirty_cell(l,x),cell_marked(l,x),l)
  +i = wide(at(cells(l),x,2n))
  pick(dirty_root(l,i),root_marked(l,i),l)

def published(+c: Fixed, +l: Life, +x: Nat) -> Life:
  +l : Life = grew(c,l)
  pick(outermost(l,x),marked_both(with_epoch(l,more(epoch(l))),x),l)

def written(+c: Fixed, +l: Life, +x: Nat, +on: Bool) -> Life:
  +l : Life = listed(l,x,on)
  +h : Life = held(l,x,on)
  +h : Life = pick(shared(c,x),h,kept(h,x,on))
  pick(holder(c,x),pick(Bool.and(on,Bool.not(discovery(c))),published(c,h,x),h),l)

def changed(+c: Fixed, +l: Life, +x: Nat, +on: Bool) -> Life:
  written(c,entered(c,counted(c,worked(c,l,x),x,on),x,on),x,on)

def final(+c: Fixed, +l: Life, +x: Nat, +on: Bool) -> Life:
  pick(changes(l,x,on),changed(c,l,x,on),l)
