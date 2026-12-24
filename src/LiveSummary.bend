import Base
import ./BitmapChange.bend as C
import ./LiveCell.bend as V
import ./LiveState.bend as D
import ./PairWrites.bend as P
import ./Semantics.bend as S
import ./Token.bend as K

def Both(A: Data, B: Data) -> Data: +Sigma<A, _ => B>
def Good(t: Nat, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> Data: {S.bitmap_valid(xs,ys,t) == True{} : Bool}

# Each summary word has one bit for each nonempty word of its group.
# t is any cursor that a later scan may start from.
def Exact(+t: Nat, +l: D.Life) -> Data:
  Both(Good(t,D.bits(l),D.words(l)),Both(Good(t,D.holding(l),D.groups(l)),Good(t,D.local(l),D.nearby(l))))

# Row x has a word in each of the three tables.
def There(+l: D.Life, +x: Nat) -> Data:
  Both(C.Less(P.group(x),S.rows(D.bits(l))),Both(C.Less(P.group(x),S.rows(D.holding(l))),C.Less(P.group(x),S.rows(D.local(l)))))

def pair(+on: Bool, +t: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +x: Nat, +ok: Good(t,xs,ys), +inside: C.Less(P.group(x),S.rows(xs))) ->
  Good(t,D.turned(on,xs,x),D.summed(on,D.turned(on,xs,x),ys,P.group(x))):
  match on:
    case True{}: C.valid(True{},xs,ys,t,P.group(x),x,ok,inside)
    case False{}: C.valid(False{},xs,ys,t,P.group(x),x,ok,inside)

def either(+t: Nat, +b: Bool, +new: D.Life, +old: D.Life, +a: Exact(t,new), +o: Exact(t,old)) -> Exact(t,D.pick(b,new,old)):
  match b:
    case True{}: a
    case False{}: o

def mutated(+t: Nat, +n: Nat, +l: D.Life, +ok: Exact(t,l)) -> Exact(t,D.with_mutated(l,n)):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}: ok

def counted(+t: Nat, +c: D.Fixed, +x: Nat, +on: Bool, +l: D.Life, +ok: Exact(t,l)) -> Exact(t,D.counted(c,l,x,on)):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}: ok

def entered(+t: Nat, +c: D.Fixed, +x: Nat, +on: Bool, +l: D.Life, +ok: Exact(t,l)) -> Exact(t,D.entered(c,l,x,on)):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}: ok

def grew(+t: Nat, +c: D.Fixed, +l: D.Life, +ok: Exact(t,l)) -> Exact(t,D.grew(c,l)):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}: ok

def later(+t: Nat, +n: Nat, +l: D.Life, +ok: Exact(t,l)) -> Exact(t,D.with_epoch(l,n)):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}: ok

def cell(+t: Nat, +x: Nat, +l: D.Life, +ok: Exact(t,l)) -> Exact(t,D.cell_marked(l,x)):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}: ok

def root(+t: Nat, +i: Nat, +l: D.Life, +ok: Exact(t,l)) -> Exact(t,D.root_marked(l,i)):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}: ok

def there_worked(+t: Nat, +c: D.Fixed, +x: Nat, +l: D.Life, +ok: There(l,x)) -> There(D.worked(c,l,x),x):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}: ok

def there_counted(+t: Nat, +c: D.Fixed, +x: Nat, +on: Bool, +l: D.Life, +ok: There(l,x)) -> There(D.counted(c,l,x,on),x):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}: ok

def there_entered(+t: Nat, +c: D.Fixed, +x: Nat, +on: Bool, +l: D.Life, +ok: There(l,x)) -> There(D.entered(c,l,x,on),x):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}: ok

def listed(+t: Nat, +l: D.Life, +x: Nat, +on: Bool, +ok: Exact(t,l), +at: There(l,x)) -> Exact(t,D.listed(l,x,on)):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (a,rest) = ok
      (b,d) = rest
      (i,rest) = at
      (j,k) = rest
      (pair(on,t,bits,words,x,a,i),(b,d))

def held(+t: Nat, +l: D.Life, +x: Nat, +on: Bool, +ok: Exact(t,l), +at: There(l,x)) -> Exact(t,D.held(D.listed(l,x,on),x,on)):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (a,rest) = ok
      (b,d) = rest
      (i,rest) = at
      (j,k) = rest
      (pair(on,t,bits,words,x,a,i),(pair(on,t,holding,groups,x,b,j),d))

def kept(+t: Nat, +l: D.Life, +x: Nat, +on: Bool, +ok: Exact(t,l), +at: There(l,x)) -> Exact(t,D.kept(D.held(D.listed(l,x,on),x,on),x,on)):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (a,rest) = ok
      (b,d) = rest
      (i,rest) = at
      (j,k) = rest
      (pair(on,t,bits,words,x,a,i),(pair(on,t,holding,groups,x,b,j),pair(on,t,local,nearby,x,d,k)))

def marked(+t: Nat, +l: D.Life, +x: Nat, +ok: Exact(t,l)) -> Exact(t,D.marked_both(l,x)):
  +m : D.Life = D.pick(D.dirty_cell(l,x),D.cell_marked(l,x),l)
  +i = D.wide(D.at(D.cells(m),x,2n))
  +one : Exact(t,m) = either(t,D.dirty_cell(l,x),D.cell_marked(l,x),l,cell(t,x,l,ok),ok)
  either(t,D.dirty_root(m,i),D.root_marked(m,i),m,root(t,i,m,one),one)

def published(+t: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +ok: Exact(t,l)) -> Exact(t,D.published(c,l,x)):
  +m : D.Life = D.grew(c,l)
  +one : Exact(t,m) = grew(t,c,l,ok)
  +n : D.Life = D.with_epoch(m,D.more(D.epoch(m)))
  either(t,D.outermost(m,x),D.marked_both(n,x),m,marked(t,n,x,later(t,D.more(D.epoch(m)),m,one)),one)

def written(+t: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Exact(t,l), +at: There(l,x)) -> Exact(t,D.written(c,l,x,on)):
  +m : D.Life = D.listed(l,x,on)
  +h : D.Life = D.held(m,x,on)
  +n : D.Life = D.pick(D.shared(c,x),h,D.kept(h,x,on))
  +two : Exact(t,n) = either(t,D.shared(c,x),h,D.kept(h,x,on),held(t,l,x,on,ok,at),kept(t,l,x,on,ok,at))
  +b = Bool.and(on,Bool.not(D.discovery(c)))
  either(t,D.holder(c,x),D.pick(b,D.published(c,n,x),n),m,either(t,b,D.published(c,n,x),n,published(t,c,n,x,two),two),listed(t,l,x,on,ok,at))

def final(+t: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Exact(t,l), +at: There(l,x)) -> Exact(t,D.final(c,l,x,on)):
  +w : D.Life = D.worked(c,l,x)
  +n : D.Life = D.counted(c,w,x,on)
  +e : D.Life = D.entered(c,n,x,on)
  +a : Exact(t,w) = mutated(t,D.raised(Bool.and(D.worker(c),D.outermost(l,x)),D.mutated(l)),l,ok)
  +i : There(w,x) = there_worked(t,c,x,l,at)
  +b : Exact(t,n) = counted(t,c,x,on,w,a)
  +j : There(n,x) = there_counted(t,c,x,on,w,i)
  either(t,D.changes(l,x,on),D.changed(c,l,x,on),l,written(t,c,e,x,on,entered(t,c,x,on,n,b),there_entered(t,c,x,on,n,j)),ok)

# The check that the scans make on each of the three pairs of a record.
def scanned(+r: S.Value, +t: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bitmap(S.member(r,85n),S.member(r,86n),S.word(t)),
    S.binary(S.And{},S.Exact{},S.bitmap(S.member(r,88n),S.member(r,89n),S.word(t)),S.bitmap(S.member(r,214n),S.member(r,215n),S.word(t))))

def split(+a: Bool, +b: Bool, +d: Bool, +ok: {S.binary(S.And{},S.Exact{},S.bit(a),S.binary(S.And{},S.Exact{},S.bit(b),S.bit(d))) == S.bit(True{}) : S.Value}) ->
  Both({a == True{} : Bool},Both({b == True{} : Bool},{d == True{} : Bool})):
  match a b d:
    case True{} True{} True{}: ({==},({==},{==}))
    case True{} True{} False{}: Empty.absurd(Both({True{} == True{} : Bool},Both({True{} == True{} : Bool},{False{} == True{} : Bool})),K.yes(S.bit(False{}),ok))
    case True{} False{} d: Empty.absurd(Both({True{} == True{} : Bool},Both({False{} == True{} : Bool},{d == True{} : Bool})),K.yes(S.bit(False{}),ok))
    case False{} b d: Empty.absurd(Both({False{} == True{} : Bool},Both({b == True{} : Bool},{d == True{} : Bool})),K.yes(S.bit(False{}),ok))

def joined(+a: Bool, +b: Bool, +d: Bool, +x: {a == True{} : Bool}, +y: {b == True{} : Bool}, +z: {d == True{} : Bool}) ->
  {S.binary(S.And{},S.Exact{},S.bit(a),S.binary(S.And{},S.Exact{},S.bit(b),S.bit(d))) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,a,True{},x) : {S.binary(S.And{},S.Exact{},S.bit(_),S.binary(S.And{},S.Exact{},S.bit(b),S.bit(d))) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,b,True{},y) : {S.binary(S.And{},S.Exact{},S.bit(True{}),S.binary(S.And{},S.Exact{},S.bit(_),S.bit(d))) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,d,True{},z) : {S.binary(S.And{},S.Exact{},S.bit(True{}),S.binary(S.And{},S.Exact{},S.bit(True{}),S.bit(_))) == S.bit(True{}) : S.Value}
  {==}

def opened(+t: Nat, +c: D.Fixed, +l: D.Life, +ok: {scanned(S.Good{D.record(c,l)},t) == S.bit(True{}) : S.Value}) -> Exact(t,l):
  match c l:
    case D.Fixed{+keys,+holders,+discovery,+island,+worker,+places} D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}: split(S.bitmap_valid(bits,words,t),S.bitmap_valid(holding,groups,t),S.bitmap_valid(local,nearby,t),ok)

def checked(+t: Nat, +c: D.Fixed, +l: D.Life, +ok: Exact(t,l)) -> {scanned(S.Good{D.record(c,l)},t) == S.bit(True{}) : S.Value}:
  match c l:
    case D.Fixed{+keys,+holders,+discovery,+island,+worker,+places} D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (a,rest) = ok
      (b,d) = rest
      joined(S.bitmap_valid(bits,words,t),S.bitmap_valid(holding,groups,t),S.bitmap_valid(local,nearby,t),a,b,d)

# One bit in a table of two words, and the summary that an update leaves out.
def with_pairs(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +ws: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{D.record(D.Fixed{[],[],False{},0n,False{},[]},D.Life{[],[],[],0n,0n,xs,ys,[[0n],[0n]],[[0n]],0n,0n,0n,zs,ws,[],[],[],0n})}

# Setting bit 67 leaves the scans of the tables of live cells without the word.
def missed() -> {scanned(with_pairs(D.turned(True{},[[0n],[0n]],67n),[[0n]],[[0n],[0n]],[[0n]]),0n) == S.bit(False{}) : S.Value}: {==}

# Clearing the last bit of a word leaves its summary bit, here in the tables of local holders.
def leftover() -> {scanned(with_pairs([[0n],[0n]],[[0n]],D.turned(False{},[[0n],[8n]],67n),[[2n]]),0n) == S.bit(False{}) : S.Value}: {==}

# The same updates pass with the summary that D.summed writes.
def renewed() -> {scanned(with_pairs(D.turned(True{},[[0n],[0n]],67n),D.summed(True{},D.turned(True{},[[0n],[0n]],67n),[[0n]],1n),
    D.turned(False{},[[0n],[8n]],67n),D.summed(False{},D.turned(False{},[[0n],[8n]],67n),[[2n]],1n)),0n) == S.bit(True{}) : S.Value}: {==}
