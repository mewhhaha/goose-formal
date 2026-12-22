import Base
import ./Wasm.bend as W
import ./Encode.bend as E
import ./Semantics.bend as S
import ./Store.bend as D
import ./Target.bend as T
import ./LifeKeyFrame.bend as H
import ./LifeStore.bend as L

# Test-only specification for the cut at byte 6515. The fixture supplies
# group() as explicit field-89 write authority. The prefix proves the
# address and value, but cannot derive this authority from the Record.
type Ref is Data:
  At{owner: Nat, field: Nat, offset: Nat, base: Nat, row: Nat, width: Nat, address: Nat}

# Both tables have exactly one word. A handle contains no cached value.
type View is Data:
  Live{locals: W.Locals, flag: Nat, data: Nat, summary: Nat}
  Refused{}

def data() -> Ref: At{128n,88n,1832n,88n,0n,8n,88n}
def group() -> Ref: At{128n,89n,1856n,96n,0n,8n,96n}

# The fixture's entire writable arena is between the 21-byte key ending
# at 85 and the receiver beginning at 128. Do all math in Nat before
# comparison. In particular there is no reduction modulo 2^32.
def room(+p: Nat) -> Bool:
  Bool.and(Nat.is_ge(p,85n),Bool.and(Nat.is_le(Nat.add(p,8n),128n),Nat.is_eq(Nat.mod(p,8n),0n)))

def apart(+a: Nat,+b: Nat) -> Bool:
  Bool.and(Bool.and(room(a),room(b)),
    Bool.or(Nat.is_le(Nat.add(a,8n),b),Nat.is_le(Nat.add(b,8n),a)))

def identity(+a: Nat,+b: Nat) -> Bool:
  Bool.and(apart(a,b),Bool.and(Nat.is_eq(a,88n),Nat.is_eq(b,96n)))

def accepts(t: Ref) -> Bool:
  match t:
    case At{128n,88n,o,+base,+i,8n,p}:
      Bool.and(Bool.and(Nat.is_eq(o,1832n),Nat.is_eq(base,88n)),
        Bool.and(Nat.is_lt(i,1n),Nat.is_eq(p,Nat.add(base,Nat.mul(i,8n)))))
    case At{128n,89n,o,+base,+i,8n,p}:
      Bool.and(Bool.and(Nat.is_eq(o,1856n),Nat.is_eq(base,96n)),
        Bool.and(Nat.is_lt(i,1n),Nat.is_eq(p,Nat.add(base,Nat.mul(i,8n)))))
    case _: False{}

def checked_read(ok: Bool,t: Ref,r: View) -> W.Slot:
  match t r:
    case At{_,88n,_,_,_,_,_} Live{_,_,x,_}: Bool.pick(W.Slot,ok,W.Long{x},W.Unknown{})
    case At{_,89n,_,_,_,_,_} Live{_,_,_,y}: Bool.pick(W.Slot,ok,W.Long{y},W.Unknown{})
    case _ _: W.Unknown{}

def read(+t: Ref,r: View) -> W.Slot:
  checked_read(accepts(t),t,r)

# Write only through a valid reference and check its old value in the
# current receiver. A second use of a handle sees the first write.
def update(seen: W.Slot,t: Ref,r: View,old: Nat,value: Nat) -> View:
  match seen t r:
    case W.Long{v} At{_,88n,_,_,_,_,_} Live{ls,f,_,y}:
      Bool.pick(View,Nat.is_eq(old,v),Live{ls,f,value,y},Refused{})
    case W.Long{v} At{_,89n,_,_,_,_,_} Live{ls,f,x,_}:
      Bool.pick(View,Nat.is_eq(old,v),Live{ls,f,x,value},Refused{})
    case _ _ _: Refused{}

def put(+t: Ref,+r: View,old: Nat,value: Nat) -> View:
  update(read(t,r),t,r,old,value)

# The borrowed pointer and both inline descriptors are still present.
# Header snapshots supply the immutable bindings. The revised data word
# comes from the post-erase state, never from its old header.
def key(+v: Nat,slot: W.Slot) -> Bool:
  match slot:
    case W.Record{64n,0n,W.RowData{21n,W.Cell{20n,W.Flag{b},W.Unknown{}}}}:
      Bool.pick(Bool,b,Nat.is_eq(v,1n),Nat.is_eq(v,0n))
    case _: False{}

def open_receiver(owner: W.Slot,+ls: W.Locals,x: Nat) -> View:
  match owner:
    case W.Record{128n,0n,W.Cell{k,W.Inline{W.Rows{64n,21n,W.ReadOnly{W.Column{20n,5n,W.Boolean{},W.Unknown{}}},[[0n,0n,0n,0n,0n,+v]]}},
          W.Cell{d,W.Inline{W.Rows{a,8n,W.Column{0n,0n,W.Word{},W.Unknown{}},[[1n]]}},
          W.Cell{g,W.Inline{W.Rows{b,8n,W.ReadOnly{W.Column{0n,0n,W.Word{},W.Unknown{}}},[[y]]}},W.Unknown{}}}}}:
      ok = Bool.and(Nat.is_eq(k,1320n),Bool.and(Nat.is_eq(d,1832n),Nat.is_eq(g,1856n)))
      Bool.pick(View,Bool.and(ok,Bool.and(identity(a,b),key(v,W.get(ls,4n)))),Live{ls,v,x,y},Refused{})
    case _: Refused{}

def headers(+ls: W.Locals,x: Nat) -> View:
  open_receiver(W.get(ls,0n),ls,x)

def opcode() -> W.Code:
  W.Step{W.Store64{},W.End{}}

def wire() ->
  {E.emit(opcode(),Nil{}) == [55n,3n,0n] : List<&2,Nat>}: {==}

# Check the supplied handle against local 3 and the actual stack
# address, row in local 16, old row value and width.
def dispatch(ptr: W.Slot,index: W.Slot,ls: W.Locals,t: Ref,+p: Nat,q: Nat,i: Nat,x: Nat,+old: Nat,z: Nat) -> View:
  match ptr index:
    case W.Record{r,0n,W.RowData{8n,W.Cell{0n,W.Long{w},W.Unknown{}}}} W.Long{j}:
      same = Bool.and(Nat.is_eq(p,q),Nat.is_eq(p,r))
      valid = Bool.and(same,Bool.and(Nat.is_eq(i,j),Nat.is_eq(w,old)))
      Bool.pick(View,valid,put(t,headers(ls,x),old,z),Refused{})
    case _ _: Refused{}

# This consumes W.Flow and returns a test View. No W.exec rule
# converts the read-only summary pointer to a writable handle.
def apply_store(code: W.Code,t: Ref,f: W.Flow) -> View:
  match code t f:
    case W.Step{W.Store64{},W.End{}} At{owner,89n,off,base,+i,width,+p}
         W.Run{+ls,W.Push{W.Long{z},W.Push{W.Record{q,0n,W.RowData{8n,W.Cell{0n,W.Long{+old},W.Unknown{}}}},W.EmptyStack{}}},
               W.Revising{W.Saved{},[[x]],0n,W.Unknown{}}}:
      dispatch(W.get(ls,3n),W.get(ls,16n),ls,At{owner,89n,off,base,i,width,p},p,q,i,x,old,z)
    case _ _ _: Refused{}

def normal(+v: Nat) -> W.Locals:
  W.SetAt{15n,W.Long{0n},W.SetAt{3n,L.summary(),W.SetAt{16n,W.Long{0n},L.current(v)}}}

def done(+v: Nat) -> View:
  Live{normal(v),v,0n,0n}

def flag(b: Bool) -> Nat:
  Bool.pick(Nat,b,1n,0n)

def bound(+b: Bool) ->
  {done(flag(b)) == apply_store(opcode(),group(),L.prepared(flag(b))) : View}:
  match b:
    case False{}: {==}
    case True{}: {==}

# Keep the original nested expression explicit at each rewrite so the
# kernel substitutes by equality without normalizing the entire trace.
def paired(+b: Bool) ->
  {done(flag(b)) == apply_store(opcode(),group(),
      L.run(T.prestore(),L.run(T.summaryhead(),L.run(T.guardtail(),L.reload(flag(b)))))) : View}:
  %L.pending(flag(b)) : {done(flag(b)) == apply_store(opcode(),group(),_) : View}
  bound(b)

# Projection uses H.word only for the concrete low-byte words 0 and 1.
# The other side uses D.put_block at the address on the pending stack.
def projection(r: View,tail: List<&2,Nat>) -> Maybe<&2,List<&2,Nat>>:
  match r:
    case Live{_,v,x,y}: Some{L.image(v,x,y,tail)}
    case Refused{}: None{}

def bytes(+b: Bool,+tail: List<&2,Nat>) ->
  {projection(apply_store(opcode(),group(),
      L.run(T.prestore(),L.run(T.summaryhead(),L.run(T.guardtail(),L.reload(flag(b)))))),tail) == L.flat(
      L.run(T.prestore(),L.run(T.summaryhead(),L.run(T.guardtail(),L.reload(flag(b))))),flag(b),tail) : Maybe<&2,List<&2,Nat>>}:
  %paired(b) : {projection(_,tail) == L.flat(
      L.run(T.prestore(),L.run(T.summaryhead(),L.run(T.guardtail(),L.reload(flag(b))))),flag(b),tail) : Maybe<&2,List<&2,Nat>>}
  L.physical(flag(b),tail)

def source(+b: Bool,+tail: List<&2,Nat>) ->
  {H.frombytes(projection(apply_store(opcode(),group(),
      L.run(T.prestore(),L.run(T.summaryhead(),L.run(T.guardtail(),L.reload(flag(b)))))),tail)) == H.flagged(L.clear(H.erasedrecord(flag(b),1n))) : S.Value}:
  %Equal.sym(Maybe<&2,List<&2,Nat>>,projection(apply_store(opcode(),group(),
      L.run(T.prestore(),L.run(T.summaryhead(),L.run(T.guardtail(),L.reload(flag(b)))))),tail),
             L.flat(
      L.run(T.prestore(),L.run(T.summaryhead(),L.run(T.guardtail(),L.reload(flag(b))))),flag(b),tail),bytes(b,tail)) :
    {H.frombytes(_) == H.flagged(L.clear(H.erasedrecord(flag(b),1n))) : S.Value}
  L.agrees(flag(b),tail)

def retained(r: View) -> W.Slot:
  match r:
    case Live{ls,_,_,_}: W.get(ls,4n)
    case Refused{}: W.Unknown{}

def borrowed(+b: Bool) ->
  {retained(apply_store(opcode(),group(),
      L.run(T.prestore(),L.run(T.summaryhead(),L.run(T.guardtail(),L.reload(flag(b))))))) ==
   W.row_pointer(64n,21n,W.Column{20n,5n,W.Boolean{},W.Unknown{}},H.keys(flag(b)),0n) : W.Slot}:
  %paired(b) : {retained(_) ==
    W.row_pointer(64n,21n,W.Column{20n,5n,W.Boolean{},W.Unknown{}},H.keys(flag(b)),0n) : W.Slot}
  {==}

# Reopen the saved target at this site using local 16 and the field key.
# The frozen Record in local 3 retains the old row. Only its address
# participates in this new read. The value comes from the latest pair.
def by_ref(ptr: W.Slot,index: W.Slot,r: View) -> W.Slot:
  match ptr index:
    case W.Record{p,0n,W.RowData{8n,W.Cell{0n,W.Long{_},W.Unknown{}}}} W.Long{i}:
      read(At{128n,89n,1856n,96n,i,8n,p},r)
    case _ _: W.Unknown{}

def reopen(r: View) -> W.Slot:
  match r:
    case Live{+ls,v,x,y}: by_ref(W.get(ls,3n),W.get(ls,16n),Live{ls,v,x,y})
    case Refused{}: W.Unknown{}

def reread(+b: Bool) ->
  {reopen(apply_store(opcode(),group(),
      L.run(T.prestore(),L.run(T.summaryhead(),L.run(T.guardtail(),L.reload(flag(b))))))) == W.Long{0n} : W.Slot}:
  %paired(b) : {reopen(_) == W.Long{0n} : W.Slot}
  {==}

# Exercise the same pair in isolation with saved handles to either table.
def first() -> View:
  put(data(),Live{normal(1n),1n,1n,1n},1n,0n)

def latest() -> {first() == headers(normal(1n),0n) : View}: {==}
def other() -> {reopen(first()) == W.Long{1n} : W.Slot}: {==}
def stale() -> {put(data(),first(),1n,0n) == Refused{} : View}: {==}
def changed() -> {put(group(),first(),1n,0n) == done(1n) : View}: {==}
def stalegroup() -> {put(group(),done(1n),1n,0n) == Refused{} : View}: {==}

# Each test changes a distinct condition. A data row numbered one
# has arithmetic address 96 but is out of range for field 88.
def crossing() -> {read(At{128n,88n,1832n,88n,1n,8n,96n},first()) == W.Unknown{} : W.Slot}: {==}
def mismatch() -> {accepts(At{128n,89n,1832n,96n,0n,8n,96n}) == False{} : Bool}: {==}
def owner() -> {accepts(At{127n,89n,1856n,96n,0n,8n,96n}) == False{} : Bool}: {==}
def moved() -> {accepts(At{128n,89n,1856n,104n,0n,8n,104n}) == False{} : Bool}: {==}
def wrongaddr() -> {accepts(At{128n,89n,1856n,96n,0n,8n,88n}) == False{} : Bool}: {==}
def width() -> {accepts(At{128n,89n,1856n,96n,0n,4n,96n}) == False{} : Bool}: {==}
def swapped() -> {identity(96n,88n) == False{} : Bool}: {==}
def alias() -> {apart(88n,88n) == False{} : Bool}: {==}
def onkey() -> {apart(80n,96n) == False{} : Bool}: {==}
def onreceiver() -> {apart(88n,128n) == False{} : Bool}: {==}
def misaligned() -> {apart(88n,97n) == False{} : Bool}: {==}
def redirected() -> {apply_store(opcode(),data(),L.prepared(1n)) == Refused{} : View}: {==}
def wrongop() -> {apply_store(W.Step{W.Store32{0n},W.End{}},group(),L.prepared(1n)) == Refused{} : View}: {==}
