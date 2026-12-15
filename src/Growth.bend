import Base
import ./Bounds.bend as A
import ./Memory.bend as M
import ./Semantics.bend as S
import ./Store.bend as T
import ./Wasm.bend as W

# The reserved-space part of gp_grow_u8. The loop count is the
# nonnegative shortfall in bytes. Use the actual machine stores in
# payload, cursor, length order. A failed store stops the sequence.
def store(f: W.Flow, op: W.Instr, value: W.Slot, address: W.Slot) -> W.Flow:
  match f:
    case W.Run{ls, W.EmptyStack{}, state}:
      W.step(op,W.Push{value,W.Push{address,W.EmptyStack{}}},ls,state,0n)
    case _:
      W.Trap{}

def publish(f: W.Flow, +cap: Nat, cursor: Nat, length: Nat) -> W.Flow:
  match f:
    case W.Fork{True{},written,failed}:
      moved = store(written,W.Store32{0n},W.Frontier{1n+cursor,cap},W.Pool{})
      store(moved,W.Store32{4n},W.Used{1n+length,cap},W.Output{0n,Nil{},cap,W.Unknown{}})
    case _:
      W.Trap{}

def push(f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,W.EmptyStack{},W.Writing{sp,prefix,xs,+length,+cursor,+cap,area}}:
      state : W.State = W.Writing{sp,prefix,xs,length,cursor,cap,area}
      input : W.Flow = W.Run{ls,W.EmptyStack{},state}
      publish(store(input,W.StoreByte{},W.Flag{False{}},W.Frontier{cursor,cap}),cap,cursor,length)
    case _:
      W.Trap{}

def grow(n: Nat, f: W.Flow) -> W.Flow:
  match n:
    case 0n:
      f
    case 1n+k:
      grow(k,push(f))

def ready(prefix: List<&2,Nat>, xs: List<&2,Nat>, +i: Nat, cap: Nat) -> W.Flow:
  area : W.Workspace = W.Area{0n,W.BaseLocals{},W.Unknown{}}
  state : W.State = W.Writing{W.Saved{},prefix,xs,i,i,cap,area}
  W.Run{W.BaseLocals{},W.EmptyStack{},state}

def initial(prefix: List<&2,Nat>, +xs: List<&2,Nat>, spare: Nat) -> W.Flow:
  +i = S.count(xs)
  ready(prefix,xs,i,Nat.add(i,spare))

def room(+i: Nat, +extra: Nat) ->
  {True{} == Bool.and(Nat.is_eq(i,i),Nat.is_lt(i,Nat.add(i,1n+extra))) : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      room(j,extra)

def length(+xs: List<&2,Nat>) -> {S.count(S.append(xs,0n)) == 1n+S.count(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case h <> t:
      %length(t) : {1n+S.count(S.append(t,0n)) == 1n+_ : Nat}
      {==}

law one_more:
  for +prefix: List<&2,Nat>
  for +xs: List<&2,Nat>
  for +extra: Nat
  {push(initial(prefix,xs,1n+extra)) == initial(prefix,S.append(xs,0n),extra) : W.Flow}

def one_more(prefix,xs,extra):
  +i = S.count(xs)
  +end = S.append(xs,0n)
  +cap = Nat.add(i,1n+extra)
  +area : W.Workspace = W.Area{0n,W.BaseLocals{},W.Unknown{}}
  +written : W.Flow = W.Run{W.BaseLocals{},W.EmptyStack{},W.Writing{W.Saved{},prefix,end,i,i,cap,area}}
  %room(i,extra) :
    {publish(W.Fork{_,written,W.Trap{}},cap,i,i) == initial(prefix,end,extra) : W.Flow}
  %Equal.sym(Nat,S.count(end),1n+i,length(xs)) :
    {ready(prefix,end,1n+i,cap) == ready(prefix,end,_,Nat.add(_,extra)) : W.Flow}
  %A.right_succ(i,extra) :
    {ready(prefix,end,1n+i,cap) == ready(prefix,end,1n+i,_) : W.Flow}
  {==}

def fill(n: Nat, xs: List<&2,Nat>) -> List<&2,Nat>:
  match n:
    case 0n:
      xs
    case 1n+k:
      fill(k,S.append(xs,0n))

law reserved:
  for +n: Nat
  for +prefix: List<&2,Nat>
  for +xs: List<&2,Nat>
  for +extra: Nat
  {grow(n,initial(prefix,xs,Nat.add(n,extra))) == initial(prefix,fill(n,xs),extra) : W.Flow}

def reserved(n,prefix,xs,extra):
  match n:
    case 0n:
      {==}
    case 1n+k:
      %Equal.sym(W.Flow,push(initial(prefix,xs,1n+Nat.add(k,extra))),
         initial(prefix,S.append(xs,0n),Nat.add(k,extra)),one_more(prefix,xs,Nat.add(k,extra))) :
        {grow(k,_) == initial(prefix,fill(k,S.append(xs,0n)),extra) : W.Flow}
      reserved(k,prefix,S.append(xs,0n),extra)

def observe(prefix: List<&2,Nat>, +xs: List<&2,Nat>, spare: Nat) ->
  {W.observe(initial(prefix,xs,spare)) == S.Good{S.Buffer{prefix,xs}} : S.Value}:
  +i = S.count(xs)
  +out : S.Value = S.Good{S.Buffer{prefix,xs}}
  %Equal.sym(Bool,Nat.is_eq(i,i),True{},T.same(i)) :
    {S.choose(S.bit(Bool.and(_,_)),out,S.Fault{}) == out : S.Value}
  {==}

# The source repeats the Goose push primitive on the same buffer.
def source(n: Nat, value: S.Value) -> S.Value:
  match n value:
    case 0n out:
      out
    case 1n+k S.Good{out}:
      source(k,S.push(out,S.Word{0n}))
    case 1n+k S.Fault{}:
      S.Fault{}

def filled(n: Nat, +prefix: List<&2,Nat>, +xs: List<&2,Nat>) ->
  {S.Good{S.Buffer{prefix,fill(n,xs)}} == source(n,S.Good{S.Buffer{prefix,xs}}) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      filled(k,prefix,S.append(xs,0n))

law agreement:
  for +n: Nat
  for +prefix: List<&2,Nat>
  for +extra: Nat
  {W.observe(grow(n,initial(prefix,Nil{},Nat.add(n,extra)))) == source(n,S.buffer(prefix)) : S.Value}

def agreement(n,prefix,extra):
  +end = fill(n,Nil{})
  +initial_state = grow(n,initial(prefix,Nil{},Nat.add(n,extra)))
  %Equal.sym(W.Flow,initial_state,initial(prefix,end,extra),reserved(n,prefix,Nil{},extra)) :
    {W.observe(_) == source(n,S.buffer(prefix)) : S.Value}
  %filled(n,prefix,Nil{}) : {W.observe(initial(prefix,end,extra)) == _ : S.Value}
  observe(prefix,end,extra)

# The first store beyond the reservation must fail.
def full(+i: Nat) ->
  {False{} == Bool.and(Nat.is_eq(i,i),Nat.is_lt(i,Nat.add(i,0n))) : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+j:
      full(j)

def exhausted(+prefix: List<&2,Nat>, +xs: List<&2,Nat>) ->
  {push(initial(prefix,xs,0n)) == W.Trap{} : W.Flow}:
  +i = S.count(xs)
  +cap = Nat.add(i,0n)
  +area : W.Workspace = W.Area{0n,W.BaseLocals{},W.Unknown{}}
  +written : W.Flow = W.Run{W.BaseLocals{},W.EmptyStack{},W.Writing{W.Saved{},prefix,S.append(xs,0n),i,i,cap,area}}
  %full(i) : {publish(W.Fork{_,written,W.Trap{}},cap,i,i) == W.Trap{} : W.Flow}
  {==}

law one_past:
  for +n: Nat
  for +prefix: List<&2,Nat>
  {push(grow(n,initial(prefix,Nil{},n))) == W.Trap{} : W.Flow}

def one_past(n,prefix):
  +end = fill(n,Nil{})
  %A.right_zero(n) : {push(grow(n,initial(prefix,Nil{},_))) == W.Trap{} : W.Flow}
  %Equal.sym(W.Flow,grow(n,initial(prefix,Nil{},Nat.add(n,0n))),initial(prefix,end,0n),
             reserved(n,prefix,Nil{},0n)) : {push(_) == W.Trap{} : W.Flow}
  exhausted(prefix,end)

def zeros(old: List<&2,Nat>) -> List<&2,Nat>:
  match old:
    case Nil{}:
      Nil{}
    case h <> t:
      0n <> zeros(t)

def move_zero(+xs: List<&2,Nat>, +rest: List<&2,Nat>) ->
  {M.append(S.append(xs,0n),rest) == M.append(xs,0n <> rest) : List<&2,Nat>}:
  match xs:
    case Nil{}:
      {==}
    case h <> t:
      %move_zero(t,rest) : {h <> M.append(S.append(t,0n),rest) == h <> _ : List<&2,Nat>}
      {==}

def region(+old: List<&2,Nat>, +xs: List<&2,Nat>, +rest: List<&2,Nat>) ->
  {M.append(fill(S.count(old),xs),rest) == M.append(xs,M.append(zeros(old),rest)) : List<&2,Nat>}:
  match old:
    case Nil{}:
      {==}
    case h <> t:
      %move_zero(xs,M.append(zeros(t),rest)) :
        {M.append(fill(S.count(t),S.append(xs,0n)),rest) == _ : List<&2,Nat>}
      region(t,S.append(xs,0n),rest)

# Compare the entire payload image against replacing an arbitrary
# pre-existing interval with exactly as many zero bytes.
law memory:
  for +before: List<&2,Nat>
  for +prefix: List<&2,Nat>
  for +old: List<&2,Nat>
  for +rest: List<&2,Nat>
  for +extra: Nat
  {T.memory(grow(S.count(old),initial(prefix,Nil{},Nat.add(S.count(old),extra))),before,rest) ==
   Some{M.append(before,M.append(prefix,M.append(zeros(old),rest)))} : Maybe<&2,List<&2,Nat>>}

def memory(before,prefix,old,rest,extra):
  +n = S.count(old)
  +end = fill(n,Nil{})
  +result = grow(n,initial(prefix,Nil{},Nat.add(n,extra)))
  %Equal.sym(W.Flow,result,initial(prefix,end,extra),reserved(n,prefix,Nil{},extra)) :
    {T.memory(_,before,rest) == Some{M.append(before,M.append(prefix,M.append(zeros(old),rest)))} :
     Maybe<&2,List<&2,Nat>>}
  %region(old,Nil{},rest) :
    {Some{M.append(before,M.append(prefix,M.append(end,rest)))} ==
     Some{M.append(before,M.append(prefix,_))} : Maybe<&2,List<&2,Nat>>}
  {==}
