import Base
import ./Bits.bend as Bits
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./DiagnosticAvailable.bend as H
import ./DiagnosticRetry.bend as R
import ./DiagnosticBreak.bend as X
import ./Target.bend as T

def before(i: Nat) -> Nat:
  S.difference(64n,i,1n)

def row(b: X.Body,j: Nat) -> List<&2,Nat>:
  S.row_at(X.rows(b),j)

def symbol(ns: H.Nodes,i: Nat) -> Nat:
  S.cell(S.row_at(H.rows(ns),i),11n)

def anonymous(ns: H.Nodes,i: Nat) -> Bool:
  Cmp.is_lt(Z.compare32(symbol(ns,i),0n))

def same(ns: H.Nodes,i: Nat,b: X.Body,j: Nat) -> Bool:
  Nat.is_eq(S.cell(row(b,j),2n),Bits.extend(31n,32n,symbol(ns,i)))

def active(b: X.Body,j: Nat) -> Bool:
  Cmp.is_ge(Z.compare(S.cell(row(b,j),1n),0n))

def finished(k: Nat) -> Bool:
  Cmp.is_le(Z.compare(k,0n))

def snapshot(b: X.Body,j: Nat) -> W.Slot:
  W.project(X.columns(),row(b,j))

def base(b: X.Body) -> Nat:
  match b:
    case X.At{_,_,d,_,_,_}: d

def first(j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{12n,W.Frame{0n},W.SetAt{19n,W.Long{j},ls}}

def saved(+b: X.Body,+j: Nat,ls: W.Locals) -> W.Locals:
  +xs = X.rows(b)
  +d = base(b)
  src = W.row_pointer(d,80n,X.columns(),xs,j)
  W.SetAt{13n,src,W.SetAt{20n,X.table(d,xs),W.SetAt{13n,X.exits(b),first(j,ls)}}}

def tested(+k: Nat,+ls: W.Locals,+data: W.Slot,+m: Nat,v: R.value(ls,19n,W.Long{k})) ->
  {X.run(T.break_test(),X.live(ls,data),m) ==
   Bool.pick(W.Flow,finished(k),W.Jump{1n,ls,X.state(data)},X.live(ls,data)) : W.Flow}:
  %R.back(ls,19n,W.Long{k},v) :
    {X.run(C.after(1n,T.break_test()),W.push(_,ls,W.EmptyStack{},X.state(data)),m) ==
     Bool.pick(W.Flow,finished(k),W.Jump{1n,ls,X.state(data)},X.live(ls,data)) : W.Flow}
  {==}

def step(+k: Nat,+ls: W.Locals,+data: W.Slot,+m: Nat,v: R.value(ls,19n,W.Long{k})) ->
  {X.run(T.break_decrement(),X.live(ls,data),m) == X.live(W.SetAt{19n,W.Long{before(k)},ls},data) : W.Flow}:
  %R.back(ls,19n,W.Long{k},v) :
    {X.run(C.after(1n,T.break_decrement()),W.push(_,ls,W.EmptyStack{},X.state(data)),m) ==
     X.live(W.SetAt{19n,W.Long{before(k)},ls},data) : W.Flow}
  {==}

def destination(+j: Nat,+ls: W.Locals,+data: W.Slot,+m: Nat,v: R.value(ls,6n,W.Frame{0n})) ->
  {X.run(T.break_frame_at(),X.live(W.SetAt{19n,W.Long{j},ls},data),m) == X.live(first(j,ls),data) : W.Flow}:
  %R.back(ls,6n,W.Frame{0n},v) :
    {X.run(C.after(1n,T.break_frame_at()),W.push(_,W.SetAt{19n,W.Long{j},ls},W.EmptyStack{},X.state(data)),m) ==
     X.live(first(j,ls),data) : W.Flow}
  {==}

def taken(+b: X.Body,+j: Nat,+ls: W.Locals,+data: W.Slot,+m: Nat,v: R.value(ls,2n,X.record(b))) ->
  {X.run(T.break_take(),X.live(first(j,ls),data),m) ==
   X.bounded(X.rows(b),j,X.live(saved(b,j,ls),data)) : W.Flow}:
  match b:
    case X.At{a,h,d,xs,f,r}:
      +b : X.Body = X.At{a,h,d,xs,f,r}
      %R.back(ls,2n,X.record(b),v) :
        {X.run(C.after(1n,T.break_take()),W.push(_,first(j,ls),W.EmptyStack{},X.state(data)),m) ==
         X.bounded(X.rows(b),j,X.live(saved(b,j,ls),data)) : W.Flow}
      {==}

# The load of again and node must see this iteration's copied row,
# including after a prior iteration wrote the same scratch bytes.
def copied(+b: X.Body,+j: Nat,+ls: W.Locals,+data: W.Slot,+m: Nat) ->
  {X.run(T.break_copy(),X.live(saved(b,j,ls),data),m) ==
   X.live(saved(b,j,ls),snapshot(b,j)) : W.Flow}:
  {==}

def signed(+ns: H.Nodes,+i: Nat,+ls: W.Locals,+data: W.Slot,+m: Nat,v: R.value(ls,10n,X.node(ns,i))) ->
  {X.run(T.break_negative(),X.live(ls,data),m) ==
   Bool.pick(W.Flow,anonymous(ns,i),W.Jump{0n,ls,X.state(data)},X.live(ls,data)) : W.Flow}:
  match ns:
    case H.Table{h,d,xs}:
      +ns : H.Nodes = H.Table{h,d,xs}
      %R.back(ls,10n,X.node(ns,i),v) :
        {X.run(C.after(1n,T.break_negative()),W.push(_,ls,W.EmptyStack{},X.state(data)),m) ==
         Bool.pick(W.Flow,anonymous(ns,i),W.Jump{0n,ls,X.state(data)},X.live(ls,data)) : W.Flow}
      {==}

def compared(+ns: H.Nodes,+i: Nat,+b: X.Body,+j: Nat,+ls: W.Locals,+m: Nat,
             frame: R.value(ls,6n,W.Frame{0n}),v: R.value(ls,10n,X.node(ns,i))) ->
  {X.run(T.break_equal(),X.live(ls,snapshot(b,j)),m) ==
   Bool.pick(W.Flow,same(ns,i,b,j),W.Jump{0n,ls,X.state(snapshot(b,j))},X.live(ls,snapshot(b,j))) : W.Flow}:
  match ns:
    case H.Table{h,d,xs}:
      +ns : H.Nodes = H.Table{h,d,xs}
      +s = X.state(snapshot(b,j))
      +out = Bool.pick(W.Flow,same(ns,i,b,j),W.Jump{0n,ls,s},X.live(ls,snapshot(b,j)))
      %R.back(ls,6n,W.Frame{0n},frame) :
        {X.run(C.after(1n,T.break_equal()),W.push(_,ls,W.EmptyStack{},s),m) == out : W.Flow}
      %R.back(ls,10n,X.node(ns,i),v) :
        {X.run(C.after(11n,T.break_equal()),W.push(_,ls,W.Push{W.Long{S.cell(row(b,j),2n)},W.EmptyStack{}},s),m) == out : W.Flow}
      {==}

def next(+ls: W.Locals,+data: W.Slot,+m: Nat,v: R.value(ls,11n,W.Flag{False{}})) ->
  {X.run(T.break_next(),X.live(ls,data),m) == W.Jump{1n,ls,X.state(data)} : W.Flow}:
  %R.back(ls,11n,W.Flag{False{}},v) :
    {X.run(C.after(1n,T.break_next()),W.push(_,ls,W.EmptyStack{},X.state(data)),m) ==
     W.Jump{1n,ls,X.state(data)} : W.Flow}
  {==}

def continuing(+ls: W.Locals,+data: W.Slot,+m: Nat,v: R.value(ls,9n,W.Flag{True{}})) ->
  {X.run(T.break_continuing(),X.live(ls,data),m) == X.live(ls,data) : W.Flow}:
  %R.back(ls,9n,W.Flag{True{}},v) :
    {X.run(C.after(1n,T.break_continuing()),W.push(_,ls,W.EmptyStack{},X.state(data)),m) == X.live(ls,data) : W.Flow}
  {==}

def again(+b: X.Body,+j: Nat,+ls: W.Locals,+m: Nat,frame: R.value(ls,6n,W.Frame{0n})) ->
  {X.run(T.break_again(),X.live(ls,snapshot(b,j)),m) ==
   Bool.pick(W.Flow,active(b,j),W.Jump{0n,ls,X.state(snapshot(b,j))},X.live(ls,snapshot(b,j))) : W.Flow}:
  +s = X.state(snapshot(b,j))
  %R.back(ls,6n,W.Frame{0n},frame) :
    {X.run(C.after(1n,T.break_again()),W.push(_,ls,W.EmptyStack{},s),m) ==
     Bool.pick(W.Flow,active(b,j),W.Jump{0n,ls,s},X.live(ls,snapshot(b,j))) : W.Flow}
  {==}

def skip(+ls: W.Locals,+data: W.Slot,+m: Nat,v: R.value(ls,11n,W.Flag{False{}})) ->
  {X.run(T.break_skip(),X.live(ls,data),m) == W.Jump{2n,ls,X.state(data)} : W.Flow}:
  %R.back(ls,11n,W.Flag{False{}},v) :
    {X.run(C.after(1n,T.break_skip()),W.push(_,ls,W.EmptyStack{},X.state(data)),m) ==
     W.Jump{2n,ls,X.state(data)} : W.Flow}
  {==}
