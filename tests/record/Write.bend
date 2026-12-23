import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./Target.bend as T
import ./Compare.bend as C
import ./Visit.bend as V

# What the call leaves: nothing new, or one message and one row. length
# and end say how far the header and the buffer of the messages moved.
type Left is Data:
  Broken{}
  Kept{}
  Recorded{old: List<&2,Nat>, message: List<&2,Nat>, length: Nat, end: Nat, rows: List<&2,List<&2,Nat>>, added: List<&2,List<&2,S.Cell>>}

def on(+c: W.Code,+f: W.Flow,+m: Nat) -> W.Flow: F.path(W.limited_in(c,f,m,10n,128n))

# Bring the locals that are still needed to the front. Every lookup stays
# the same.
def list(+ls: W.Locals) -> List<&2,W.Slot>: C.list(ls,[0n,1n,2n,3n,4n,5n,6n,8n,14n,15n])
def filled(+vs: List<&2,W.Slot>,+ls: W.Locals) -> W.Locals:
  W.SetAt{0n,V.item(0n,vs),W.SetAt{1n,V.item(1n,vs),W.SetAt{2n,V.item(2n,vs),W.SetAt{3n,V.item(3n,vs),W.SetAt{4n,V.item(4n,vs),W.SetAt{5n,V.item(5n,
      vs),W.SetAt{6n,V.item(6n,vs),W.SetAt{8n,V.item(7n,vs),W.SetAt{14n,V.item(8n,vs),W.SetAt{15n,V.item(9n,vs),ls}}}}}}}}}}

def front(+ls: W.Locals) -> W.Locals: filled(list(ls),ls)

# The two writes touch separate memory: first the message bytes of the
# program, then the diagnostic table. Each opens its own output state. The
# message append does not use the frame, so its state has none. The row
# push starts with the frame of 128 bytes again.
def opened(v: W.Slot,+ls: W.Locals,+spare: Nat) -> W.Flow:
  match v:
    case W.Record{q,0n,W.Cell{0n,text,W.Cell{4n,W.Header{a,W.Packed{b,n,+old}},rest}}}:
      out : W.Slot = W.Record{q,0n,W.Cell{0n,text,W.Cell{4n,W.Output{a,old,spare,W.Unknown{}},rest}}}
      W.Run{W.SetAt{0n,out,ls},W.EmptyStack{},W.Writing{W.Saved{},old,Nil{},0n,0n,spare,W.Area{0n,W.BaseLocals{},W.Unknown{}}}}
    case _: W.Trap{}

def reserved(v: W.Slot,+ls: W.Locals) -> W.Flow:
  match v:
    case W.Header{h,W.Rows{p,64n,+cols,+rows}}:
      W.Run{W.SetAt{1n,W.Header{h,W.Rows{p,64n,W.Reserved{cols},rows}},ls},W.EmptyStack{},
        W.Writing{W.Saved{},Nil{},Nil{},0n,0n,64n,W.Area{128n,W.BaseLocals{},W.Building{64n,1n,cols,cols,rows,Nil{},False{},Nil{}}}}}
    case _: W.Trap{}

# The epilogue must accept the final frame.
def ended(f: W.Flow,old: List<&2,Nat>,more: List<&2,Nat>,n: Nat,at: Nat) -> Left:
  match f:
    case W.Run{ls,W.EmptyStack{},W.Writing{W.Saved{},Nil{},Nil{},1n,64n,64n,W.Area{0n,mem,W.Building{64n,1n,layout,cols,rows,Nil{},False{},added}}}}:
      Recorded{old,more,n,at,rows,added}
    case _: Broken{}

def third(f: W.Flow,+m: Nat) -> Left:
  match f:
    case W.Run{+ls,W.EmptyStack{},W.Writing{W.Saved{},old,more,n,at,spare,W.Area{0n,mem,W.Unknown{}}}}:
      ended(on(T.close(),on(T.push(),reserved(W.get(ls,1n),ls),m),m),old,more,n,at)
    case _: Broken{}

def second(f: W.Flow,+spare: Nat,+m: Nat) -> Left:
  match f:
    case W.Run{+ls,W.EmptyStack{},st}: third(on(T.append(),opened(W.get(ls,0n),ls,spare),m),m)
    case _: Broken{}

def write(f: W.Flow,+spare: Nat,+m: Nat) -> Left:
  match f:
    case W.Run{+ls,W.EmptyStack{},st}: second(on(T.size(),W.Run{front(ls),W.EmptyStack{},st},m),spare,m)
    case _: Broken{}

def values(+p: W.Slot,+dest: W.Slot,+src: Nat,+start: Nat,+end: Nat,+msg: W.Slot,+sev: Nat,+l: Nat,+c: Nat) -> List<&2,W.Slot>:
  [p,dest,W.Long{src},W.Long{start},W.Long{end},msg,W.Long{sev},W.Frame{0n},W.Long{l},W.Long{c}]

def appended(+s: V.Site,+l: Nat,+c: Nat,+ls: W.Locals,+row: W.Slot,+spare: Nat,+m: Nat) -> W.Flow:
  +n = S.count(V.message(s))
  +out : W.Slot = W.Output{V.bytes_at(s),V.messages(s),spare,W.Unknown{}}
  W.Run{W.SetAt{13n,W.Frontier{n,spare},W.SetAt{12n,W.Frontier{0n,spare},W.SetAt{11n,W.Pool{},W.SetAt{18n,W.Long{n},
    W.SetAt{10n,W.Used{n,spare},W.SetAt{18n,W.Used64{n,spare},W.SetAt{9n,W.Offset{n},W.SetAt{17n,V.argument(s),W.SetAt{7n,out,
    W.SetAt{0n,W.Record{V.owner(s),0n,W.Cell{0n,W.Header{V.text_at(s),W.Packed{V.text_at(s),S.count(V.text(s)),V.text(s)}},W.Cell{4n,out,V.rest(s)}}},
    W.SetAt{16n,W.Long{S.count(V.messages(s))},W.SetAt{7n,W.Header{V.bytes_at(s),W.Packed{V.bytes_at(s),S.count(V.messages(s)),V.messages(s)}},
    filled(values(V.program(s),V.table(s),V.source(s),V.start(s),V.end(s),V.argument(s),V.severity(s),l,c),ls)}}}}}}}}}}}},
    W.EmptyStack{},W.Writing{W.Saved{},V.messages(s),V.message(s),n,n,spare,W.Area{0n,W.BaseLocals{},W.Unknown{}}}}

def room(+b: Bool,+g: Bool,f: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,b,Bool.pick(W.Flow,b,Bool.pick(W.Flow,b,Bool.pick(W.Flow,b,Bool.pick(W.Flow,b,Bool.pick(W.Flow,g,Bool.pick(W.Flow,b,f,
    W.Trap{}),W.Trap{}),W.Trap{}),W.Trap{}),W.Trap{}),W.Trap{}),W.Trap{})

def adds(+s: V.Site,+l: Nat,+c: Nat,+ls: W.Locals,+row: W.Slot,+spare: Nat,+m: Nat) ->
  {second(on(T.size(),W.Run{filled(values(V.program(s),V.table(s),V.source(s),V.start(s),V.end(s),V.argument(s),V.severity(s),l,c),ls),
      W.EmptyStack{},V.copying(row)},m),spare,m) ==
   third(room(Nat.is_le(S.count(V.message(s)),spare),Nat.is_eq(S.count(V.message(s)),S.count(V.message(s))),appended(s,l,c,ls,row,spare,m)),
       m) : Left}:
  {==}

def fresh(+msgs: List<&2,Nat>,+rows: List<&2,List<&2,Nat>>,+src: Nat,+start: Nat,+end: Nat,+msg: List<&2,Nat>,+sev: Nat,+place: List<&2,Nat>) -> Left:
  Recorded{msgs,msg,S.count(msg),S.count(msg),rows,[[S.Scalar{src},S.Scalar{start},S.Scalar{end},S.Scalar{S.cell(place,0n)},S.Scalar{S.cell(place,1n)},
    S.Scalar{S.count(msgs)},S.Scalar{S.count(msg)},S.Scalar{sev}]]}

def pushes(+s: V.Site,+l: Nat,+c: Nat,+ls: W.Locals,+row: W.Slot,+spare: Nat,+m: Nat) -> {third(appended(s,l,c,ls,row,spare,m),
    m) == fresh(V.messages(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message(s),V.severity(s),[l,c]) : Left}:
  {==}

def same(n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+j: same(j)

def written(+s: V.Site,+l: Nat,+c: Nat,+ls: W.Locals,+row: W.Slot,+spare: Nat,+m: Nat,fits: {Nat.is_le(S.count(V.message(s)),spare) == True{} : Bool},
            h1: {list(ls) == values(V.program(s),V.table(s),V.source(s),V.start(s),V.end(s),V.argument(s),V.severity(s),l,c) : List<&2,W.Slot>}) ->
  {write(W.Run{ls,W.EmptyStack{},V.copying(row)},spare,m) == fresh(V.messages(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message(s),
      V.severity(s),[l,c]) : Left}:
  +want = fresh(V.messages(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message(s),V.severity(s),[l,c])
  +vs = values(V.program(s),V.table(s),V.source(s),V.start(s),V.end(s),V.argument(s),V.severity(s),l,c)
  +n = S.count(V.message(s))
  %Equal.sym(List<&2,W.Slot>,list(ls),vs,h1) : {second(on(T.size(),W.Run{filled(_,ls),W.EmptyStack{},V.copying(row)},m),spare,m) == want : Left}
  %Equal.sym(Left,second(on(T.size(),W.Run{filled(vs,ls),W.EmptyStack{},V.copying(row)},m),spare,m),
    third(room(Nat.is_le(n,spare),Nat.is_eq(n,n),appended(s,l,c,ls,row,spare,m)),m),adds(s,l,c,ls,row,spare,m)) : {_ == want : Left}
  %Equal.sym(Bool,Nat.is_le(n,spare),True{},fits) : {third(room(_,Nat.is_eq(n,n),appended(s,l,c,ls,row,spare,m)),m) == want : Left}
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},same(n)) : {third(room(True{},_,appended(s,l,c,ls,row,spare,m)),m) == want : Left}
  pushes(s,l,c,ls,row,spare,m)
