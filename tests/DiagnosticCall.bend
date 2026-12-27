import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./Target.bend as T

# Reassemble the quoted body around its two calls of diagnose_at. The
# pieces below are the only instructions that run before either call.
def split() ->
  {J.emit(J.prefix(T.frame()),
     W.Block{W.Block{W.Block{J.emit(J.prefix(T.guard()),J.emit(J.prefix(T.copy()),
         T.invoke(W.Step{W.Br{1n},W.End{}}))),
       J.emit(J.prefix(T.fallback()),T.invoke(W.End{}))},
     W.Step{W.Br{0n},W.End{}}},T.close()}) == T.code() : W.Code}:
  {==}

def ran(+code: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  F.path(W.limited_in(code,f,m,10n,W.allowance(T.code())))

# The caller itself reads only the token table. Preserve all of the
# other cells needed by diagnose_at at the same program address.
type Owner is Data:
  At{ptr: Nat,text: W.Slot,messages: W.Slot,files: W.Slot,depth: Nat,diagnostics: W.Slot,other: W.Slot}

def program(+p: Owner,+h: Nat,+d: Nat,+xs: List<&2,List<&2,Nat>>) -> W.Slot:
  match p:
    case At{ptr,text,messages,files,depth,diagnostics,other}:
      table : W.Slot = W.Header{h,W.Rows{d,T.stride(),T.columns(),xs}}
      W.Record{ptr,0n,W.Cell{0n,text,W.Cell{4n,messages,W.Cell{8n,files,
        W.Cell{221n,W.Long{depth},W.Cell{52n,diagnostics,W.Cell{T.tokens(),table,other}}}}}}}

def message(+q: Nat,+text: List<&2,Nat>) -> W.Slot:
  W.Packed{q,S.count(text),text}

def inputs(+p: W.Slot,+i: Nat,+text: W.Slot) -> W.Locals:
  W.SetAt{2n,text,W.SetAt{1n,W.Long{i},W.SetAt{0n,p,W.BaseLocals{}}}}

def framed(+ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Frame{0n},W.SetAt{4n,W.Frame{32n},W.SetAt{3n,W.Frame{0n},ls}}}

def live(row: W.Slot) -> W.State:
  W.Copying{W.Saved{},32n,row}

def allocated(+ls: W.Locals,+m: Nat) ->
  {ran(T.frame(),W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}},m) ==
    W.Run{framed(ls),W.EmptyStack{},live(W.Unknown{})} : W.Flow}:
  {==}

# A false range test leaves the inner block and runs the other arm of
# the source if. No other exit reaches a call.
def follow(f: W.Flow,+m: Nat) -> W.Flow:
  match f:
    case W.Run{ls,s,st}: ran(T.copy(),W.Run{ls,s,st},m)
    case W.Jump{0n,ls,st}: ran(T.fallback(),W.Run{ls,W.EmptyStack{},st},m)
    case _: W.Trap{}

def reached(+p: W.Slot,+i: Nat,+text: W.Slot,+m: Nat) -> W.Flow:
  start : W.Flow = W.Run{inputs(p,i,text),W.EmptyStack{},W.Plain{W.Saved{}}}
  follow(ran(T.guard(),ran(T.frame(),start,m),m),m)

# The operands at the call, with the frame still reserved.
def operands(f: W.Flow) -> W.Stack:
  match f:
    case W.Run{ls,s,W.Copying{W.Saved{},32n,row}}: s
    case _: W.EmptyStack{}

def arguments(+p: W.Slot,xs: List<&2,Nat>,+text: W.Slot) -> W.Stack:
  match xs:
    case [a,b,c]: W.Push{text,W.Push{W.Long{c},W.Push{W.Long{b},W.Push{W.Long{a},W.Push{p,W.EmptyStack{}}}}}}
    case _: W.EmptyStack{}

# The source test is signed and the check on the row address is not.
# They agree because a negative number is rejected first.
def impossible(-A: Type,bad: {False{} == True{} : Bool}) -> A:
  %bad : Bool.pick(Type,_,A,Unit) Unit{}

def natural(+s: Bool,+t: Bool,+i: Nat,+n: Nat,
            low: {Cmp.is_ge(Z.order(s,False{},i,0n)) == True{} : Bool},
            high: {Cmp.is_lt(Z.order(s,t,i,n)) == True{} : Bool}) ->
  {Nat.is_lt(i,n) == True{} : Bool}:
  match s t:
    case True{} _: impossible({Nat.is_lt(i,n) == True{} : Bool},low)
    case False{} True{}: impossible({Nat.is_lt(i,n) == True{} : Bool},high)
    case False{} False{}: high

def visited(+p: W.Slot,+i: Nat,+text: W.Slot,+table: W.Slot) -> W.Locals:
  W.SetAt{5n,table,framed(inputs(p,i,text))}

def tests(+low: Bool,+high: Bool,+p: W.Slot,+i: Nat,+text: W.Slot,+table: W.Slot) -> W.Flow:
  +ls = visited(p,i,text,table)
  +st = live(W.Unknown{})
  Bool.pick(W.Flow,low,Bool.pick(W.Flow,Bool.not(high),W.Jump{0n,ls,st},W.Run{ls,W.EmptyStack{},st}),
    W.Jump{0n,framed(inputs(p,i,text)),st})

def header(+h: Nat,+d: Nat,+xs: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Header{h,W.Rows{d,T.stride(),T.columns(),xs}}

def tested(+p: Owner,+h: Nat,+d: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+q: Nat,+text: List<&2,Nat>,+m: Nat) ->
  {ran(T.guard(),W.Run{framed(inputs(program(p,h,d,xs),i,message(q,text))),W.EmptyStack{},live(W.Unknown{})},m) ==
   tests(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,S.rows(xs))),program(p,h,d,xs),i,message(q,text),header(h,d,xs)) : W.Flow}:
  match p:
    case At{_,_,_,_,_,_,_}: {==}

# memory.copy puts the selected row in the frame. The three fields are
# read from there, at the row's own offsets and widths.
def selected(+p: Owner,+h: Nat,+d: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+q: Nat,+text: List<&2,Nat>) -> W.Locals:
  +table = header(h,d,xs)
  row = W.project(T.columns(),S.row_at(xs,i))
  at : W.Slot = W.Record{Nat.add(d,Nat.mul(i,T.stride())),0n,W.RowData{T.stride(),row}}
  W.SetAt{6n,at,W.SetAt{8n,W.Long{i},W.SetAt{7n,W.Rows{d,T.stride(),T.columns(),xs},
    W.SetAt{6n,table,W.SetAt{5n,W.Frame{0n},visited(program(p,h,d,xs),i,message(q,text),table)}}}}}

def sent(+p: Owner,+h: Nat,+d: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+q: Nat,+text: List<&2,Nat>) -> W.Flow:
  args = arguments(program(p,h,d,xs),T.fields(S.row_at(xs,i)),message(q,text))
  W.Run{selected(p,h,d,xs,i,q,text),args,live(W.project(T.columns(),S.row_at(xs,i)))}

def copied(+p: Owner,+h: Nat,+d: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+q: Nat,+text: List<&2,Nat>,+m: Nat) ->
  {ran(T.copy(),W.Run{visited(program(p,h,d,xs),i,message(q,text),header(h,d,xs)),W.EmptyStack{},live(W.Unknown{})},m) ==
   Bool.pick(W.Flow,Nat.is_lt(i,S.rows(xs)),sent(p,h,d,xs,i,q,text),W.Trap{}) : W.Flow}:
  match p:
    case At{_,_,_,_,_,_,_}: {==}

# The other arm passes three literal zeros and the same program and
# message, for the locals left by either failed test.
def zeros(+p: Owner,+h: Nat,+d: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+q: Nat,+text: List<&2,Nat>,+m: Nat,+seen: Bool) ->
  {operands(ran(T.fallback(),W.Run{Bool.pick(W.Locals,seen,
      visited(program(p,h,d,xs),i,message(q,text),header(h,d,xs)),framed(inputs(program(p,h,d,xs),i,message(q,text)))),
      W.EmptyStack{},live(W.Unknown{})},m)) ==
   arguments(program(p,h,d,xs),T.otherwise(),message(q,text)) : W.Stack}:
  match p seen:
    case At{_,_,_,_,_,_,_} True{}: {==}
    case At{_,_,_,_,_,_,_} False{}: {==}

def Passes(+low: Bool,+high: Bool,+p: Owner,+h: Nat,+d: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+q: Nat,+text: List<&2,Nat>,+m: Nat) -> Type:
  +owner = program(p,h,d,xs)
  +view = message(q,text)
  {operands(follow(tests(low,high,owner,i,view,header(h,d,xs)),m)) ==
   arguments(owner,Bool.pick(List<&2,Nat>,Bool.and(low,high),T.fields(S.row_at(xs,i)),T.otherwise()),view) : W.Stack}

def chosen(+low: Bool,+high: Bool,+p: Owner,+h: Nat,+d: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+q: Nat,+text: List<&2,Nat>,+m: Nat,
           fits: {low == True{} : Bool} -> {high == True{} : Bool} -> {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) ->
  Passes(low,high,p,h,d,xs,i,q,text,m):
  match low high:
    case False{} _: zeros(p,h,d,xs,i,q,text,m,False{})
    case True{} False{}: zeros(p,h,d,xs,i,q,text,m,True{})
    case True{} True{}:
      +after = sent(p,h,d,xs,i,q,text)
      +args = arguments(program(p,h,d,xs),T.fields(S.row_at(xs,i)),message(q,text))
      %Equal.sym(W.Flow,ran(T.copy(),W.Run{visited(program(p,h,d,xs),i,message(q,text),header(h,d,xs)),W.EmptyStack{},live(W.Unknown{})},m),
        Bool.pick(W.Flow,Nat.is_lt(i,S.rows(xs)),after,W.Trap{}),copied(p,h,d,xs,i,q,text,m)) :
        {operands(_) == args : W.Stack}
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},fits({==},{==})) :
        {operands(Bool.pick(W.Flow,_,after,W.Trap{})) == args : W.Stack}
      {==}

# For every token number, contiguous table and message, the body reaches
# diagnose_at with the program, the arguments chosen by the source and
# the message. The handoff to diagnose_at is checked separately.
law passed:
  for +p: Owner
  for +h: Nat
  for +d: Nat
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  for +q: Nat
  for +text: List<&2,Nat>
  for +m: Nat
  {operands(reached(program(p,h,d,xs),i,message(q,text),m)) ==
   arguments(program(p,h,d,xs),T.source(xs,i),message(q,text)) : W.Stack}

def passed(p,h,d,xs,i,q,text,m):
  +xs = xs
  +i = i
  +n = S.rows(xs)
  +owner = program(p,h,d,xs)
  +view = message(q,text)
  +ls = inputs(owner,i,view)
  +want = arguments(owner,T.source(xs,i),view)
  %Equal.sym(W.Flow,ran(T.frame(),W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}},m),
    W.Run{framed(ls),W.EmptyStack{},live(W.Unknown{})},allocated(ls,m)) :
    {operands(follow(ran(T.guard(),_,m),m)) == want : W.Stack}
  %Equal.sym(W.Flow,ran(T.guard(),W.Run{framed(ls),W.EmptyStack{},live(W.Unknown{})},m),
    tests(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,n)),owner,i,view,header(h,d,xs)),tested(p,h,d,xs,i,q,text,m)) :
    {operands(follow(_,m)) == want : W.Stack}
  chosen(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,n)),p,h,d,xs,i,q,text,m,
    low => high => natural(Z.high(63n,i),Z.high(63n,n),i,n,low,high))

# If the callee returns with the frame intact, the epilogue restores the
# incoming stack pointer. The locals are those left by a negative number,
# by a number past the end, or by the row copy.
def restores(+ls: W.Locals,+row: W.Slot,+m: Nat) -> Type:
  {ran(T.close(),W.Run{ls,W.EmptyStack{},live(row)},m) ==
    W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}} : W.Flow}

def after(+p: Owner,+h: Nat,+d: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+q: Nat,+text: List<&2,Nat>,+row: W.Slot,+m: Nat) ->
  restores(framed(inputs(program(p,h,d,xs),i,message(q,text))),row,m) &
  restores(visited(program(p,h,d,xs),i,message(q,text),header(h,d,xs)),row,m) &
  restores(selected(p,h,d,xs,i,q,text),row,m):
  ({==},{==},{==})
