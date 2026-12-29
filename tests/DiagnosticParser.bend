import Base
import ./Query.bend as Q
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as Path
import ./Goose.bend as G
import ./Target.bend as T
import ./ParserSource.bend as P
import ./LocationEntry.bend as L

# A cursor stores the token slice directly. The position and end use
# signed words. Both flags occupy single bytes in the packed record.
type Cursor is Data:
  At{addr: Nat,base: Nat,index: Nat,bound: Nat,tokens: List<&2,List<&2,Nat>>,tentative: Bool,failed: Bool,other: W.Slot}

def address(c: Cursor) -> Nat:
  match c:
    case At{a,_,_,_,_,_,_,_}: a

def position(c: Cursor) -> Nat:
  match c:
    case At{_,_,i,_,_,_,_,_}: i

def limit(c: Cursor) -> Nat:
  match c:
    case At{_,_,_,n,_,_,_,_}: n

def rows(c: Cursor) -> List<&2,List<&2,Nat>>:
  match c:
    case At{_,_,_,_,xs,_,_,_}: xs

def tentative(c: Cursor) -> Bool:
  match c:
    case At{_,_,_,_,_,t,_,_}: t

def failed(c: Cursor) -> Bool:
  match c:
    case At{_,_,_,_,_,_,f,_}: f

def columns() -> W.Slot:
  W.SliceAt{24n,W.Column{30n,7n,W.Byte{},W.Column{31n,8n,W.Byte{},W.Unknown{}}}}

def table(c: Cursor) -> W.Slot:
  match c:
    case At{_,base,_,_,xs,_,_,_}: W.Rows{base,32n,columns(),xs}

def retained(c: Cursor) -> W.Slot:
  match c:
    case At{_,_,_,_,_,_,_,r}: r

def fields(+c: Cursor,flag: Bool) -> W.Slot:
  rest = retained(c)
  W.Entry{8n,1n,W.Long{position(c)},W.Entry{16n,2n,W.Long{limit(c)},W.Entry{24n,3n,table(c),
    W.Entry{72n,16n,W.Flag{tentative(c)},W.Entry{73n,17n,W.Flag{flag},rest}}}}}

def pointer(+c: Cursor,i: Nat) -> W.Slot:
  W.Mutable{address(c),i,fields(c,failed(c))}

def inputs(c: Cursor,p: W.Slot,msg: W.Slot) -> W.Locals:
  W.SetAt{2n,msg,W.SetAt{1n,pointer(c,0n),W.SetAt{0n,p,W.BaseLocals{}}}}

def written(c: Cursor) -> W.State:
  W.Editing{W.Saved{},fields(c,True{})}

def begin(+ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.prepare(ls,W.initial(W.get(ls,0n)))}

def run(code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  Path.path(W.exec(code,f,m))

def dirty(+c: Cursor,p: W.Slot,msg: W.Slot) -> W.Locals:
  W.SetAt{5n,W.Flag{True{}},W.SetAt{4n,pointer(c,73n),inputs(c,p,msg)}}

def view(q: Nat,+text: List<&2,Nat>) -> W.Slot:
  W.Packed{q,S.count(text),text}

def marked(+c: Cursor,+p: W.Slot,+q: Nat,+text: List<&2,Nat>,+m: Nat) ->
  {run(T.parser_mark(),begin(inputs(c,p,view(q,text))),m) == W.Run{dirty(c,p,view(q,text)),W.EmptyStack{},written(c)} : W.Flow}:
  {==}

def tested(+c: Cursor,+p: W.Slot,+msg: W.Slot,+m: Nat) ->
  {run(T.parser_tentative(),W.Run{dirty(c,p,msg),W.EmptyStack{},written(c)},m) ==
   Bool.pick(W.Flow,tentative(c),W.Jump{0n,dirty(c,p,msg),written(c)},W.Run{dirty(c,p,msg),W.EmptyStack{},written(c)}) : W.Flow}:
  {==}

def numbered(+c: Cursor) -> Bool:
  Cmp.is_lt(Z.compare(position(c),limit(c)))

def kind(+c: Cursor) -> Bool:
  Nat.is_eq(S.cell(S.row_at(rows(c),position(c)),7n),0n)

def bit(+c: Cursor) -> Bool:
  Nat.is_ne(B.masked(8n,S.cell(S.row_at(rows(c),position(c)),8n),1n),0n)

def fatal(+c: Cursor) -> Bool:
  Bool.and(Bool.and(numbered(c),kind(c)),bit(c))

def viewing(+c: Cursor,p: W.Slot,msg: W.Slot) -> W.Locals:
  W.SetAt{4n,pointer(c,0n),dirty(c,p,msg)}

def loaded(+c: Cursor,ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Long{position(c)},W.SetAt{6n,table(c),ls}}

def out(c: Cursor,ls: W.Locals,b: Bool) -> W.Flow:
  W.Run{W.SetAt{3n,W.Flag{b},ls},W.EmptyStack{},written(c)}

def bounded(+c: Cursor,result: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_ge(position(c),S.rows(rows(c))),W.Trap{},
    Bool.pick(W.Flow,Nat.is_lt(position(c),S.rows(rows(c))),result,W.Trap{}))

def cases(+c: Cursor,+ls: W.Locals,b: Bool) -> W.Flow:
  +seen = loaded(c,ls)
  +end = out(c,loaded(c,seen),bit(c))
  Bool.pick(W.Flow,b,
    bounded(c,Bool.pick(W.Flow,kind(c),bounded(c,end),out(c,seen,False{}))),
    out(c,ls,False{}))

def answer(+c: Cursor,ls: W.Locals) -> W.Flow:
  cases(c,ls,numbered(c))

def checked(+c: Cursor,+p: W.Slot,+msg: W.Slot,+m: Nat) ->
  {run(T.parser_fatal(),W.Run{dirty(c,p,msg),W.EmptyStack{},written(c)},m) ==
   answer(c,viewing(c,p,msg)) : W.Flow}:
  match c:
    case At{a,base,i,n,xs,t,f,rest}: {==}

def guard(active: Bool,+row: List<&2,Nat>) -> Q.Test:
  Q.Both{Q.Both{Q.Given{active},Q.EqualTo{S.cell(row,7n),0n}},Q.BitAt{S.cell(row,8n),0n,7n}}

def goal(+c: Cursor) -> Q.Test:
  guard(numbered(c),S.row_at(rows(c),position(c)))

def inside(+c: Cursor) -> Bool:
  Nat.is_lt(position(c),S.rows(rows(c)))

def outside(+c: Cursor) -> Bool:
  Nat.is_ge(position(c),S.rows(rows(c)))

def finished(+c: Cursor) -> S.Value:
  S.put(1n,S.word(position(c)),S.put(2n,S.word(limit(c)),S.put(3n,S.table(rows(c)),
    S.put(16n,S.bit(tentative(c)),S.put(17n,S.bit(True{}),S.blank())))))

def should(t: Bool,test: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.invert(S.bit(t)),S.invert(test))

def report(+c: Cursor) -> S.Value:
  should(tentative(c),Q.source(goal(c),inside(c),S.Exact{}))

def original(+c: Cursor,text: List<&2,Nat>) -> G.Env:
  P.inputs(position(c),limit(c),rows(c),tentative(c),failed(c),text)

def source(+c: Cursor,+text: List<&2,Nat>) ->
  {G.eval(P.tree(),original(c,text),S.Exact{}) ==
   S.choose(report(c),S.Fault{},finished(c)) : S.Value}:
  {==}

def active(+c: Cursor) -> Type:
  {numbered(c) == True{} : Bool} -> {inside(c) == True{} : Bool}

def permitted(+c: Cursor) -> Data:
  {Bool.or(tentative(c),Bool.or(Bool.not(numbered(c)),inside(c))) == True{} : Bool}

def usable(+c: Cursor,ok: permitted(c),no: {tentative(c) == False{} : Bool},
           yes: {numbered(c) == True{} : Bool}) ->
  {inside(c) == True{} : Bool}:
  %yes : {Bool.or(Bool.not(_),inside(c)) == True{} : Bool}
  %no : {Bool.or(_,Bool.or(Bool.not(numbered(c)),inside(c))) == True{} : Bool}
  ok

def linked(+c: Cursor) ->
  {Q.matches(goal(c)) == fatal(c) : Bool}:
  +x = S.cell(S.row_at(rows(c),position(c)),8n)
  %B.masked_bit(0n,7n,x) : {Bool.and(Bool.and(numbered(c),kind(c)),_) == fatal(c) : Bool}
  {==}

def allowed(+b: Bool,+i: Bool,+row: List<&2,Nat>,ok: {b == True{} : Bool} -> {i == True{} : Bool}) ->
  {Q.source(guard(b,row),i,S.Exact{}) == S.bit(Q.matches(guard(b,row))) : S.Value}:
  match b:
    case False{}: {==}
    case True{}:
      +q = guard(True{},row)
      %Equal.sym(Bool,i,True{},ok({==})) :
        {Q.source(q,_,S.Exact{}) == S.bit(Q.matches(q)) : S.Value}
      Q.present(q)

def decision(+t: Bool,+test: S.Value,+b: Bool,
             agreement: {t == False{} : Bool} -> {test == S.bit(b) : S.Value}) ->
  {should(t,test) == S.bit(Bool.not(Bool.or(t,b))) : S.Value}:
  match t:
    case True{}: {==}
    case False{}:
      %Equal.sym(S.Value,test,S.bit(b),agreement({==})) :
        {should(False{},_) == S.bit(Bool.not(b)) : S.Value}
      {==}

def sends(+c: Cursor) -> Bool:
  Bool.not(Bool.or(tentative(c),fatal(c)))

def source_decision(+c: Cursor,ok: permitted(c)) ->
  {report(c) == S.bit(sends(c)) : S.Value}:
  decision(tentative(c),Q.source(goal(c),inside(c),S.Exact{}),fatal(c),no =>
    %linked(c) : {Q.source(goal(c),inside(c),S.Exact{}) == S.bit(_) : S.Value}
    allowed(numbered(c),inside(c),S.row_at(rows(c),position(c)),yes => usable(c,ok,no,yes)))

# The skipped arm continues past the inner block and immediately
# leaves the outer block. The reporting arm stops at the actual call.
type Outcome is Data:
  Returned{state: W.State}
  Calling{args: W.Stack,state: W.State}
  Invalid{}

def returned(f: W.Flow) -> Outcome:
  match f:
    case W.Run{_,W.EmptyStack{},state}: Returned{state}
    case _: Invalid{}

def finish(f: W.Flow,m: Nat) -> Outcome:
  match f:
    case W.Jump{0n,ls,state}:
      returned(W.leave(run(T.parser_return(),W.leave(W.Jump{0n,ls,state}),m)))
    case W.Run{_,args,state}: Calling{args,state}
    case _: Invalid{}

def pass(f: W.Flow,+m: Nat) -> Outcome:
  finish(run(T.parser_forward(),run(T.parser_stop(),f,m),m),m)

def check(f: W.Flow,+m: Nat) -> Outcome:
  pass(run(T.parser_fatal(),f,m),m)

def parse(+ls: W.Locals,+m: Nat) -> Outcome:
  check(run(T.parser_tentative(),run(T.parser_mark(),begin(ls),m),m),m)

def skipped(+ls: W.Locals,+s: W.State,+m: Nat) ->
  {check(W.Jump{0n,ls,s},m) == Returned{s} : Outcome}:
  {==}

type Call is Data:
  Report{owner: Nat,record: W.Slot,address: Nat,text: List<&2,Nat>}

def program(d: Call) -> W.Slot:
  match d:
    case Report{owner,data,_,_}: W.Record{owner,0n,data}

def message(d: Call) -> W.Slot:
  match d:
    case Report{_,_,ptr,text}: view(ptr,text)

def stack(c: Cursor,+d: Call) -> W.Stack:
  W.Push{message(d),W.Push{W.Long{position(c)},W.Push{program(d),W.EmptyStack{}}}}

def expected(+c: Cursor,d: Call,skip: Bool) -> Outcome:
  Bool.pick(Outcome,skip,Returned{written(c)},Calling{stack(c,d),written(c)})

def read(+c: Cursor,+d: Call) -> W.Locals:
  viewing(c,program(d),message(d))

def untouched(+c: Cursor,+d: Call,+m: Nat) ->
  {pass(out(c,read(c,d),False{}),m) == expected(c,d,False{}) : Outcome}:
  match d:
    case Report{p,x,q,text}: {==}

def seen(+c: Cursor,+d: Call,+m: Nat) ->
  {pass(out(c,loaded(c,read(c,d)),False{}),m) == expected(c,d,False{}) : Outcome}:
  match d:
    case Report{p,x,q,text}: {==}

def twice(+c: Cursor,+d: Call,+b: Bool,+m: Nat) ->
  {pass(out(c,loaded(c,loaded(c,read(c,d))),b),m) == expected(c,d,b) : Outcome}:
  match d b:
    case Report{p,x,q,text} False{}: {==}
    case Report{p,x,q,text} True{}: {==}

def safe(+c: Cursor,+f: W.Flow,+ok: {inside(c) == True{} : Bool}) ->
  {bounded(c,f) == f : W.Flow}:
  %Equal.sym(Bool,outside(c),False{},L.reached(Nat.cmp(position(c),S.rows(rows(c))),ok)) :
    {Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,inside(c),f,W.Trap{})) == f : W.Flow}
  %Equal.sym(Bool,inside(c),True{},ok) :
    {Bool.pick(W.Flow,_,f,W.Trap{}) == f : W.Flow}
  {==}

def fallback(+c: Cursor,+d: Call,+eof: Bool) -> W.Flow:
  +ls = loaded(c,read(c,d))
  Bool.pick(W.Flow,eof,bounded(c,out(c,loaded(c,ls),bit(c))),out(c,ls,False{}))

def flags(+c: Cursor,+d: Call,+eof: Bool,+m: Nat,+ok: {inside(c) == True{} : Bool}) ->
  {pass(fallback(c,d,eof),m) == expected(c,d,Bool.and(eof,bit(c))) : Outcome}:
  match eof:
    case False{}: seen(c,d,m)
    case True{}:
      +f = out(c,loaded(c,loaded(c,read(c,d))),bit(c))
      %Equal.sym(W.Flow,bounded(c,f),f,safe(c,f,ok)) :
        {pass(_,m) == expected(c,d,bit(c)) : Outcome}
      twice(c,d,bit(c),m)

def identified(+c: Cursor,+d: Call,+b: Bool,+m: Nat,ok: {b == True{} : Bool} -> {inside(c) == True{} : Bool}) ->
  {pass(cases(c,read(c,d),b),m) == expected(c,d,Bool.and(Bool.and(b,kind(c)),bit(c))) : Outcome}:
  match b:
    case False{}: untouched(c,d,m)
    case True{}:
      +in_bounds = ok({==})
      +f = fallback(c,d,kind(c))
      %Equal.sym(W.Flow,bounded(c,f),f,safe(c,f,in_bounds)) :
        {pass(_,m) == expected(c,d,Bool.and(kind(c),bit(c))) : Outcome}
      flags(c,d,kind(c),m,in_bounds)

def after(+c: Cursor,+d: Call) -> W.Locals:
  dirty(c,program(d),message(d))

def leave(+c: Cursor,+d: Call,t: Bool) -> W.Flow:
  Bool.pick(W.Flow,t,W.Jump{0n,after(c,d),written(c)},W.Run{after(c,d),W.EmptyStack{},written(c)})

def resolved(+c: Cursor,+d: Call,+t: Bool,+m: Nat,ok: {t == False{} : Bool} -> active(c)) ->
  {check(leave(c,d,t),m) == expected(c,d,Bool.or(t,fatal(c))) : Outcome}:
  match t:
    case True{}: skipped(after(c,d),written(c),m)
    case False{}:
      +start : W.Flow = W.Run{after(c,d),W.EmptyStack{},written(c)}
      %Equal.sym(W.Flow,run(T.parser_fatal(),start,m),answer(c,read(c,d)),checked(c,program(d),message(d),m)) :
        {pass(_,m) == expected(c,d,fatal(c)) : Outcome}
      identified(c,d,numbered(c),m,ok({==}))

def called(+c: Cursor,+d: Call,m: Nat) -> Outcome:
  parse(inputs(c,program(d),message(d)),m)

def wrote(+c: Cursor,+d: Call,+m: Nat) ->
  {run(T.parser_mark(),begin(inputs(c,program(d),message(d))),m) ==
   W.Run{after(c,d),W.EmptyStack{},written(c)} : W.Flow}:
  match d:
    case Report{a,s,q,text}: marked(c,W.Record{a,0n,s},q,text,m)

def open(+c: Cursor,+d: Call,+m: Nat) -> W.Flow:
  +first = begin(inputs(c,program(d),message(d)))
  run(T.parser_tentative(),run(T.parser_mark(),first,m),m)

def started(+c: Cursor,+d: Call,+m: Nat) ->
  {open(c,d,m) == leave(c,d,tentative(c)) : W.Flow}:
  +first = begin(inputs(c,program(d),message(d)))
  +marked : W.Flow = W.Run{after(c,d),W.EmptyStack{},written(c)}
  %Equal.sym(W.Flow,run(T.parser_mark(),first,m),marked,wrote(c,d,m)) :
    {run(T.parser_tentative(),_,m) == leave(c,d,tentative(c)) : W.Flow}
  tested(c,program(d),message(d),m)

def received(+c: Cursor,+d: Call,+m: Nat,ok: permitted(c)) ->
  {called(c,d,m) == expected(c,d,Bool.or(tentative(c),fatal(c))) : Outcome}:
  %Equal.sym(W.Flow,open(c,d,m),leave(c,d,tentative(c)),started(c,d,m)) :
    {check(_,m) == expected(c,d,Bool.or(tentative(c),fatal(c))) : Outcome}
  resolved(c,d,tentative(c),m,no => yes => usable(c,ok,no,yes))

# A failed token bound reaches the abort in the inlined helper. It
# cannot be counted as a skipped report or as a forwarded diagnostic.
def trapped(+b: Bool,+f: W.Flow) ->
  {Bool.pick(W.Flow,b,W.Trap{},Bool.pick(W.Flow,False{},f,W.Trap{})) == W.Trap{} : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: {==}

def denied(+c: Cursor,+d: Call,+m: Nat,+required: {tentative(c) == False{} : Bool},
           +before: {numbered(c) == True{} : Bool},+bad: {inside(c) == False{} : Bool}) ->
  {called(c,d,m) == Invalid{} : Outcome}:
  +marked : W.Flow = W.Run{after(c,d),W.EmptyStack{},written(c)}
  %Equal.sym(W.Flow,open(c,d,m),leave(c,d,tentative(c)),started(c,d,m)) :
    {check(_,m) == Invalid{} : Outcome}
  %Equal.sym(Bool,tentative(c),False{},required) : {check(leave(c,d,_),m) == Invalid{} : Outcome}
  %Equal.sym(W.Flow,run(T.parser_fatal(),marked,m),answer(c,read(c,d)),checked(c,program(d),message(d),m)) :
    {pass(_,m) == Invalid{} : Outcome}
  %Equal.sym(Bool,numbered(c),True{},before) : {pass(cases(c,read(c,d),_),m) == Invalid{} : Outcome}
  +f = fallback(c,d,kind(c))
  %Equal.sym(Bool,inside(c),False{},bad) :
    {pass(Bool.pick(W.Flow,outside(c),W.Trap{},Bool.pick(W.Flow,_,f,W.Trap{})),m) == Invalid{} : Outcome}
  %Equal.sym(W.Flow,Bool.pick(W.Flow,outside(c),W.Trap{},Bool.pick(W.Flow,False{},f,W.Trap{})),W.Trap{},trapped(outside(c),f)) :
    {pass(_,m) == Invalid{} : Outcome}
  {==}

def branch(+c: Cursor,d: Call,decision: S.Value) -> Outcome:
  match decision:
    case S.Good{S.Bit{True{}}}: Calling{stack(c,d),written(c)}
    case S.Good{S.Bit{False{}}}: Returned{written(c)}
    case _: Invalid{}

def agree(+c: Cursor,+d: Call,+b: Bool) ->
  {expected(c,d,b) == branch(c,d,S.bit(Bool.not(b))) : Outcome}:
  match b:
    case True{}: {==}
    case False{}: {==}

def agreed(+c: Cursor,+d: Call,+m: Nat,+ok: permitted(c)) ->
  {called(c,d,m) == branch(c,d,report(c)) : Outcome}:
  %Equal.sym(S.Value,report(c),S.bit(sends(c)),source_decision(c,ok)) :
    {called(c,d,m) == branch(c,d,_) : Outcome}
  +b = Bool.or(tentative(c),fatal(c))
  Equal.trans(Outcome,called(c,d,m),expected(c,d,b),branch(c,d,S.bit(sends(c))),received(c,d,m,ok),agree(c,d,b))

def passed(+c: Cursor,+d: Call,+m: Nat,ok: permitted(c),yes: {report(c) == S.bit(True{}) : S.Value}) ->
  {called(c,d,m) == Calling{stack(c,d),written(c)} : Outcome}:
  %yes : {called(c,d,m) == branch(c,d,_) : Outcome}
  agreed(c,d,m,ok)

# The captured arm that reports still returns a stop. Its exact source
# condition is checked separately above. On the other arm compare the
# entire projection, including the two flags and the borrowed token slice.
def observed(o: Outcome) -> S.Value:
  match o:
    case Returned{W.Editing{W.Saved{},fields}}: W.snapshot(fields)
    case _: S.Fault{}

def saved(+c: Cursor,tail: {retained(c) == W.Unknown{} : W.Slot}) ->
  {W.snapshot(fields(c,True{})) == finished(c) : S.Value}:
  match c:
    case At{a,+base,+i,+n,+xs,+t,f,+rest}:
      +table : W.Slot = W.Rows{base,32n,columns(),xs}
      %Equal.sym(W.Slot,rest,W.Unknown{},tail) :
        {W.snapshot(W.Entry{8n,1n,W.Long{i},W.Entry{16n,2n,W.Long{n},W.Entry{24n,3n,table,
          W.Entry{72n,16n,W.Flag{t},W.Entry{73n,17n,W.Flag{True{}},_}}}}}) ==
         finished(At{a,base,i,n,xs,t,f,rest}) : S.Value}
      {==}

def compared(+c: Cursor,+d: Call,+b: Bool,tail: {retained(c) == W.Unknown{} : W.Slot}) ->
  {observed(branch(c,d,S.bit(b))) == S.choose(S.bit(b),S.Fault{},finished(c)) : S.Value}:
  match b:
    case False{}: saved(c,tail)
    case True{}: {==}

def text(d: Call) -> List<&2,Nat>:
  match d:
    case Report{_,_,_,xs}: xs

def projected(+c: Cursor,+d: Call,+m: Nat,+ok: permitted(c),tail: {retained(c) == W.Unknown{} : W.Slot}) ->
  {observed(called(c,d,m)) == G.eval(P.tree(),original(c,text(d)),S.Exact{}) : S.Value}:
  %Equal.sym(Outcome,called(c,d,m),branch(c,d,report(c)),agreed(c,d,m,ok)) :
    {observed(_) == G.eval(P.tree(),original(c,text(d)),S.Exact{}) : S.Value}
  %Equal.sym(S.Value,G.eval(P.tree(),original(c,text(d)),S.Exact{}),
     S.choose(report(c),S.Fault{},finished(c)),source(c,text(d))) :
    {observed(branch(c,d,report(c))) == _ : S.Value}
  %Equal.sym(S.Value,report(c),S.bit(sends(c)),source_decision(c,ok)) :
    {observed(branch(c,d,_)) == S.choose(_,S.Fault{},finished(c)) : S.Value}
  compared(c,d,sends(c),tail)
