import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./DiagnosticFailure.bend as A
import ./DiagnosticSites.bend as N
import ./DiagnosticPositive.bend as Y
import ./DiagnosticBridge.bend as B
import ./DiagnosticAccept.bend as E
import ./DiagnosticParser.bend as R
import ./LocationEntry.bend as L
import ./Visit.bend as V
import ./Target.bend as T
import ./CallerTarget.bend as C

# The first live call consumes a u8 from program.text[at - 1].
# The second consumes the zero returned by an exhausted inline peek.
type Cursor is Data:
  Lex{ptr: Nat,at: Nat,stop: Nat}

def at(t: Cursor) -> Nat:
  match t:
    case Lex{_,i,_}: i

def limit(t: Cursor) -> Nat:
  match t:
    case Lex{_,_,j}: j

def address(t: Cursor) -> Nat:
  match t:
    case Lex{p,_,_}: p

def record(+t: Cursor) -> W.Slot:
  W.Record{address(t),0n,W.Cell{8n,W.Long{at(t)},W.Cell{16n,W.Long{limit(t)},W.Unknown{}}}}

def prior(t: Cursor) -> Nat:
  S.difference(64n,at(t),1n)

def ahead(+t: Cursor) -> Bool:
  Cmp.is_lt(Z.compare(S.sum(64n,at(t),1n),limit(t)))

def context(+c: N.Context) -> N.Context:
  +s = N.site(c)
  entry : V.Site = V.Site{V.owner(s),V.text_at(s),V.text(s),V.bytes_at(s),V.messages(s),V.files_at(s),V.files_data(s),V.more(s),V.sources(s),
    V.others(s),V.table_at(s),V.rows_at(s),V.rows(s),V.source(s),V.start(s),V.end(s),V.message_at(s),T.separator_text(),1n}
  N.Chain{entry,N.depth(c),N.stacks(c),N.data(c),N.frames(c),N.table(c),N.base(c),N.tokens(c)}

def program(c: N.Context) -> W.Slot:
  B.program(Y.caller(context(c)))

def inputs(c: N.Context,t: Cursor,r: Nat,k: Nat,q: Nat) -> W.Locals:
  image : W.Locals = W.ImageAt{49n,15n,2n,q,T.separator_text(),W.BaseLocals{}}
  W.SetAt{3n,W.Long{r},W.SetAt{2n,W.Long{k},W.SetAt{1n,record(t),W.SetAt{0n,program(c),image}}}}

def stack(c: N.Context,k: Nat,q: Nat) -> W.Stack:
  W.Push{W.Packed{q,25n,T.separator_text()},W.Push{W.Long{k},W.Push{program(c),W.EmptyStack{}}}}

def push(ls: W.Locals,v: W.Slot) -> W.Flow:
  W.Run{ls,W.Push{v,W.EmptyStack{}},W.Plain{W.Saved{}}}

def text(c: N.Context) -> List<&2,Nat>:
  V.text(N.site(c))

def loaded(+c: N.Context,t: Cursor,ls: W.Locals) -> W.Locals:
  +addr = V.text_at(N.site(c))
  +data = text(c)
  +view : W.Slot = W.Packed{addr,S.count(data),data}
  W.SetAt{12n,W.Long{prior(t)},W.SetAt{11n,view,W.SetAt{7n,W.Header{addr,view},ls}}}

def bounded(+xs: List<&2,Nat>,+i: Nat,f: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_ge(i,S.count(xs)),W.Trap{},Bool.pick(W.Flow,Nat.is_lt(i,S.count(xs)),f,W.Trap{}))

def safe(+xs: List<&2,Nat>,+i: Nat,+f: W.Flow,+ok: {Nat.is_lt(i,S.count(xs)) == True{} : Bool}) ->
  {bounded(xs,i,f) == f : W.Flow}:
  %Equal.sym(Bool,Nat.is_ge(i,S.count(xs)),False{},L.reached(Nat.cmp(i,S.count(xs)),ok)) :
    {Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,Nat.is_lt(i,S.count(xs)),f,W.Trap{})) == f : W.Flow}
  %Equal.sym(Bool,Nat.is_lt(i,S.count(xs)),True{},ok) :
    {Bool.pick(W.Flow,_,f,W.Trap{}) == f : W.Flow}
  {==}

def read(+c: N.Context,+t: Cursor,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.separator_load(),A.begin(inputs(c,t,r,k,q)),m) ==
   bounded(text(c),prior(t),push(loaded(c,t,inputs(c,t,r,k,q)),W.Small{W.byte(text(c),prior(t))})) : W.Flow}:
  {==}

# Every ASCII digit accepted by lex_hex, including both letter cases.
type Digit is Data:
  Digit0{}
  Digit1{}
  Digit2{}
  Digit3{}
  Digit4{}
  Digit5{}
  Digit6{}
  Digit7{}
  Digit8{}
  Digit9{}
  UpperA{}
  UpperB{}
  UpperC{}
  UpperD{}
  UpperE{}
  UpperF{}
  LowerA{}
  LowerB{}
  LowerC{}
  LowerD{}
  LowerE{}
  LowerF{}

def ascii(d: Digit) -> Nat:
  match d:
    case Digit0{}: 48n
    case Digit1{}: 49n
    case Digit2{}: 50n
    case Digit3{}: 51n
    case Digit4{}: 52n
    case Digit5{}: 53n
    case Digit6{}: 54n
    case Digit7{}: 55n
    case Digit8{}: 56n
    case Digit9{}: 57n
    case UpperA{}: 65n
    case UpperB{}: 66n
    case UpperC{}: 67n
    case UpperD{}: 68n
    case UpperE{}: 69n
    case UpperF{}: 70n
    case LowerA{}: 97n
    case LowerB{}: 98n
    case LowerC{}: 99n
    case LowerD{}: 100n
    case LowerE{}: 101n
    case LowerF{}: 102n

def value(d: Digit) -> Nat:
  match d:
    case Digit0{}: 0n
    case Digit1{}: 1n
    case Digit2{}: 2n
    case Digit3{}: 3n
    case Digit4{}: 4n
    case Digit5{}: 5n
    case Digit6{}: 6n
    case Digit7{}: 7n
    case Digit8{}: 8n
    case Digit9{}: 9n
    case UpperA{}: 10n
    case UpperB{}: 11n
    case UpperC{}: 12n
    case UpperD{}: 13n
    case UpperE{}: 14n
    case UpperF{}: 15n
    case LowerA{}: 10n
    case LowerB{}: 11n
    case LowerC{}: 12n
    case LowerD{}: 13n
    case LowerE{}: 14n
    case LowerF{}: 15n

def decoded(+d: Digit,+ls: W.Locals,+m: Nat) ->
  {A.run(T.separator_digit(),push(ls,W.Small{ascii(d)}),m) == push(ls,W.Long{value(d)}) : W.Flow}:
  match d:
    case Digit0{}: {==}
    case Digit1{}: {==}
    case Digit2{}: {==}
    case Digit3{}: {==}
    case Digit4{}: {==}
    case Digit5{}: {==}
    case Digit6{}: {==}
    case Digit7{}: {==}
    case Digit8{}: {==}
    case Digit9{}: {==}
    case UpperA{}: {==}
    case UpperB{}: {==}
    case UpperC{}: {==}
    case UpperD{}: {==}
    case UpperE{}: {==}
    case UpperF{}: {==}
    case LowerA{}: {==}
    case LowerB{}: {==}
    case LowerC{}: {==}
    case LowerD{}: {==}
    case LowerE{}: {==}
    case LowerF{}: {==}

def sends(+c: N.Context,+t: Cursor,d: Digit) -> Type:
  +Sigma<{Nat.is_lt(prior(t),S.count(text(c))) == True{} : Bool}, _ =>
    +Sigma<{W.byte(text(c),prior(t)) == ascii(d) : Nat}, _ => {ahead(t) == False{} : Bool}>>

def fetched(+c: N.Context,+t: Cursor,+d: Digit,+r: Nat,+k: Nat,+q: Nat,+m: Nat,
            ok: {Nat.is_lt(prior(t),S.count(text(c))) == True{} : Bool},
            digit: {W.byte(text(c),prior(t)) == ascii(d) : Nat}) ->
  {A.run(T.separator_load(),A.begin(inputs(c,t,r,k,q)),m) ==
   push(loaded(c,t,inputs(c,t,r,k,q)),W.Small{ascii(d)}) : W.Flow}:
  +ls = loaded(c,t,inputs(c,t,r,k,q))
  +out = push(ls,W.Small{ascii(d)})
  %safe(text(c),prior(t),out,ok) :
    {A.run(T.separator_load(),A.begin(inputs(c,t,r,k,q)),m) == _ : W.Flow}
  %digit : {A.run(T.separator_load(),A.begin(inputs(c,t,r,k,q)),m) ==
             bounded(text(c),prior(t),push(ls,W.Small{_})) : W.Flow}
  read(c,t,r,k,q,m)

def saved(c: N.Context,t: Cursor,d: Digit,ls: W.Locals) -> W.Locals:
  W.SetAt{9n,W.Flag{False{}},W.SetAt{8n,record(t),W.SetAt{7n,program(c),W.SetAt{11n,W.Long{value(d)},ls}}}}

def armed(+c: N.Context,+t: Cursor,d: Digit,r: Nat,k: Nat,q: Nat) -> W.Locals:
  saved(c,t,d,loaded(c,t,inputs(c,t,r,k,q)))

def checked(+c: N.Context,+t: Cursor,+d: Digit,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.separator_save(),push(loaded(c,t,inputs(c,t,r,k,q)),W.Long{value(d)}),m) ==
   A.begin(armed(c,t,d,r,k,q)) : W.Flow}:
  {==}

def tested(+c: N.Context,+t: Cursor,+d: Digit,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.separator_limit(),A.begin(armed(c,t,d,r,k,q)),m) ==
   push(armed(c,t,d,r,k,q),W.Flag{ahead(t)}) : W.Flow}:
  {==}

def missing(ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Flag{False{}},ls}

def peek() -> W.Code:
  J.emit(J.prefix(T.separator_limit()),T.separator_missing())

def short(+c: N.Context,+t: Cursor,+d: Digit,+r: Nat,+k: Nat,+q: Nat,+m: Nat,done: {ahead(t) == False{} : Bool}) ->
  {A.run(peek(),A.begin(armed(c,t,d,r,k,q)),m) ==
   W.Jump{1n,missing(armed(c,t,d,r,k,q)),W.Plain{W.Saved{}}} : W.Flow}:
  +ls = armed(c,t,d,r,k,q)
  bound : {A.run(T.separator_limit(),A.begin(ls),m) == push(ls,W.Flag{False{}}) : W.Flow} =
    %done : {A.run(T.separator_limit(),A.begin(ls),m) == push(ls,W.Flag{_}) : W.Flow}
    tested(c,t,d,r,k,q,m)
  E.sequence(J.prefix(T.separator_limit()),T.separator_missing(),A.begin(ls),push(ls,W.Flag{False{}}),
    W.Jump{1n,missing(ls),W.Plain{W.Saved{}}},m,bound,{==})

def lookup() -> W.Code:
  W.Block{W.Block{peek(),T.separator_present()},W.End{}}

def absent(+c: N.Context,+t: Cursor,+d: Digit,+r: Nat,+k: Nat,+q: Nat,+m: Nat,done: {ahead(t) == False{} : Bool}) ->
  {A.run(lookup(),A.begin(armed(c,t,d,r,k,q)),m) == A.begin(missing(armed(c,t,d,r,k,q))) : W.Flow}:
  +ls = armed(c,t,d,r,k,q)
  +s : W.State = W.Plain{W.Saved{}}
  +out = missing(ls)
  +g : W.Flow = W.Jump{0n,out,s}
  E.block(W.Block{peek(),T.separator_present()},W.End{},ls,s,g,A.begin(out),m,
    E.block(peek(),T.separator_present(),ls,s,W.Jump{1n,out,s},g,m,
      short(c,t,d,r,k,q,m,done),{==},{==}),{==},{==})

def result(ls: W.Locals) -> W.Locals:
  W.SetAt{12n,W.Limit{True{},0n},missing(ls)}

def after(+ls: W.Locals,+m: Nat) ->
  {A.run(T.separator_fetched(),A.begin(missing(ls)),m) == A.begin(result(ls)) : W.Flow}:
  {==}

def finish(c: N.Context,t: Cursor,d: Digit,r: Nat,k: Nat,q: Nat) -> W.Locals:
  result(armed(c,t,d,r,k,q))

# Keep the signed radix unrestricted. A digit outside the radix
# reports immediately. Otherwise the missing successor reports.
def sign(+c: N.Context,+t: Cursor,+d: Digit,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.separator_sign(),A.begin(finish(c,t,d,r,k,q)),m) ==
   push(finish(c,t,d,r,k,q),W.Flag{Cmp.is_lt(Z.compare(value(d),0n))}) : W.Flow}:
  {==}

def compare(+c: N.Context,+t: Cursor,+d: Digit,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(T.separator_radix(),A.begin(finish(c,t,d,r,k,q)),m) ==
   push(finish(c,t,d,r,k,q),W.Flag{Cmp.is_ge(Z.compare(value(d),r))}) : W.Flow}:
  {==}

def jump(ls: W.Locals) -> W.Flow:
  W.Jump{0n,ls,W.Plain{W.Saved{}}}

def decision(+ls: W.Locals,+m: Nat,+bad: Bool) ->
  {A.run(T.separator_decision(),push(result(ls),W.Flag{bad}),m) == jump(result(ls)) : W.Flow}:
  match bad:
    case True{}: {==}
    case False{}: {==}

def threshold() -> W.Code:
  J.emit(J.prefix(T.separator_radix()),T.separator_decision())

def next() -> W.Code:
  W.Step{W.BrIf{0n},threshold()}

def guard() -> W.Code:
  J.emit(J.prefix(T.separator_sign()),next())

def rejected(+c: N.Context,+t: Cursor,+d: Digit,+r: Nat,+k: Nat,+q: Nat,+m: Nat,+neg: Bool) ->
  {A.run(next(),push(finish(c,t,d,r,k,q),W.Flag{neg}),m) == jump(finish(c,t,d,r,k,q)) : W.Flow}:
  match neg:
    case True{}: {==}
    case False{}:
      +ls = finish(c,t,d,r,k,q)
      +bad = Cmp.is_ge(Z.compare(value(d),r))
      E.sequence(J.prefix(T.separator_radix()),T.separator_decision(),A.begin(ls),push(ls,W.Flag{bad}),jump(ls),m,
        compare(c,t,d,r,k,q,m),decision(armed(c,t,d,r,k,q),m,bad))

def send(tail: W.Code) -> W.Code:
  W.Block{guard(),J.emit(J.prefix(T.separator_args()),tail)}

def sent(+c: N.Context,+t: Cursor,+d: Digit,+r: Nat,+k: Nat,+q: Nat,+m: Nat) ->
  {A.run(send(W.End{}),A.begin(finish(c,t,d,r,k,q)),m) ==
   W.Run{finish(c,t,d,r,k,q),stack(c,k,q),W.Plain{W.Saved{}}} : W.Flow}:
  +ls = finish(c,t,d,r,k,q)
  +s : W.State = W.Plain{W.Saved{}}
  +neg = Cmp.is_lt(Z.compare(value(d),0n))
  E.block(guard(),T.separator_args(),ls,s,jump(ls),W.Run{ls,stack(c,k,q),s},m,
    E.sequence(J.prefix(T.separator_sign()),next(),A.begin(ls),push(ls,W.Flag{neg}),jump(ls),m,
      sign(c,t,d,r,k,q,m),rejected(c,t,d,r,k,q,m,neg)),{==},{==})

def end_digit(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.separator_fetched()),tail)

def end_test(tail: W.Code) -> W.Code:
  J.emit(J.prefix(lookup()),end_digit(tail))

def saved_digit(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.separator_save()),end_test(tail))

def start_digit(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.separator_digit()),saved_digit(tail))

def start(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.separator_load()),start_digit(tail))

def continuation() -> W.Code:
  W.Block{send(W.Call{T.diagnose(),3n,C.code(),W.End{}}),T.separator_suffix()}

def split() ->
  {W.Block{start(continuation()),W.End{}} == T.separator_code() : W.Code}:
  {==}

# Unsigned out-of-bounds on the preceding read traps before either
# hex conversion. Include all the remaining instructions in this case.
def trapped(+c: N.Context,+t: Cursor,+r: Nat,+k: Nat,+q: Nat,+m: Nat,
            bad: {Nat.is_lt(prior(t),S.count(text(c))) == False{} : Bool}) ->
  {A.run(T.separator_code(),A.begin(inputs(c,t,r,k,q)),m) == W.Trap{} : W.Flow}:
  +ls = inputs(c,t,r,k,q)
  +out = push(loaded(c,t,ls),W.Small{W.byte(text(c),prior(t))})
  +ge = Nat.is_ge(prior(t),S.count(text(c)))
  stop : {bounded(text(c),prior(t),out) == W.Trap{} : W.Flow} =
    %Equal.sym(Bool,Nat.is_lt(prior(t),S.count(text(c))),False{},bad) :
      {Bool.pick(W.Flow,ge,W.Trap{},Bool.pick(W.Flow,_,out,W.Trap{})) == W.Trap{} : W.Flow}
    R.trapped(ge,out)
  %split() : {A.run(_,A.begin(ls),m) == W.Trap{} : W.Flow}
  E.block(start(continuation()),W.End{},ls,W.Plain{W.Saved{}},W.Trap{},W.Trap{},m,
    E.sequence(J.prefix(T.separator_load()),start_digit(continuation()),A.begin(ls),W.Trap{},W.Trap{},m,
      Equal.trans(W.Flow,A.run(T.separator_load(),A.begin(ls),m),bounded(text(c),prior(t),out),W.Trap{},
        read(c,t,r,k,q,m),stop),{==}),{==},{==})

# Stop inside the reporting arm with all three call operands.
def cut() -> W.Code:
  W.Block{send(W.End{}),W.End{}}

def passed(c: N.Context,t: Cursor,r: Nat,k: Nat,q: Nat,m: Nat) -> W.Flow:
  A.run(start(cut()),A.begin(inputs(c,t,r,k,q)),m)

def chosen(+c: N.Context,+t: Cursor,+d: Digit,+r: Nat,+k: Nat,+q: Nat,+m: Nat,go: sends(c,t,d)) ->
  {passed(c,t,r,k,q,m) == W.Run{finish(c,t,d,r,k,q),stack(c,k,q),W.Plain{W.Saved{}}} : W.Flow}:
  (ok,digit,done) = go
  +initial = inputs(c,t,r,k,q)
  +ls = loaded(c,t,initial)
  +first = push(ls,W.Small{ascii(d)})
  +number = push(ls,W.Long{value(d)})
  +ready = armed(c,t,d,r,k,q)
  +empty = A.begin(missing(ready))
  +out : W.Flow = W.Run{result(ready),stack(c,k,q),W.Plain{W.Saved{}}}
  E.sequence(J.prefix(T.separator_load()),start_digit(cut()),A.begin(initial),first,out,m,fetched(c,t,d,r,k,q,m,ok,digit),
    E.sequence(J.prefix(T.separator_digit()),saved_digit(cut()),first,number,out,m,decoded(d,ls,m),
      E.sequence(J.prefix(T.separator_save()),end_test(cut()),number,A.begin(ready),out,m,checked(c,t,d,r,k,q,m),
        E.sequence(J.prefix(lookup()),end_digit(cut()),A.begin(ready),empty,out,m,absent(c,t,d,r,k,q,m,done),
          E.sequence(J.prefix(T.separator_fetched()),cut(),empty,A.begin(result(ready)),out,m,
            after(ready,m),E.block(send(W.End{}),W.End{},result(ready),W.Plain{W.Saved{}},out,out,m,
              sent(c,t,d,r,k,q,m),{==},{==}))))))
