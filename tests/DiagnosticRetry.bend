import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./Target.bend as T
import ./DiagnosticParser.bend as P
import ./DiagnosticAngle.bend as A
import ./DiagnosticAccept.bend as E

def next(i: Nat) -> Nat:
  S.sum(64n,i,1n)

def at(+c: P.Cursor,i: Nat) -> P.Cursor:
  P.At{P.address(c),A.base(c),i,P.limit(c),P.rows(c),P.tentative(c),P.failed(c),P.retained(c)}

def byte(c: P.Cursor,i: Nat) -> Nat:
  S.cell(S.row_at(P.rows(c),i),7n)

def valid(c: P.Cursor,i: Nat) -> Bool:
  Nat.is_ne(byte(c,i),255n)

def past(c: P.Cursor,i: Nat) -> Bool:
  Cmp.is_ge(Z.compare(next(i),P.limit(c)))

# n counts taken backedges. Even when n is zero the loop must
# execute one of the exit branches. Each step reads a real row.
def scan(n: Nat,+c: P.Cursor,+i: Nat) -> Type:
  match n:
    case 0n:
      {Bool.pick(Bool,valid(c,i),True{},past(c,i)) == True{} : Bool}
    case 1n+k:
      {valid(c,i) == False{} : Bool} & {past(c,i) == False{} : Bool} &
      {P.outside(at(c,next(i))) == False{} : Bool} & {P.inside(at(c,next(i))) == True{} : Bool} &
      scan(k,c,next(i))

def retry(+c: P.Cursor,n: Nat) -> Type:
  {E.past(c) == False{} : Bool} & {P.outside(E.at(c)) == False{} : Bool} &
  {P.inside(E.at(c)) == True{} : Bool} & {E.valid(c) == False{} : Bool} &
  scan(n,c,E.index(c))

def last(n: Nat,i: Nat) -> Nat:
  match n:
    case 0n: i
    case 1n+k: last(k,next(i))

# The backedge changes two locals. The cursor continues to hold
# the first invalid index and byte until the two publication stores.
def base(+c: P.Cursor) -> W.Slot:
  W.RowBase{A.base(c),32n,P.columns(),P.rows(c)}

def value(+ls: W.Locals,+j: Nat,+v: W.Slot) -> Data:
  {W.get(ls,j) == v : W.Slot}

def fixed(+c: P.Cursor,h: E.Match,a: E.Args,+ls: W.Locals) -> Data:
  +Sigma<value(ls,0n,E.program(a)), _ =>
    +Sigma<value(ls,4n,P.pointer(E.original(c,h),0n)), _ =>
      +Sigma<value(ls,6n,base(c)), _ =>
        +Sigma<value(ls,7n,W.Long{P.position(c)}), _ =>
          +Sigma<value(ls,10n,W.Long{P.limit(c)}), _ =>
            value(ls,11n,W.Long{S.rows(P.rows(c))})>>>>>

def live(+c: P.Cursor,h: E.Match,a: E.Args,+i: Nat,+ls: W.Locals) -> Data:
  +Sigma<fixed(c,h,a,ls), _ =>
    +Sigma<value(ls,12n,W.Long{i}), _ => value(ls,5n,W.Small{byte(c,i)})>>

def move(c: P.Cursor,+i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Small{byte(c,i)},W.SetAt{12n,W.Long{i},ls}}

def trail(n: Nat,+c: P.Cursor,+i: Nat,ls: W.Locals) -> W.Locals:
  match n:
    case 0n: ls
    case 1n+k: trail(k,c,next(i),move(c,next(i),ls))

def moved(+c: P.Cursor,+h: E.Match,+a: E.Args,+i: Nat,+ls: W.Locals,ok: live(c,h,a,i,ls)) ->
  live(c,h,a,next(i),move(c,next(i),ls)):
  (stable,_,_) = ok
  (stable,{==},{==})

def kept(+n: Nat,+c: P.Cursor,+h: E.Match,+a: E.Args,+i: Nat,+ls: W.Locals,ok: live(c,h,a,i,ls)) ->
  live(c,h,a,last(n,i),trail(n,c,i,ls)):
  match n:
    case 0n: ok
    case 1n+k:
      kept(k,c,h,a,next(i),move(c,next(i),ls),moved(c,h,a,i,ls,ok))

def back(+ls: W.Locals,+j: Nat,+v: W.Slot,h: value(ls,j,v)) -> {v == W.get(ls,j) : W.Slot}:
  Equal.sym(W.Slot,W.get(ls,j),v,h)

def tested(+c: P.Cursor,+i: Nat,+ls: W.Locals,+m: Nat,v: value(ls,5n,W.Small{byte(c,i)})) ->
  {P.run(T.angle_valid(),E.run(ls,E.updated(c)),m) ==
   Bool.pick(W.Flow,valid(c,i),W.Jump{1n,ls,E.updated(c)},E.run(ls,E.updated(c))) : W.Flow}:
  +s = E.updated(c)
  %back(ls,5n,W.Small{byte(c,i)},v) :
    {P.run(C.after(1n,T.angle_valid()),W.push(_,ls,W.EmptyStack{},s),m) ==
     Bool.pick(W.Flow,valid(c,i),W.Jump{1n,ls,s},E.run(ls,s)) : W.Flow}
  {==}

def compared(+c: P.Cursor,+a: E.Args,+i: Nat,+ls: W.Locals,+m: Nat,
             pos: value(ls,12n,W.Long{i}),p: value(ls,0n,E.program(a)),limit: value(ls,10n,W.Long{P.limit(c)})) ->
  {P.run(T.angle_bound(),E.run(ls,E.updated(c)),m) ==
   Bool.pick(W.Flow,past(c,i),W.Jump{1n,ls,E.updated(c)},E.run(ls,E.updated(c))) : W.Flow}:
  match a:
    case E.From{owner,r,q}:
      +s = E.updated(c)
      +out = Bool.pick(W.Flow,past(c,i),W.Jump{1n,ls,s},E.run(ls,s))
      %back(ls,12n,W.Long{i},pos) :
        {P.run(C.after(1n,T.angle_bound()),W.push(_,ls,W.EmptyStack{},s),m) == out : W.Flow}
      %back(ls,0n,W.Record{owner,0n,r},p) :
        {P.run(C.after(3n,T.angle_bound()),W.add64(i,1n,_,ls,W.EmptyStack{},s),m) == out : W.Flow}
      %back(ls,10n,W.Long{P.limit(c)},limit) :
        {P.run(C.after(4n,T.angle_bound()),W.push(_,ls,W.Push{W.Long{next(i)},W.EmptyStack{}},s),m) == out : W.Flow}
      {==}

def checked(+c: P.Cursor,+a: E.Args,+i: Nat,+ls: W.Locals,+m: Nat,
            pos: value(ls,12n,W.Long{i}),p: value(ls,0n,E.program(a)),length: value(ls,11n,W.Long{S.rows(P.rows(c))})) ->
  {P.run(T.angle_step(),E.run(ls,E.updated(c)),m) ==
   Bool.pick(W.Flow,P.outside(at(c,next(i))),W.Trap{},E.run(W.SetAt{12n,W.Long{next(i)},ls},E.updated(c))) : W.Flow}:
  match a:
    case E.From{owner,r,q}:
      +s = E.updated(c)
      +advanced : W.Locals = W.SetAt{12n,W.Long{next(i)},ls}
      +out = Bool.pick(W.Flow,P.outside(at(c,next(i))),W.Trap{},E.run(advanced,s))
      %back(ls,12n,W.Long{i},pos) :
        {P.run(C.after(1n,T.angle_step()),W.push(_,ls,W.EmptyStack{},s),m) == out : W.Flow}
      %back(ls,0n,W.Record{owner,0n,r},p) :
        {P.run(C.after(3n,T.angle_step()),W.add64(i,1n,_,ls,W.EmptyStack{},s),m) == out : W.Flow}
      %back(ls,11n,W.Long{S.rows(P.rows(c))},length) :
        {P.run(C.after(5n,T.angle_step()),W.push(_,advanced,W.Push{W.Long{next(i)},W.EmptyStack{}},s),m) == out : W.Flow}
      {==}

def read(+c: P.Cursor,+i: Nat,+ls: W.Locals,+m: Nat,b: value(ls,6n,base(c))) ->
  {P.run(T.angle_read(),E.run(W.SetAt{12n,W.Long{i},ls},E.updated(c)),m) ==
   Bool.pick(W.Flow,P.inside(at(c,i)),E.run(move(c,i,ls),E.updated(c)),W.Trap{}) : W.Flow}:
  +s = E.updated(c)
  %back(ls,6n,base(c),b) :
    {P.run(C.after(1n,T.angle_read()),W.push(_,W.SetAt{12n,W.Long{i},ls},W.EmptyStack{},s),m) ==
     Bool.pick(W.Flow,P.inside(at(c,i)),E.run(move(c,i,ls),s),W.Trap{}) : W.Flow}
  {==}

# Keep the optimized loop label around the whole walk. The built-in
# budgeter replaces only the terminal br 0 with a checked fall-through
# to the next copy. A further step without a copy would trap.
def resume(n: Nat) -> W.Code:
  W.Loop{W.End{},W.unroll(n,T.angle_turn())}

def take(n: Nat) -> W.Code:
  J.emit(J.prefix(T.angle_step()),J.emit(J.prefix(T.angle_read()),resume(n)))

def bound(n: Nat) -> W.Code:
  J.emit(J.prefix(T.angle_bound()),take(n))

def turn(n: Nat) -> W.Code:
  J.emit(J.prefix(T.angle_valid()),bound(n))

def edge(+n: Nat) -> {turn(n) == W.unroll(1n+n,T.angle_turn()) : W.Code}:
  {==}

def stop(+c: P.Cursor,+h: E.Match,+a: E.Args,+i: Nat,+ls: W.Locals,+m: Nat,+v: Bool,
         ready: live(c,h,a,i,ls),same: {valid(c,i) == v : Bool},
         done: {Bool.pick(Bool,v,True{},past(c,i)) == True{} : Bool}) ->
  {P.run(turn(0n),E.run(ls,E.updated(c)),m) == W.Jump{1n,ls,E.updated(c)} : W.Flow}:
  match v:
    case True{}:
      (_,_,k) = ready
      +start = E.run(ls,E.updated(c))
      +hit : W.Flow = W.Jump{1n,ls,E.updated(c)}
      E.sequence(J.prefix(T.angle_valid()),bound(0n),start,hit,hit,m,
        %same : {P.run(T.angle_valid(),start,m) == Bool.pick(W.Flow,_,hit,start) : W.Flow}
        tested(c,i,ls,m,k),{==})
    case False{}:
      ((p,_,_,_,limit,_),pos,k) = ready
      +start = E.run(ls,E.updated(c))
      +hit : W.Flow = W.Jump{1n,ls,E.updated(c)}
      E.sequence(J.prefix(T.angle_valid()),bound(0n),start,start,hit,m,
        %same : {P.run(T.angle_valid(),start,m) == Bool.pick(W.Flow,_,hit,start) : W.Flow}
        tested(c,i,ls,m,k),
        E.sequence(J.prefix(T.angle_bound()),take(0n),start,hit,hit,m,
          %done : {P.run(T.angle_bound(),start,m) == Bool.pick(W.Flow,_,hit,start) : W.Flow}
          compared(c,a,i,ls,m,pos,p,limit),{==}))

def continued(+c: P.Cursor,+h: E.Match,+a: E.Args,+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+out: W.Flow,
              ready: live(c,h,a,i,ls),bad: {valid(c,i) == False{} : Bool},more: {past(c,i) == False{} : Bool},
              no: {P.outside(at(c,next(i))) == False{} : Bool},yes: {P.inside(at(c,next(i))) == True{} : Bool},
              later: {P.run(W.unroll(n,T.angle_turn()),E.run(move(c,next(i),ls),E.updated(c)),m) == out : W.Flow}) ->
  {P.run(turn(n),E.run(ls,E.updated(c)),m) == out : W.Flow}:
  ((+p,_,b,_,limit,length),+pos,k) = ready
  +s = E.updated(c)
  +start = E.run(ls,s)
  +hit : W.Flow = W.Jump{1n,ls,s}
  +advanced = E.run(W.SetAt{12n,W.Long{next(i)},ls},s)
  +seen = E.run(move(c,next(i),ls),s)
  E.sequence(J.prefix(T.angle_valid()),bound(n),start,start,out,m,
    %bad : {P.run(T.angle_valid(),start,m) == Bool.pick(W.Flow,_,hit,start) : W.Flow}
    tested(c,i,ls,m,k),
    E.sequence(J.prefix(T.angle_bound()),take(n),start,start,out,m,
      %more : {P.run(T.angle_bound(),start,m) == Bool.pick(W.Flow,_,hit,start) : W.Flow}
      compared(c,a,i,ls,m,pos,p,limit),
      E.sequence(J.prefix(T.angle_step()),J.emit(J.prefix(T.angle_read()),resume(n)),start,advanced,out,m,
        %no : {P.run(T.angle_step(),start,m) == Bool.pick(W.Flow,_,W.Trap{},advanced) : W.Flow}
        checked(c,a,i,ls,m,pos,p,length),
        E.sequence(J.prefix(T.angle_read()),resume(n),advanced,seen,out,m,
          %yes : {P.run(T.angle_read(),advanced,m) == Bool.pick(W.Flow,_,seen,W.Trap{}) : W.Flow}
          read(c,next(i),ls,m,b),later))))

def running(+c: P.Cursor,+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,
            step: {P.run(turn(n),E.run(ls,E.updated(c)),m) == W.Jump{1n,trail(n,c,i,ls),E.updated(c)} : W.Flow}) ->
  {P.run(W.unroll(1n+n,T.angle_turn()),E.run(ls,E.updated(c)),m) ==
   W.Jump{1n,trail(n,c,i,ls),E.updated(c)} : W.Flow}:
  %edge(n) : {P.run(_,E.run(ls,E.updated(c)),m) == W.Jump{1n,trail(n,c,i,ls),E.updated(c)} : W.Flow}
  step

def walk(+n: Nat,+c: P.Cursor,+h: E.Match,+a: E.Args,+i: Nat,+ls: W.Locals,+m: Nat,
         +ready: live(c,h,a,i,ls),ok: scan(n,c,i)) ->
  {P.run(W.unroll(1n+n,T.angle_turn()),E.run(ls,E.updated(c)),m) ==
   W.Jump{1n,trail(n,c,i,ls),E.updated(c)} : W.Flow}:
  match n:
    case 0n: running(c,i,ls,m,0n,stop(c,h,a,i,ls,m,valid(c,i),ready,{==},ok))
    case 1n+k:
      (bad,more,no,yes,rest) = ok
      running(c,i,ls,m,1n+k,continued(c,h,a,i,ls,m,1n+k,W.Jump{1n,trail(k,c,next(i),move(c,next(i),ls)),E.updated(c)},ready,
        bad,more,no,yes,walk(k,c,h,a,next(i),move(c,next(i),ls),m,moved(c,h,a,i,ls,ready),rest)))

# Publish just once after either exit, retaining the old position
# in local 7 for parse_next's return.
def published(+c: P.Cursor,+h: E.Match,i: Nat,ls: W.Locals) -> W.Locals:
  +t = E.original(c,h)
  W.SetAt{4n,P.pointer(t,32n),W.SetAt{10n,W.Long{i},W.SetAt{6n,P.pointer(t,8n),ls}}}

def state(+c: P.Cursor,+i: Nat) -> W.State:
  A.state(A.current(at(c,i),byte(c,i)))

def saved(+c: P.Cursor,+h: E.Match,+a: E.Args,+i: Nat,+ls: W.Locals,+m: Nat,ready: live(c,h,a,i,ls)) ->
  {P.run(T.angle_save(),E.run(ls,E.updated(c)),m) == E.run(published(c,h,i,ls),state(c,i)) : W.Flow}:
  ((_,+ptr,_,_,_,_),pos,k) = ready
  +t = E.original(c,h)
  +s = E.updated(c)
  +x : W.Locals = W.SetAt{6n,P.pointer(t,8n),ls}
  +y : W.Locals = W.SetAt{10n,W.Long{i},x}
  +intermediate = A.state(A.current(at(c,i),E.token(c)))
  +out = E.run(published(c,h,i,ls),state(c,i))
  %back(ls,4n,P.pointer(t,0n),ptr) :
    {P.run(C.after(1n,T.angle_save()),W.push(_,ls,W.EmptyStack{},s),m) == out : W.Flow}
  %back(ls,12n,W.Long{i},pos) :
    {P.run(C.after(9n,T.angle_save()),W.push(_,x,W.EmptyStack{},s),m) == out : W.Flow}
  %back(ls,4n,P.pointer(t,0n),ptr) :
    {P.run(C.after(16n,T.angle_save()),W.push(_,y,W.EmptyStack{},intermediate),m) == out : W.Flow}
  %back(ls,5n,W.Small{byte(c,i)},k) :
    {P.run(C.after(27n,T.angle_save()),W.push(_,published(c,h,i,ls),W.Push{P.pointer(t,32n),W.EmptyStack{}},intermediate),m) == out : W.Flow}
  {==}

def alias(+c: P.Cursor,+h: E.Match,a: E.Args) -> W.Locals:
  W.SetAt{4n,P.pointer(E.original(c,h),0n),E.result(c,h,a)}

def snapshot(+c: P.Cursor,h: E.Match,a: E.Args) -> W.Locals:
  W.SetAt{5n,W.Flag{False{}},W.SetAt{12n,W.Long{E.index(c)},
    W.SetAt{11n,P.table(E.at(c)),W.SetAt{10n,W.Long{P.limit(c)},alias(c,h,a)}}}}

def loaded(+c: P.Cursor,h: E.Match,a: E.Args) -> W.Locals:
  W.SetAt{11n,W.Long{S.rows(P.rows(c))},W.SetAt{6n,base(c),W.SetAt{5n,W.Small{E.token(c)},snapshot(c,h,a)}}}

def ready(+c: P.Cursor,+h: E.Match,+a: E.Args) -> live(c,h,a,E.index(c),loaded(c,h,a)):
  (({==},{==},{==},{==},{==},{==}),{==},{==})

def end(+c: P.Cursor,n: Nat) -> Nat:
  last(n,E.index(c))

def final(+c: P.Cursor,h: E.Match,a: E.Args,n: Nat) -> W.Locals:
  trail(n,c,E.index(c),loaded(c,h,a))

def result(+c: P.Cursor,+h: E.Match,a: E.Args,+n: Nat) -> W.Locals:
  published(c,h,end(c,n),final(c,h,a,n))

def started(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat) ->
  {P.run(T.angle_resnap(),E.run(alias(c,h,a),E.updated(c)),m) ==
   E.run(snapshot(c,h,a),E.updated(c)) : W.Flow}:
  {==}

def compared_index(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat) ->
  {P.run(T.angle_eof(),E.run(snapshot(c,h,a),E.updated(c)),m) ==
   Bool.pick(W.Flow,E.past(c),W.Jump{0n,snapshot(c,h,a),E.updated(c)},E.run(snapshot(c,h,a),E.updated(c))) : W.Flow}:
  {==}

def reloaded(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat) ->
  {P.run(T.angle_reload(),E.run(snapshot(c,h,a),E.updated(c)),m) ==
   P.bounded(E.at(c),E.run(loaded(c,h,a),E.updated(c))) : W.Flow}:
  {==}

def loop(n: Nat) -> W.Code:
  W.Block{W.Block{W.unroll(1n+n,T.angle_turn()),W.End{}},W.End{}}

def gate(n: Nat) -> W.Code:
  J.emit(J.prefix(T.angle_eof()),J.emit(J.prefix(T.angle_reload()),loop(n)))

def body(n: Nat) -> W.Code:
  J.emit(J.prefix(T.angle_resnap()),W.Block{gate(n),T.angle_save()})

def refresh(n: Nat) -> W.Code:
  J.emit(J.prefix(T.angle_alias()),W.Block{body(n),W.End{}})

def visited(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,+n: Nat,
            before: {E.past(c) == False{} : Bool},no: {P.outside(E.at(c)) == False{} : Bool},
            yes: {P.inside(E.at(c)) == True{} : Bool},ok: scan(n,c,E.index(c))) ->
  {P.run(gate(n),E.run(snapshot(c,h,a),E.updated(c)),m) == E.run(final(c,h,a,n),E.updated(c)) : W.Flow}:
  +s = E.updated(c)
  +start = E.run(snapshot(c,h,a),s)
  +ls = loaded(c,h,a)
  +seen = E.run(ls,s)
  +done = final(c,h,a,n)
  +out = E.run(done,s)
  +code = W.unroll(1n+n,T.angle_turn())
  E.sequence(J.prefix(T.angle_eof()),J.emit(J.prefix(T.angle_reload()),loop(n)),start,start,out,m,
    %before : {P.run(T.angle_eof(),start,m) == Bool.pick(W.Flow,_,W.Jump{0n,snapshot(c,h,a),s},start) : W.Flow}
    compared_index(c,h,a,m),
    E.sequence(J.prefix(T.angle_reload()),loop(n),start,seen,out,m,
      %yes : {P.run(T.angle_reload(),start,m) == Bool.pick(W.Flow,_,seen,W.Trap{}) : W.Flow}
      %no : {P.run(T.angle_reload(),start,m) == Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,P.inside(E.at(c)),seen,W.Trap{})) : W.Flow}
      reloaded(c,h,a,m),
      E.block(W.Block{code,W.End{}},W.End{},ls,s,W.Jump{0n,done,s},out,m,
        E.block(code,W.End{},ls,s,W.Jump{1n,done,s},W.Jump{0n,done,s},m,
          walk(n,c,h,a,E.index(c),ls,m,ready(c,h,a),ok),{==},{==}),{==},{==})))

def refreshed(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,+n: Nat,
              before: {E.past(c) == False{} : Bool},no: {P.outside(E.at(c)) == False{} : Bool},
              yes: {P.inside(E.at(c)) == True{} : Bool},ok: scan(n,c,E.index(c))) ->
  {P.run(refresh(n),E.run(E.result(c,h,a),E.updated(c)),m) ==
   E.run(result(c,h,a,n),state(c,end(c,n))) : W.Flow}:
  +s = E.updated(c)
  +start = alias(c,h,a)
  +ls = snapshot(c,h,a)
  +out = E.run(result(c,h,a,n),state(c,end(c,n)))
  E.sequence(J.prefix(T.angle_alias()),W.Block{body(n),W.End{}},E.run(E.result(c,h,a),s),E.run(start,s),out,m,{==},
    E.block(body(n),W.End{},start,s,out,out,m,
      E.sequence(J.prefix(T.angle_resnap()),W.Block{gate(n),T.angle_save()},E.run(start,s),E.run(ls,s),out,m,
        started(c,h,a,m),
        E.block(gate(n),T.angle_save(),ls,s,E.run(final(c,h,a,n),s),out,m,
          visited(c,h,a,m,n,before,no,yes,ok),{==},
          saved(c,h,a,end(c,n),final(c,h,a,n),m,kept(n,c,h,a,E.index(c),loaded(c,h,a),ready(c,h,a))))),{==},{==}))

# Reassemble the entire quotation, including the other refresh loop
# and the uncalled parse_error branch, with the same loop budget.
def invalid(n: Nat) -> W.Code:
  J.emit(J.prefix(T.angle_invalid()),refresh(n))

def update(n: Nat) -> W.Code:
  J.emit(J.prefix(T.angle_limit()),J.emit(J.prefix(E.load()),W.Block{invalid(n),T.angle_hit()}))

def fallback(n: Nat) -> W.Code:
  W.budgeted(T.angle_refresh(),1n+n,0n,[])

def consume(+n: Nat) -> W.Code:
  J.emit(J.prefix(T.angle_next()),W.Block{W.Block{update(n),fallback(n)},T.angle_return()})

def choice(n: Nat) -> W.Code:
  W.Block{T.angle_compare(),W.Block{consume(n),T.angle_yes()}}

def prefix(n: Nat) -> W.Code:
  J.emit(J.prefix(T.angle_bind()),W.Block{choice(n),T.angle_decision()})

def split(+n: Nat) ->
  {W.Block{W.Block{prefix(n),E.report()},W.End{}} == W.budgeted(T.angle_code(),1n+n,0n,[]) : W.Code}:
  {==}

def advanced(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,+n: Nat,ok: retry(c,n)) ->
  {P.run(update(n),E.run(E.locals(c,h,a),E.cleared(c,h)),m) ==
   W.Jump{1n,result(c,h,a,n),state(c,end(c,n))} : W.Flow}:
  (+before,+no,+yes,bad,more) = ok
  +start = E.run(E.locals(c,h,a),E.cleared(c,h))
  +ls = E.result(c,h,a)
  +s = E.updated(c)
  +seen = E.run(ls,s)
  +hit = E.run(result(c,h,a,n),state(c,end(c,n)))
  +out : W.Flow = W.Jump{1n,result(c,h,a,n),state(c,end(c,n))}
  +tail : W.Code = W.Block{invalid(n),T.angle_hit()}
  E.sequence(J.prefix(T.angle_limit()),J.emit(J.prefix(E.load()),tail),start,start,out,m,
    E.within(c,h,a,m,before),
    E.sequence(J.prefix(E.load()),tail,start,seen,out,m,E.stored(c,h,a,m,no,yes),
      E.block(invalid(n),T.angle_hit(),ls,s,hit,out,m,
        E.sequence(J.prefix(T.angle_invalid()),refresh(n),seen,seen,hit,m,
          %bad : {P.run(T.angle_invalid(),seen,m) == Bool.pick(W.Flow,_,W.Jump{0n,ls,s},seen) : W.Flow}
          E.tested_byte(c,h,a,m),refreshed(c,h,a,m,n,before,no,yes,more)),{==},{==})))

def original(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,+n: Nat,
             kept_last: live(c,h,a,end(c,n),final(c,h,a,n))) ->
  {P.run(T.angle_return(),E.run(result(c,h,a,n),state(c,end(c,n))),m) ==
   W.Jump{0n,W.SetAt{8n,W.Long{P.position(c)},result(c,h,a,n)},state(c,end(c,n))} : W.Flow}:
  ((_,_,_,old,_,_),_,_) = kept_last
  +ls = result(c,h,a,n)
  +s = state(c,end(c,n))
  %back(ls,7n,W.Long{P.position(c)},old) :
    {P.run(C.after(1n,T.angle_return()),W.push(_,ls,W.EmptyStack{},s),m) ==
     W.Jump{0n,W.SetAt{8n,W.Long{P.position(c)},ls},s} : W.Flow}
  {==}

def returned(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,+n: Nat,ok: retry(c,n)) ->
  {P.run(consume(n),E.run(E.tested(c,h,a),A.state(E.original(c,h))),m) ==
   W.Jump{0n,W.SetAt{8n,W.Long{P.position(c)},result(c,h,a,n)},state(c,end(c,n))} : W.Flow}:
  +start = E.run(E.tested(c,h,a),A.state(E.original(c,h)))
  +ls = E.locals(c,h,a)
  +s = E.cleared(c,h)
  +out = result(c,h,a,n)
  +st = state(c,end(c,n))
  +ret : W.Flow = W.Jump{0n,W.SetAt{8n,W.Long{P.position(c)},out},st}
  +hit : W.Flow = W.Jump{0n,out,st}
  +cases : W.Code = W.Block{update(n),fallback(n)}
  E.sequence(J.prefix(T.angle_next()),W.Block{cases,T.angle_return()},start,E.run(ls,s),ret,m,E.advanced(c,h,a,m),
    E.block(cases,T.angle_return(),ls,s,hit,ret,m,
      E.block(update(n),fallback(n),ls,s,W.Jump{1n,out,st},hit,m,
        advanced(c,h,a,m,n,ok),{==},{==}),{==},original(c,h,a,m,n,kept(n,c,h,a,E.index(c),loaded(c,h,a),ready(c,h,a)))))

def taken(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,+n: Nat,ok: retry(c,n)) ->
  {P.run(prefix(n),E.begin(c,h,a),m) == W.Jump{1n,E.success(c,result(c,h,a,n)),state(c,end(c,n))} : W.Flow}:
  +ls = E.bound(c,h,a)
  +s = A.state(E.original(c,h))
  +out = E.success(c,result(c,h,a,n))
  +st = state(c,end(c,n))
  +done : W.Flow = W.Jump{1n,out,st}
  +hit : W.Flow = W.Jump{0n,out,st}
  +matched = E.tested(c,h,a)
  E.sequence(J.prefix(T.angle_bind()),W.Block{choice(n),T.angle_decision()},E.begin(c,h,a),E.run(ls,s),done,m,
    E.opened(c,h,a,m),
    E.block(choice(n),T.angle_decision(),ls,s,hit,done,m,
      E.block(T.angle_compare(),W.Block{consume(n),T.angle_yes()},ls,s,W.Jump{0n,matched,s},hit,m,
        E.compared(c,h,a,m),{==},
        E.block(consume(n),T.angle_yes(),matched,s,W.Jump{0n,W.SetAt{8n,W.Long{P.position(c)},result(c,h,a,n)},st},
          hit,m,returned(c,h,a,m,n,ok),{==},{==})),{==},{==}))

def accepted(+c: P.Cursor,+h: E.Match,+a: E.Args,+m: Nat,+n: Nat,ok: retry(c,n)) ->
  E.matches(h) &
  {P.run(W.budgeted(T.angle_code(),1n+n,0n,[]),E.begin(c,h,a),m) ==
   E.run(E.success(c,result(c,h,a,n)),state(c,end(c,n))) : W.Flow}:
  +ls = A.inputs(E.original(c,h),E.program(a),E.image(a))
  +s = A.state(E.original(c,h))
  +out = E.success(c,result(c,h,a,n))
  +st = state(c,end(c,n))
  %split(n) : E.matches(h) & {P.run(_,E.begin(c,h,a),m) == E.run(out,st) : W.Flow}
  (E.source(h),
    E.block(W.Block{prefix(n),E.report()},W.End{},ls,s,W.Jump{0n,out,st},E.run(out,st),m,
      E.block(prefix(n),E.report(),ls,s,W.Jump{1n,out,st},W.Jump{0n,out,st},m,
        taken(c,h,a,m,n,ok),{==},{==}),{==},{==}))
