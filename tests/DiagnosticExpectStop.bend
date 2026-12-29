import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./DiagnosticParser.bend as P
import ./DiagnosticAngle.bend as A
import ./DiagnosticAccept.bend as E
import ./DiagnosticExpect.bend as X

# This guard is reached only on a mismatch. Preserve the nested
# diagnose call even though these paths never take it.
def tail() -> W.Code:
  J.emit(J.prefix(T.parser_forward()),W.Call{T.diagnose(),3n,T.code(),W.End{}})

def stop() -> W.Code:
  J.emit(J.prefix(T.parser_stop()),tail())

def fatal() -> W.Code:
  J.emit(J.prefix(T.parser_fatal()),stop())

def check() -> W.Code:
  J.emit(J.prefix(T.parser_tentative()),fatal())

def body() -> W.Code:
  J.emit(J.prefix(T.parser_mark()),W.Block{check(),T.parser_return()})

def split() ->
  {W.Block{body(),W.End{}} == T.parser() : W.Code}:
  {==}

# W.enter writes the last parameter first. Use that exact frame, and
# the editing state supplied by the actual caller.
def frame(c: P.Cursor,+d: P.Call) -> W.Locals:
  W.SetAt{0n,P.program(d),W.SetAt{1n,P.pointer(c,0n),W.SetAt{2n,P.message(d),W.BaseLocals{}}}}

def input(+c: P.Cursor,d: P.Call) -> W.Flow:
  E.run(frame(c,d),A.state(c))

def after(+c: P.Cursor,d: P.Call) -> W.Locals:
  W.SetAt{5n,W.Flag{True{}},W.SetAt{4n,P.pointer(c,73n),frame(c,d)}}

def read(+c: P.Cursor,d: P.Call) -> W.Locals:
  W.SetAt{4n,P.pointer(c,0n),after(c,d)}

def marked(+c: P.Cursor,+d: P.Call,+m: Nat) ->
  {P.run(T.parser_mark(),input(c,d),m) == E.run(after(c,d),P.written(c)) : W.Flow}:
  match d:
    case P.Report{p,x,q,text}: {==}

def tested(+c: P.Cursor,+d: P.Call,+m: Nat) ->
  {P.run(T.parser_tentative(),E.run(after(c,d),P.written(c)),m) ==
   Bool.pick(W.Flow,P.tentative(c),W.Jump{0n,after(c,d),P.written(c)},E.run(after(c,d),P.written(c))) : W.Flow}:
  {==}

def active(+c: P.Cursor,+d: P.Call,+m: Nat,no: {P.tentative(c) == False{} : Bool}) ->
  {P.run(T.parser_tentative(),E.run(after(c,d),P.written(c)),m) == E.run(after(c,d),P.written(c)) : W.Flow}:
  +s = P.written(c)
  +ls = after(c,d)
  +f = E.run(ls,s)
  %no : {P.run(T.parser_tentative(),f,m) == Bool.pick(W.Flow,_,W.Jump{0n,ls,s},f) : W.Flow}
  tested(c,d,m)

def checked(+c: P.Cursor,+d: P.Call,+m: Nat) ->
  {P.run(T.parser_fatal(),E.run(after(c,d),P.written(c)),m) == P.answer(c,read(c,d)) : W.Flow}:
  match c:
    case P.At{a,base,i,n,xs,t,f,rest}: {==}

def seen(+c: P.Cursor,d: P.Call) -> W.Locals:
  P.loaded(c,read(c,d))

def flags(+c: P.Cursor,+d: P.Call,b: Bool) -> W.Locals:
  W.SetAt{3n,W.Flag{b},P.loaded(c,seen(c,d))}

def pending(+c: P.Cursor,+d: P.Call,eof: Bool) -> W.Flow:
  Bool.pick(W.Flow,eof,P.bounded(c,E.run(flags(c,d,P.bit(c)),P.written(c))),P.out(c,seen(c,d),False{}))

def entered(+c: P.Cursor,+d: P.Call,+m: Nat,prior: {P.numbered(c) == True{} : Bool}) ->
  {P.run(T.parser_fatal(),E.run(after(c,d),P.written(c)),m) ==
   P.bounded(c,pending(c,d,P.kind(c))) : W.Flow}:
  %prior : {P.run(T.parser_fatal(),E.run(after(c,d),P.written(c)),m) == P.cases(c,read(c,d),_) : W.Flow}
  checked(c,d,m)

def quiet(+c: P.Cursor) -> Data:
  +Sigma<{P.tentative(c) == False{} : Bool}, _ =>
    +Sigma<{P.numbered(c) == True{} : Bool}, _ =>
      +Sigma<{P.inside(c) == True{} : Bool}, _ =>
        +Sigma<{P.kind(c) == True{} : Bool}, _ => {P.bit(c) == True{} : Bool}>>>>

def short(+c: P.Cursor) -> Data:
  +Sigma<{P.tentative(c) == False{} : Bool}, _ =>
    +Sigma<{P.numbered(c) == True{} : Bool}, _ => {P.inside(c) == False{} : Bool}>>

# Check the unsigned bounds for both reads. The second row read is
# taken only when the first byte was T_EOF.
def valid(+c: P.Cursor,+d: P.Call,+m: Nat,prior: {P.numbered(c) == True{} : Bool},
          +ok: {P.inside(c) == True{} : Bool},eof: {P.kind(c) == True{} : Bool},bit: {P.bit(c) == True{} : Bool}) ->
  {P.run(T.parser_fatal(),E.run(after(c,d),P.written(c)),m) == E.run(flags(c,d,True{}),P.written(c)) : W.Flow}:
  +at = E.run(after(c,d),P.written(c))
  +seen = pending(c,d,P.kind(c))
  +end = E.run(flags(c,d,P.bit(c)),P.written(c))
  %bit : {P.run(T.parser_fatal(),at,m) == E.run(flags(c,d,_),P.written(c)) : W.Flow}
  %P.safe(c,end,ok) : {P.run(T.parser_fatal(),at,m) == _ : W.Flow}
  %eof : {P.run(T.parser_fatal(),at,m) == pending(c,d,_) : W.Flow}
  %P.safe(c,seen,ok) : {P.run(T.parser_fatal(),at,m) == _ : W.Flow}
  entered(c,d,m,prior)

def missing(+c: P.Cursor,+d: P.Call,+m: Nat,prior: {P.numbered(c) == True{} : Bool},bad: {P.inside(c) == False{} : Bool}) ->
  {P.run(T.parser_fatal(),E.run(after(c,d),P.written(c)),m) == W.Trap{} : W.Flow}:
  +at = E.run(after(c,d),P.written(c))
  +f = pending(c,d,P.kind(c))
  %P.trapped(P.outside(c),f) : {P.run(T.parser_fatal(),at,m) == _ : W.Flow}
  %bad : {P.run(T.parser_fatal(),at,m) ==
    Bool.pick(W.Flow,P.outside(c),W.Trap{},Bool.pick(W.Flow,_,f,W.Trap{})) : W.Flow}
  entered(c,d,m,prior)

# Compose only with stops at this branch. The supplied proof shows
# the whole test and forwarding suffix jump out or trap.
def done(+c: P.Cursor,+d: P.Call,+m: Nat,+g: W.Flow,+out: W.Flow,
         no: {P.tentative(c) == False{} : Bool},
         leave: {P.run(fatal(),E.run(after(c,d),P.written(c)),m) == g : W.Flow},
         clean: {F.path(W.leave(g)) == W.leave(g) : W.Flow},
         exit: {P.run(T.parser_return(),W.leave(g),m) == out : W.Flow},
         left: {F.path(W.leave(out)) == W.leave(out) : W.Flow},
         end: {P.run(W.End{},W.leave(out),m) == W.leave(out) : W.Flow}) ->
  {P.run(T.parser(),input(c,d),m) == W.leave(out) : W.Flow}:
  +ls = after(c,d)
  +s = P.written(c)
  +dirty = E.run(ls,s)
  %split() : {P.run(_,input(c,d),m) == W.leave(out) : W.Flow}
  E.block(body(),W.End{},frame(c,d),A.state(c),out,W.leave(out),m,
    E.sequence(J.prefix(T.parser_mark()),W.Block{check(),T.parser_return()},input(c,d),dirty,out,m,marked(c,d,m),
      E.block(check(),T.parser_return(),ls,s,g,out,m,
        E.sequence(J.prefix(T.parser_tentative()),fatal(),dirty,dirty,g,m,
          active(c,d,m,no),leave),clean,exit)),left,end)

def skipped(+c: P.Cursor,+d: P.Call,+m: Nat) ->
  {P.run(stop(),E.run(flags(c,d,True{}),P.written(c)),m) ==
   W.Jump{0n,flags(c,d,True{}),P.written(c)} : W.Flow}:
  {==}

def exit(+ls: W.Locals,+s: W.State,+m: Nat) ->
  {P.run(T.parser_return(),E.run(ls,s),m) == W.Jump{0n,ls,s} : W.Flow}:
  {==}

def suppressed(+c: P.Cursor,+d: P.Call,+m: Nat,ok: quiet(c)) ->
  {P.run(T.parser(),input(c,d),m) == E.run(flags(c,d,True{}),P.written(c)) : W.Flow}:
  (no,prior,inside,eof,bit) = ok
  +ls = flags(c,d,True{})
  +s = P.written(c)
  +out : W.Flow = W.Jump{0n,ls,s}
  done(c,d,m,out,out,no,
    E.sequence(J.prefix(T.parser_fatal()),stop(),E.run(after(c,d),s),E.run(ls,s),out,m,
      valid(c,d,m,prior,inside,eof,bit),skipped(c,d,m)),{==},exit(ls,s,m),{==},{==})

def failed(+c: P.Cursor,+d: P.Call,+m: Nat,ok: short(c)) ->
  {P.run(T.parser(),input(c,d),m) == W.Trap{} : W.Flow}:
  (no,prior,bad) = ok
  done(c,d,m,W.Trap{},W.Trap{},no,
    E.sequence(J.prefix(T.parser_fatal()),stop(),E.run(after(c,d),P.written(c)),W.Trap{},W.Trap{},m,
      missing(c,d,m,prior,bad),{==}),{==},{==},{==},{==})

def resumed(+f: W.Flow,+ls: W.Locals) ->
  {F.path(W.resume(f,ls)) == F.path(W.resume(F.path(f),ls)) : W.Flow}:
  match f:
    case W.Fork{True{},yes,no}: resumed(yes,ls)
    case W.Fork{False{},yes,no}: resumed(no,ls)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}

def called(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,+g: W.Flow,
           ok: {P.run(T.parser(),input(X.cursor(c,t),d),m) == g : W.Flow}) ->
  {P.run(X.report(),X.handoff(c,t,d),m) == F.path(W.resume(g,X.locals(c,t,d))) : W.Flow}:
  %ok : {P.run(X.report(),X.handoff(c,t,d),m) == F.path(W.resume(_,X.locals(c,t,d))) : W.Flow}
  resumed(W.exec(T.parser(),input(X.cursor(c,t),d),m),X.locals(c,t,d))

def finished(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,+g: W.Flow,+jump: W.Flow,+out: W.Flow,
             no: X.differs(t),ok: {P.run(X.report(),X.handoff(c,t,d),m) == g : W.Flow},
             clean: {F.path(W.leave(g)) == W.leave(g) : W.Flow},
             exit: {P.run(T.expect_return(),W.leave(g),m) == jump : W.Flow},
             left: {F.path(W.leave(jump)) == W.leave(jump) : W.Flow},
             end: {P.run(T.expect_result(),W.leave(jump),m) == out : W.Flow}) ->
  {P.run(T.expect_code(),P.begin(X.inputs(c,t,d)),m) == out : W.Flow}:
  +ls = X.inputs(c,t,d)
  +s = A.state(X.cursor(c,t))
  +snap = X.snapshot(c,t,d)
  %X.split() : {P.run(_,P.begin(ls),m) == out : W.Flow}
  %Equal.sym(W.Flow,P.begin(ls),E.run(ls,s),X.begun(c,t,d)) :
    {P.run(W.Block{X.body(),T.expect_result()},_,m) == out : W.Flow}
  E.block(X.body(),T.expect_result(),ls,s,jump,out,m,
    E.sequence(J.prefix(T.expect_save()),W.Block{X.check(),T.expect_return()},E.run(ls,s),
      E.run(snap,s),jump,m,X.saved(c,t,d,m),
      E.block(X.check(),T.expect_return(),snap,s,g,jump,m,
        E.sequence(J.prefix(X.before()),X.report(),E.run(snap,s),X.handoff(c,t,d),g,m,
          X.ready(c,t,d,m,no),ok),clean,exit)),left,end)

def returned(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,no: X.differs(t),ok: quiet(X.cursor(c,t))) ->
  {P.run(T.expect_code(),P.begin(X.inputs(c,t,d)),m) ==
   X.result(c,t,d,P.written(X.cursor(c,t))) : W.Flow}:
  +x = X.cursor(c,t)
  +s = P.written(x)
  +ls = X.locals(c,t,d)
  +jump : W.Flow = W.Jump{0n,W.SetAt{4n,W.Long{P.position(c)},ls},s}
  finished(c,t,d,m,E.run(ls,s),jump,X.result(c,t,d,s),no,
    called(c,t,d,m,E.run(flags(x,d,True{}),s),suppressed(x,d,m,ok)),{==},{==},{==},{==})

def trapped(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,no: X.differs(t),ok: short(X.cursor(c,t))) ->
  {P.run(T.expect_code(),P.begin(X.inputs(c,t,d)),m) == W.Trap{} : W.Flow}:
  finished(c,t,d,m,W.Trap{},W.Trap{},W.Trap{},no,
    called(c,t,d,m,W.Trap{},failed(X.cursor(c,t),d,m,ok)),{==},{==},{==},{==})

# Connect the complete executions to the outcomes obtained from the
# reporting proof. A normal stop agrees with its resumed caller, while
# a failed physical read has no return value.
def permitted(+c: P.Cursor,no: {P.tentative(c) == False{} : Bool},prior: {P.numbered(c) == True{} : Bool},
              inside: {P.inside(c) == True{} : Bool}) -> P.permitted(c):
  %Equal.sym(Bool,P.tentative(c),False{},no) :
    {Bool.or(_,Bool.or(Bool.not(P.numbered(c)),P.inside(c))) == True{} : Bool}
  %Equal.sym(Bool,P.numbered(c),True{},prior) :
    {Bool.or(Bool.not(_),P.inside(c)) == True{} : Bool}
  inside

def silent(+c: P.Cursor,no: {P.tentative(c) == False{} : Bool},prior: {P.numbered(c) == True{} : Bool},
           eof: {P.kind(c) == True{} : Bool},bit: {P.bit(c) == True{} : Bool},ok: P.permitted(c)) ->
  {P.report(c) == S.bit(False{}) : S.Value}:
  %bit : {P.report(c) == S.bit(Bool.not(_)) : S.Value}
  %eof : {P.report(c) == S.bit(Bool.not(Bool.and(_,P.bit(c)))) : S.Value}
  %prior : {P.report(c) == S.bit(Bool.not(Bool.and(Bool.and(_,P.kind(c)),P.bit(c)))) : S.Value}
  %no : {P.report(c) == S.bit(Bool.not(Bool.or(_,P.fatal(c)))) : S.Value}
  P.source_decision(c,ok)

def linked(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,+no: X.differs(t),ok: quiet(X.cursor(c,t))) ->
  {P.run(T.expect_code(),P.begin(X.inputs(c,t,d)),m) ==
   X.resume(X.prefix(c,t,d,m),X.outcome(c,t,d,m),m) : W.Flow}:
  (+req,+prior,+inside,+eof,+bit) = ok
  +x = X.cursor(c,t)
  +out = X.result(c,t,d,P.written(x))
  +after = X.resume(X.prefix(c,t,d,m),X.outcome(c,t,d,m),m)
  +valid = permitted(x,req,prior,inside)
  Equal.trans(W.Flow,P.run(T.expect_code(),P.begin(X.inputs(c,t,d)),m),out,after,
    returned(c,t,d,m,no,(req,prior,inside,eof,bit)),
    Equal.sym(W.Flow,after,out,X.suppressed(c,t,d,m,no,valid,silent(x,req,prior,eof,bit,valid))))

def denied(+c: P.Cursor,+t: X.Test,+d: P.Call,+m: Nat,+no: X.differs(t),ok: short(X.cursor(c,t))) ->
  {P.run(T.expect_code(),P.begin(X.inputs(c,t,d)),m) == W.Trap{} : W.Flow} &
  {X.outcome(c,t,d,m) == P.Invalid{} : P.Outcome}:
  (+req,+prior,+bad) = ok
  (trapped(c,t,d,m,no,(req,prior,bad)),X.trapped(c,t,d,m,no,req,prior,bad))
