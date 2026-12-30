import Base
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./DiagnosticFailure.bend as A
import ./DiagnosticAccept.bend as E
import ./DiagnosticThread.bend as H
import ./DiagnosticThreadExit.bend as X
import ./DiagnosticSlotOwner.bend as O
import ./Target.bend as T

def checker(z: O.Input) -> W.Slot:
  W.Record{O.checker(z),0n,W.Cell{1448n,W.Flag{True{}},W.Cell{1450n,W.Flag{False{}},W.Unknown{}}}}

def inputs(+z: O.Input) -> W.Locals:
  W.SetAt{4n,W.Flag{False{}},W.SetAt{3n,W.Long{O.expected(z)},W.SetAt{2n,W.Long{O.node(z)},
    W.SetAt{1n,checker(z),W.SetAt{0n,O.program(z),O.base(z)}}}}}

def start(z: O.Input) -> W.Locals:
  W.SetAt{6n,W.Flag{False{}},inputs(z)}

def entry(+z: O.Input,k: Nat) -> W.Locals:
  +ys = O.types(z)
  W.SetAt{7n,O.row(z,k),W.SetAt{10n,O.data(ys),W.SetAt{7n,H.header(ys,O.data(ys)),start(z)}}}

def ready(z: O.Input) -> W.Locals:
  entry(z,5n)

def fetch(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.slot_read()),W.Block{T.slot_aggregate(),tail})

def code(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.slot_start()),W.Block{T.slot_sign(),fetch(tail)})

def read(+z: O.Input,+m: Nat) ->
  {A.run(T.slot_read(),A.begin(start(z)),m) ==
   H.bounded(O.rows(z),O.expected(z),A.begin(entry(z,O.kind(z)))) : W.Flow}:
  match z:
    case O.Slot{c,t,H.Table{h,d,xs},i,u,a,q}: {==}

def sign(+z: O.Input,+m: Nat) ->
  {A.run(T.slot_sign(),A.begin(start(z)),m) ==
   Bool.pick(W.Flow,H.negative(O.node(z)),H.jump(start(z),1n),
     Bool.pick(W.Flow,H.present(O.expected(z)),H.jump(start(z),0n),H.jump(start(z),1n))) : W.Flow}:
  {==}

def decision(+z: O.Input,+m: Nat,nonnegative: {H.negative(O.node(z)) == False{} : Bool}) ->
  {A.run(T.slot_sign(),A.begin(start(z)),m) ==
   Bool.pick(W.Flow,H.present(O.expected(z)),H.jump(start(z),0n),H.jump(start(z),1n)) : W.Flow}:
  +ls = start(z)
  %nonnegative : {A.run(T.slot_sign(),A.begin(ls),m) ==
    Bool.pick(W.Flow,_,H.jump(ls,1n),Bool.pick(W.Flow,H.present(O.expected(z)),H.jump(ls,0n),H.jump(ls,1n))) : W.Flow}
  sign(z,m)

def enter(+z: O.Input,+m: Nat,nonnegative: {H.negative(O.node(z)) == False{} : Bool},
          low: {H.present(O.expected(z)) == True{} : Bool}) ->
  {A.run(T.slot_sign(),A.begin(start(z)),m) == H.jump(start(z),0n) : W.Flow}:
  +ls = start(z)
  %low : {A.run(T.slot_sign(),A.begin(ls),m) == Bool.pick(W.Flow,_,H.jump(ls,0n),H.jump(ls,1n)) : W.Flow}
  decision(z,m,nonnegative)

def opened(+z: O.Input,+tail: W.Code,+m: Nat,+out: W.Flow,
           sign_ok: {A.run(T.slot_sign(),A.begin(start(z)),m) == H.jump(start(z),0n) : W.Flow},
           next: {A.run(fetch(tail),A.begin(start(z)),m) == out : W.Flow}) ->
  {A.run(code(tail),A.begin(inputs(z)),m) == out : W.Flow}:
  +ls = start(z)
  E.sequence(J.prefix(T.slot_start()),W.Block{T.slot_sign(),fetch(tail)},A.begin(inputs(z)),A.begin(ls),out,m,{==},
    E.block(T.slot_sign(),fetch(tail),ls,W.Plain{W.Saved{}},H.jump(ls,0n),out,m,sign_ok,{==},next))

def skip(+z: O.Input,+m: Nat) ->
  {A.run(T.slot_aggregate(),A.begin(ready(z)),m) == H.jump(ready(z),0n) : W.Flow}:
  {==}

def passed(+z: O.Input,+tail: W.Code,+m: Nat,+out: W.Flow,
            nonnegative: {H.negative(O.node(z)) == False{} : Bool},good: O.valid(z),
            next: {A.run(tail,A.begin(ready(z)),m) == out : W.Flow}) ->
  {A.run(code(tail),A.begin(inputs(z)),m) == out : W.Flow}:
  (low,inside,k) = good
  +ls = start(z)
  +a = ready(z)
  +raw = A.begin(entry(z,O.kind(z)))
  typed : {A.run(T.slot_read(),A.begin(ls),m) == A.begin(a) : W.Flow} =
    %k : {A.run(T.slot_read(),A.begin(ls),m) == A.begin(entry(z,_)) : W.Flow}
    Equal.trans(W.Flow,A.run(T.slot_read(),A.begin(ls),m),H.bounded(O.rows(z),O.expected(z),raw),raw,
      read(z,m),H.safe(O.rows(z),O.expected(z),raw,inside))
  opened(z,tail,m,out,enter(z,m,nonnegative,low),
    E.sequence(J.prefix(T.slot_read()),W.Block{T.slot_aggregate(),tail},A.begin(ls),A.begin(a),out,m,typed,
      E.block(T.slot_aggregate(),tail,a,W.Plain{W.Saved{}},H.jump(a,0n),out,m,skip(z,m),{==},next)))

def absent(+z: O.Input,+tail: W.Code,+m: Nat,nonnegative: {H.negative(O.node(z)) == False{} : Bool},
           low: {H.present(O.expected(z)) == True{} : Bool},
           bad: {H.inside(O.rows(z),O.expected(z)) == False{} : Bool}) ->
  {A.run(code(tail),A.begin(inputs(z)),m) == W.Trap{} : W.Flow}:
  +ls = start(z)
  +raw = A.begin(entry(z,O.kind(z)))
  trap : {A.run(T.slot_read(),A.begin(ls),m) == W.Trap{} : W.Flow} =
    Equal.trans(W.Flow,A.run(T.slot_read(),A.begin(ls),m),H.bounded(O.rows(z),O.expected(z),raw),W.Trap{},
      read(z,m),X.short(O.rows(z),O.expected(z),raw,bad))
  opened(z,tail,m,W.Trap{},enter(z,m,nonnegative,low),
    E.sequence(J.prefix(T.slot_read()),W.Block{T.slot_aggregate(),tail},A.begin(ls),W.Trap{},W.Trap{},m,trap,{==}))

def skipped(+z: O.Input,+tail: W.Code,+m: Nat,
            early: {A.run(T.slot_sign(),A.begin(start(z)),m) == H.jump(start(z),1n) : W.Flow}) ->
  {A.run(code(tail),A.begin(inputs(z)),m) == H.jump(start(z),0n) : W.Flow}:
  +ls = start(z)
  +out = H.jump(ls,0n)
  E.sequence(J.prefix(T.slot_start()),W.Block{T.slot_sign(),fetch(tail)},A.begin(inputs(z)),A.begin(ls),out,m,{==},
    E.block(T.slot_sign(),fetch(tail),ls,W.Plain{W.Saved{}},H.jump(ls,1n),out,m,early,{==},{==}))
