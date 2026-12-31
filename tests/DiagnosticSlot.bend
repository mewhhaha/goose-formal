import Base
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as F
import ./DiagnosticFailure.bend as A
import ./DiagnosticExpectStop.bend as M
import ./DiagnosticAccept.bend as E
import ./DiagnosticThread.bend as H
import ./DiagnosticReferenceCache.bend as Q
import ./DiagnosticReferenceAddress.bend as P
import ./DiagnosticSlotOwner.bend as O
import ./DiagnosticSlotEntry.bend as R
import ./DiagnosticSlotSize.bend as S
import ./Target.bend as T
import ./CallerTarget.bend as C

def sends(+z: O.Input) -> Data:
  +i = O.node(z)
  +t = O.tables(z)
  +Sigma<{H.negative(i) == False{} : Bool}, _ =>
    +Sigma<O.valid(z), _ =>
      +Sigma<S.wide(t,O.expected(z)), _ =>
        +Sigma<P.index(t,i), _ => S.wide(t,S.actual(z))>>>>

def address(tail: W.Code) -> W.Code:
  S.one(T.slot_address(),tail)

def kind(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.slot_kind()),tail)

def first(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.slot_reachable()),S.one(S.expected(),kind(tail)))

def last(tail: W.Code) -> W.Code:
  J.emit(J.prefix(T.slot_returning()),tail)

def more(tail: W.Code) -> W.Code:
  S.one(S.loaded(),last(tail))

def tests(tail: W.Code) -> W.Code:
  first(address(more(tail)))

def root(tail: W.Code) -> W.Code:
  W.Call{W.Groups{17n,1n},2n,T.callee145(),tail}

def owner() -> W.Code:
  J.emit(J.prefix(T.slot_owner()),root(T.slot_alternative()))

def report(tail: W.Code) -> W.Code:
  W.Block{owner(),J.emit(J.prefix(T.slot_args()),tail)}

def invoke() -> W.Code:
  W.Call{T.diagnose(),3n,C.code(),W.End{}}

def later() -> W.Code:
  W.Block{tests(W.Block{report(invoke()),W.End{}}),T.slot_later()}

def split() ->
  {W.Block{R.code(later()),W.End{}} == T.slot_code() : W.Code}:
  {==}

def args(+z: O.Input) -> W.Flow:
  W.Run{S.final(z),W.Push{W.Long{O.expected(z)},W.Push{O.program(z),W.EmptyStack{}}},W.Plain{W.Saved{}}}

def finish(+z: O.Input) -> W.Locals:
  +ns = Q.nodes(O.tables(z))
  W.SetAt{8n,Q.tree(ns),W.SetAt{5n,H.header(ns,Q.tree(ns)),S.final(z)}}

def stack(+z: O.Input) -> W.Stack:
  +token = P.position(O.tables(z),O.node(z))
  W.Push{W.Packed{O.image(z),71n,T.slot_text()},W.Push{W.Long{token},W.Push{O.program(z),W.EmptyStack{}}}}

def handoff(+z: O.Input) -> W.Flow:
  W.Run{finish(z),stack(z),W.Plain{W.Saved{}}}

def expected(+z: O.Input,+m: Nat,go: S.wide(O.tables(z),O.expected(z))) ->
  {A.run(first(W.End{}),A.begin(R.ready(z)),m) == S.yes(S.initial(z)) : W.Flow}:
  +ls = R.ready(z)
  +g = S.yes(S.initial(z))
  E.sequence(J.prefix(T.slot_reachable()),S.one(S.expected(),T.slot_kind()),A.begin(ls),S.yes(ls),g,m,{==},
    E.sequence(J.prefix(S.one(S.expected(),W.End{})),T.slot_kind(),S.yes(ls),g,g,m,
      S.selected(S.expected(),ls,S.initial(z),m,S.tested(z,m,go)),S.nonref(z,m)))

def resumed(+z: O.Input,+m: Nat,go: O.valid(z)) ->
  {A.run(root(W.End{}),args(z),m) == Q.returned(S.final(z),W.Flag{False{}}) : W.Flow}:
  +ls = S.final(z)
  %O.answered(z,m,go) :
    {A.run(root(W.End{}),args(z),m) == F.path(W.resume(_,ls)) : W.Flow}
  M.resumed(W.exec(T.callee145(),A.begin(O.inputs(z)),m),ls)

def alternative(+z: O.Input,+m: Nat,go: O.valid(z)) ->
  {A.run(owner(),A.begin(S.final(z)),m) == H.jump(S.final(z),0n) : W.Flow}:
  +ls = S.final(z)
  +f = H.jump(ls,0n)
  E.sequence(J.prefix(T.slot_owner()),root(T.slot_alternative()),A.begin(ls),args(z),f,m,{==},
    E.sequence(J.prefix(root(W.End{})),T.slot_alternative(),args(z),Q.returned(ls,W.Flag{False{}}),f,m,resumed(z,m,go),{==}))

def supplied(+z: O.Input,+m: Nat) ->
  {A.run(T.slot_args(),A.begin(S.final(z)),m) ==
   H.bounded(P.xs(O.tables(z)),O.node(z),handoff(z)) : W.Flow}:
  match z:
    case O.Slot{c,Q.At{H.Table{h,d,xs},cache},ys,i,u,a,q}: {==}

def called(+z: O.Input,+m: Nat,go: O.valid(z),inside: {H.inside(P.xs(O.tables(z)),O.node(z)) == True{} : Bool}) ->
  {A.run(report(W.End{}),A.begin(S.final(z)),m) == handoff(z) : W.Flow}:
  +ls = S.final(z)
  +f = handoff(z)
  +xs = P.xs(O.tables(z))
  +i = O.node(z)
  E.block(owner(),T.slot_args(),ls,W.Plain{W.Saved{}},H.jump(ls,0n),f,m,alternative(z,m,go),{==},
    Equal.trans(W.Flow,A.run(T.slot_args(),A.begin(ls),m),H.bounded(xs,i,f),f,supplied(z,m),H.safe(xs,i,f,inside)))

def tested(+z: O.Input,+m: Nat,+go: sends(z)) ->
  {A.run(tests(W.End{}),A.begin(R.ready(z)),m) == A.begin(S.final(z)) : W.Flow}:
  (_,_,wide,+index,hit) = go
  (_,inside,_) = index
  +start = S.initial(z)
  +end = S.final(z)
  +a = S.yes(start)
  +b = S.yes(end)
  +out = A.begin(end)
  E.sequence(J.prefix(first(W.End{})),address(more(W.End{})),A.begin(R.ready(z)),a,out,m,expected(z,m,wide),
    E.sequence(J.prefix(address(W.End{})),more(W.End{}),a,a,out,m,
      S.selected(T.slot_address(),start,start,m,S.addressed(z,m,index)),
      E.sequence(J.prefix(S.one(S.loaded(),W.End{})),T.slot_returning(),a,b,out,m,
        S.selected(S.loaded(),start,end,m,S.classified(z,m,inside,hit)),{==})))

# Cut after the final static push in the selected non-owner arm. The
# enclosing branch, its unselected arms and the tail are fixed by split.
def cut() -> W.Code:
  R.code(tests(report(W.End{})))

def passed(+z: O.Input,m: Nat) -> W.Flow:
  A.run(cut(),A.begin(R.inputs(z)),m)

def chosen(+z: O.Input,+m: Nat,+go: sends(z)) ->
  {passed(z,m) == handoff(z) : W.Flow}:
  (nonnegative,+valid,_,index,_) = go
  (_,inside,_) = index
  +f = handoff(z)
  R.passed(z,tests(report(W.End{})),m,f,nonnegative,valid,
    E.sequence(J.prefix(tests(W.End{})),report(W.End{}),A.begin(R.ready(z)),A.begin(S.final(z)),f,m,
      tested(z,m,go),called(z,m,valid,inside)))

def early(+z: O.Input,+m: Nat,stop: {A.run(T.slot_sign(),A.begin(R.start(z)),m) == H.jump(R.start(z),1n) : W.Flow}) ->
  {A.run(T.slot_code(),A.begin(R.inputs(z)),m) == A.begin(R.start(z)) : W.Flow}:
  +f = A.begin(R.inputs(z))
  +out = A.begin(R.start(z))
  %split() : {A.run(_,f,m) == out : W.Flow}
  E.block(R.code(later()),W.End{},R.inputs(z),W.Plain{W.Saved{}},H.jump(R.start(z),0n),out,m,
    R.skipped(z,later(),m,stop),{==},{==})

def negative(+z: O.Input,+m: Nat,low: {H.negative(O.node(z)) == True{} : Bool}) ->
  {A.run(T.slot_code(),A.begin(R.inputs(z)),m) == A.begin(R.start(z)) : W.Flow}:
  +ls = R.start(z)
  early(z,m,
    %low : {A.run(T.slot_sign(),A.begin(ls),m) ==
      Bool.pick(W.Flow,_,H.jump(ls,1n),Bool.pick(W.Flow,H.present(O.expected(z)),H.jump(ls,0n),H.jump(ls,1n))) : W.Flow}
    R.sign(z,m))

def missing(+z: O.Input,+m: Nat,nonnegative: {H.negative(O.node(z)) == False{} : Bool},
            absent: {H.present(O.expected(z)) == False{} : Bool}) ->
  {A.run(T.slot_code(),A.begin(R.inputs(z)),m) == A.begin(R.start(z)) : W.Flow}:
  +ls = R.start(z)
  early(z,m,
    %absent : {A.run(T.slot_sign(),A.begin(ls),m) ==
      Bool.pick(W.Flow,_,H.jump(ls,0n),H.jump(ls,1n)) : W.Flow}
    R.decision(z,m,nonnegative))

def trapped(+z: O.Input,+m: Nat,nonnegative: {H.negative(O.node(z)) == False{} : Bool},
            low: {H.present(O.expected(z)) == True{} : Bool},
            bad: {H.inside(O.rows(z),O.expected(z)) == False{} : Bool}) ->
  {A.run(T.slot_code(),A.begin(R.inputs(z)),m) == W.Trap{} : W.Flow}:
  %split() : {A.run(_,A.begin(R.inputs(z)),m) == W.Trap{} : W.Flow}
  E.block(R.code(later()),W.End{},R.inputs(z),W.Plain{W.Saved{}},W.Trap{},W.Trap{},m,
    R.absent(z,later(),m,nonnegative,low,bad),{==},{==})

# Once the expected type passes both predicates, an absent value row
# traps in the called address test, before the second size query.
def bad_address(+z: O.Input,+m: Nat,low: {H.present(O.node(z)) == True{} : Bool},
                bad: {H.inside(P.xs(O.tables(z)),O.node(z)) == False{} : Bool}) ->
  {A.run(address(W.End{}),S.yes(S.initial(z)),m) == W.Trap{} : W.Flow}:
  +ls = S.initial(z)
  +c = O.with_types(z)
  +t = O.tables(z)
  +i = O.node(z)
  +g = O.base(z)
  failed : {A.run(T.slot_address(),A.begin(ls),m) == W.Trap{} : W.Flow} =
    %P.absent(c,t,i,g,m,low,bad) :
      {A.run(T.slot_address(),A.begin(ls),m) == F.path(W.resume(_,ls)) : W.Flow}
    M.resumed(W.exec(T.callee547(),A.begin(P.inputs(c,t,i,g)),m),ls)
  F.leave(W.exec(T.slot_address(),A.begin(ls),m),W.Trap{},failed)

def missing_node(+z: O.Input,+m: Nat,nonnegative: {H.negative(O.node(z)) == False{} : Bool},
                 valid: O.valid(z),wide: S.wide(O.tables(z),O.expected(z)),
                 low: {H.present(O.node(z)) == True{} : Bool},
                 bad: {H.inside(P.xs(O.tables(z)),O.node(z)) == False{} : Bool}) ->
  {A.run(T.slot_code(),A.begin(R.inputs(z)),m) == W.Trap{} : W.Flow}:
  +s : W.State = W.Plain{W.Saved{}}
  +tail : W.Code = W.Block{report(invoke()),W.End{}}
  +a = S.yes(S.initial(z))
  trap : {A.run(tests(tail),A.begin(R.ready(z)),m) == W.Trap{} : W.Flow} =
    E.sequence(J.prefix(first(W.End{})),address(more(tail)),A.begin(R.ready(z)),a,W.Trap{},m,
      expected(z,m,wide),
      E.sequence(J.prefix(address(W.End{})),more(tail),a,W.Trap{},W.Trap{},m,bad_address(z,m,low,bad),{==}))
  %split() : {A.run(_,A.begin(R.inputs(z)),m) == W.Trap{} : W.Flow}
  E.block(R.code(later()),W.End{},R.inputs(z),s,W.Trap{},W.Trap{},m,
    R.passed(z,later(),m,W.Trap{},nonnegative,valid,
      E.block(tests(tail),T.slot_later(),R.ready(z),s,W.Trap{},W.Trap{},m,trap,{==},{==})),{==},{==})
