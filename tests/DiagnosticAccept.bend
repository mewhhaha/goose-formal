import Base
import ./Goose.bend as G
import ./Wasm.bend as W
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as F
import ./Target.bend as T
import ./KindSource.bend as K
import ./DiagnosticParser.bend as P
import ./DiagnosticAngle.bend as A

# Both forms of parse_kind that return T_GT. A pending second half
# takes precedence even if the cached kind is not a delimiter.
type Match is Data:
  Cached{}
  Half{kind: Nat}

def kind(h: Match) -> Nat:
  match h:
    case Cached{}: 40n
    case Half{k}: k

def pending(h: Match) -> Bool:
  match h:
    case Cached{}: False{}
    case Half{_}: True{}

def read(+h: Match) -> S.Value:
  G.eval(K.tree(),K.inputs(kind(h),pending(h)),S.Exact{})

def matches(+h: Match) -> Type:
  {read(h) == S.word(40n) : S.Value} &
  {S.binary(S.Ne{},S.Exact{},read(h),S.word(40n)) == S.bit(False{}) : S.Value}

def source(+h: Match) -> matches(h):
  match h:
    case Cached{}: ({==},{==})
    case Half{k}: ({==},{==})

# Keep the original cursor in every local pointer. All three stores
# affect its current fields, not that original view.
def original(c: P.Cursor,+h: Match) -> P.Cursor:
  A.cursor(c,kind(h),pending(h))

def index(c: P.Cursor) -> Nat:
  S.sum(64n,P.position(c),1n)

def at(+c: P.Cursor) -> P.Cursor:
  P.At{P.address(c),A.base(c),index(c),P.limit(c),P.rows(c),P.tentative(c),P.failed(c),P.retained(c)}

def token(+c: P.Cursor) -> Nat:
  S.cell(S.row_at(P.rows(c),index(c)),7n)

def updated(+c: P.Cursor) -> W.State:
  A.state(A.current(at(c),token(c)))

def past(+c: P.Cursor) -> Bool:
  Cmp.is_ge(Z.compare(index(c),P.limit(c)))

def valid(c: P.Cursor) -> Bool:
  Nat.is_ne(token(c),255n)

# The signed cursor limit and unsigned slice bounds are independent.
# A missing or invalid next token would execute parse_refresh or trap.
def fast(+c: P.Cursor) -> Type:
  {past(c) == False{} : Bool} &
  {P.outside(at(c)) == False{} : Bool} &
  {P.inside(at(c)) == True{} : Bool} &
  {valid(c) == True{} : Bool}

def cleared(+c: P.Cursor,+h: Match) -> W.State:
  A.state(A.current(c,kind(h)))

def advance(+c: P.Cursor,t: P.Cursor,ls: W.Locals) -> W.Locals:
  W.SetAt{10n,W.Long{index(c)},W.SetAt{5n,W.Flag{False{}},
    W.SetAt{4n,P.pointer(t,37n),W.SetAt{7n,W.Long{P.position(c)},ls}}}}

def final(+c: P.Cursor,+t: P.Cursor,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Small{token(c)},W.SetAt{11n,P.table(at(c)),W.SetAt{4n,P.pointer(t,32n),
    W.SetAt{11n,W.Long{index(c)},W.SetAt{4n,P.pointer(t,8n),ls}}}}}

def success(c: P.Cursor,ls: W.Locals) -> W.Locals:
  W.SetAt{2n,W.Flag{True{}},W.SetAt{8n,W.Long{P.position(c)},ls}}

def run(ls: W.Locals,s: W.State) -> W.Flow:
  W.Run{ls,W.EmptyStack{},s}

type Args is Data:
  From{address: Nat,record: W.Slot,image: Nat}

def program(a: Args) -> W.Slot:
  match a:
    case From{owner,p,_}: W.Record{owner,0n,p}

def image(a: Args) -> Nat:
  match a:
    case From{_,_,q}: q

def begin(c: P.Cursor,h: Match,+a: Args) -> W.Flow:
  P.begin(A.inputs(original(c,h),program(a),image(a)))

def tested(c: P.Cursor,h: Match,+a: Args) -> W.Locals:
  A.tested(original(c,h),40n,program(a),image(a))

def locals(+c: P.Cursor,+h: Match,a: Args) -> W.Locals:
  advance(c,original(c,h),tested(c,h,a))

def result(+c: P.Cursor,+h: Match,a: Args) -> W.Locals:
  final(c,original(c,h),locals(c,h,a))

# Split the actual inlined parse_next into a signed comparison, a
# cursor write and checked row load, and the two refresh alternatives.
def load() -> W.Code:
  J.emit(J.prefix(T.angle_move()),T.angle_load())

def invalid() -> W.Code:
  J.emit(J.prefix(T.angle_invalid()),T.angle_retry())

def update() -> W.Code:
  J.emit(J.prefix(T.angle_limit()),J.emit(J.prefix(load()),W.Block{invalid(),T.angle_hit()}))

def next() -> W.Code:
  J.emit(J.prefix(T.angle_next()),W.Block{W.Block{update(),T.angle_refresh()},T.angle_return()})

def matched() -> W.Code:
  W.Block{next(),T.angle_yes()}

def split() ->
  {matched() == T.angle_accept() : W.Code}:
  {==}

# Compose actual W.exec calls. Selection of a single flow commutes
# with the continuation and with leaving the empty-stack block.
def sequence(+p: J.Prefix,+t: W.Code,+f: W.Flow,+g: W.Flow,+out: W.Flow,+m: Nat,
             a: {P.run(J.emit(p,W.End{}),f,m) == g : W.Flow},b: {P.run(t,g,m) == out : W.Flow}) ->
  {P.run(J.emit(p,t),f,m) == out : W.Flow}:
  +first = W.exec(J.emit(p,W.End{}),f,m)
  %Equal.sym(W.Flow,W.exec(J.emit(p,t),f,m),W.exec(t,first,m),J.compose(p,t,f,m)) :
    {F.path(_) == out : W.Flow}
  Equal.trans(W.Flow,P.run(t,first,m),P.run(t,g,m),out,F.exec(t,first,m,g,a),b)

def block(+code: W.Code,+tail: W.Code,+ls: W.Locals,+s: W.State,+g: W.Flow,+out: W.Flow,+m: Nat,
          a: {P.run(code,run(ls,s),m) == g : W.Flow},end: {F.path(W.leave(g)) == W.leave(g) : W.Flow},
          b: {P.run(tail,W.leave(g),m) == out : W.Flow}) ->
  {P.run(W.Block{code,tail},run(ls,s),m) == out : W.Flow}:
  +first = W.exec(code,run(ls,s),m)
  ok = Equal.trans(W.Flow,F.path(W.leave(first)),F.path(W.leave(g)),W.leave(g),F.leave(first,g,a),end)
  Equal.trans(W.Flow,P.run(tail,W.leave(first),m),P.run(tail,W.leave(g),m),out,
    F.exec(tail,W.leave(first),m,W.leave(g),ok),b)

def bound(+c: P.Cursor,+h: Match,+a: Args) -> W.Locals:
  W.SetAt{3n,P.pointer(original(c,h),0n),A.inputs(original(c,h),program(a),image(a))}

def compared(+c: P.Cursor,+h: Match,+a: Args,+m: Nat) ->
  {P.run(T.angle_compare(),run(bound(c,h,a),A.state(original(c,h))),m) ==
   W.Jump{0n,tested(c,h,a),A.state(original(c,h))} : W.Flow}:
  match h:
    case Cached{}: {==}
    case Half{k}: {==}

def advanced(+c: P.Cursor,+h: Match,+a: Args,+m: Nat) ->
  {P.run(T.angle_next(),run(tested(c,h,a),A.state(original(c,h))),m) ==
   run(locals(c,h,a),cleared(c,h)) : W.Flow}:
  match a:
    case From{owner,p,q}: {==}

def bounded(+c: P.Cursor,+h: Match,+a: Args,+m: Nat) ->
  {P.run(T.angle_limit(),run(locals(c,h,a),cleared(c,h)),m) ==
   Bool.pick(W.Flow,past(c),W.Jump{0n,locals(c,h,a),cleared(c,h)},run(locals(c,h,a),cleared(c,h))) : W.Flow}:
  {==}

def loaded(+c: P.Cursor,+h: Match,+a: Args,+m: Nat) ->
  {P.run(load(),run(locals(c,h,a),cleared(c,h)),m) ==
   P.bounded(at(c),run(result(c,h,a),updated(c))) : W.Flow}:
  {==}

def tested_byte(+c: P.Cursor,+h: Match,+a: Args,+m: Nat) ->
  {P.run(T.angle_invalid(),run(result(c,h,a),updated(c)),m) ==
   Bool.pick(W.Flow,valid(c),W.Jump{0n,result(c,h,a),updated(c)},run(result(c,h,a),updated(c))) : W.Flow}:
  {==}

def within(+c: P.Cursor,+h: Match,+a: Args,+m: Nat,before: {past(c) == False{} : Bool}) ->
  {P.run(T.angle_limit(),run(locals(c,h,a),cleared(c,h)),m) == run(locals(c,h,a),cleared(c,h)) : W.Flow}:
  +ls = locals(c,h,a)
  +s = cleared(c,h)
  %before :
    {P.run(T.angle_limit(),run(ls,s),m) == Bool.pick(W.Flow,_,W.Jump{0n,ls,s},run(ls,s)) : W.Flow}
  bounded(c,h,a,m)

def stored(+c: P.Cursor,+h: Match,+a: Args,+m: Nat,
           no: {P.outside(at(c)) == False{} : Bool},yes: {P.inside(at(c)) == True{} : Bool}) ->
  {P.run(load(),run(locals(c,h,a),cleared(c,h)),m) == run(result(c,h,a),updated(c)) : W.Flow}:
  +start = run(locals(c,h,a),cleared(c,h))
  +seen = run(result(c,h,a),updated(c))
  %yes : {P.run(load(),start,m) == Bool.pick(W.Flow,_,seen,W.Trap{}) : W.Flow}
  %no : {P.run(load(),start,m) == Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,P.inside(at(c)),seen,W.Trap{})) : W.Flow}
  loaded(c,h,a,m)

def fresh(+c: P.Cursor,+h: Match,+a: Args,+m: Nat,good: {valid(c) == True{} : Bool}) ->
  {P.run(T.angle_invalid(),run(result(c,h,a),updated(c)),m) == W.Jump{0n,result(c,h,a),updated(c)} : W.Flow}:
  +seen = run(result(c,h,a),updated(c))
  %good : {P.run(T.angle_invalid(),seen,m) == Bool.pick(W.Flow,_,W.Jump{0n,result(c,h,a),updated(c)},seen) : W.Flow}
  tested_byte(c,h,a,m)

def checked(+c: P.Cursor,+h: Match,+a: Args,+m: Nat,ok: fast(c)) ->
  {P.run(update(),run(locals(c,h,a),cleared(c,h)),m) ==
   W.Jump{1n,result(c,h,a),updated(c)} : W.Flow}:
  (before,no,yes,good) = ok
  +start = run(locals(c,h,a),cleared(c,h))
  +ls = result(c,h,a)
  +s = updated(c)
  +seen = run(ls,s)
  +hit : W.Flow = W.Jump{0n,ls,s}
  +end : W.Flow = W.Jump{1n,ls,s}
  +tail : W.Code = W.Block{invalid(),T.angle_hit()}
  sequence(J.prefix(T.angle_limit()),J.emit(J.prefix(load()),tail),start,start,end,m,within(c,h,a,m,before),
    sequence(J.prefix(load()),tail,start,seen,end,m,stored(c,h,a,m,no,yes),
      block(invalid(),T.angle_hit(),ls,s,hit,end,m,
        sequence(J.prefix(T.angle_invalid()),T.angle_retry(),seen,hit,hit,m,fresh(c,h,a,m,good),{==}),{==},{==})))

def returned(+c: P.Cursor,+h: Match,+a: Args,+m: Nat,ok: fast(c)) ->
  {P.run(next(),run(tested(c,h,a),A.state(original(c,h))),m) ==
   W.Jump{0n,W.SetAt{8n,W.Long{P.position(c)},result(c,h,a)},updated(c)} : W.Flow}:
  +start = run(tested(c,h,a),A.state(original(c,h)))
  +ls = locals(c,h,a)
  +s = cleared(c,h)
  +out = result(c,h,a)
  +st = updated(c)
  +end : W.Flow = W.Jump{0n,W.SetAt{8n,W.Long{P.position(c)},out},st}
  +hit : W.Flow = W.Jump{0n,out,st}
  +choice : W.Code = W.Block{update(),T.angle_refresh()}
  sequence(J.prefix(T.angle_next()),W.Block{choice,T.angle_return()},start,run(ls,s),end,m,advanced(c,h,a,m),
    block(choice,T.angle_return(),ls,s,hit,end,m,
      block(update(),T.angle_refresh(),ls,s,W.Jump{1n,out,st},hit,m,checked(c,h,a,m,ok),{==},{==}),{==},{==}))

# Common continuation for every returning parse_next branch. Its local
# 8 contains the old index even after a refresh changes the cache.
def finish(+c: P.Cursor,+h: Match,+a: Args,+ls: W.Locals,+s: W.State,+m: Nat,
           step: {P.run(next(),run(tested(c,h,a),A.state(original(c,h))),m) ==
                  W.Jump{0n,W.SetAt{8n,W.Long{P.position(c)},ls},s} : W.Flow},
           yes: {P.run(T.angle_yes(),run(W.SetAt{8n,W.Long{P.position(c)},ls},s),m) ==
                 W.Jump{0n,success(c,ls),s} : W.Flow}) ->
  {P.run(T.angle_accept(),run(tested(c,h,a),A.state(original(c,h))),m) == W.Jump{0n,success(c,ls),s} : W.Flow}:
  %split() : {P.run(_,run(tested(c,h,a),A.state(original(c,h))),m) == W.Jump{0n,success(c,ls),s} : W.Flow}
  block(next(),T.angle_yes(),tested(c,h,a),A.state(original(c,h)),
    W.Jump{0n,W.SetAt{8n,W.Long{P.position(c)},ls},s},W.Jump{0n,success(c,ls),s},m,step,{==},yes)

def taken(+c: P.Cursor,+h: Match,+a: Args,+m: Nat,ok: fast(c)) ->
  {P.run(T.angle_accept(),run(tested(c,h,a),A.state(original(c,h))),m) ==
   W.Jump{0n,success(c,result(c,h,a)),updated(c)} : W.Flow}:
  finish(c,h,a,result(c,h,a),updated(c),m,returned(c,h,a,m,ok),{==})

def opened(+c: P.Cursor,+h: Match,+a: Args,+m: Nat) ->
  {P.run(T.angle_bind(),begin(c,h,a),m) == run(bound(c,h,a),A.state(original(c,h))) : W.Flow}:
  {==}

def choice() -> W.Code:
  W.Block{T.angle_compare(),T.angle_accept()}

def prefix() -> W.Code:
  J.emit(J.prefix(T.angle_bind()),W.Block{choice(),T.angle_decision()})

def leave(+c: P.Cursor,+h: Match,+a: Args,+out: W.Locals,+st: W.State,+m: Nat,
          yes: {P.run(T.angle_accept(),run(tested(c,h,a),A.state(original(c,h))),m) == W.Jump{0n,out,st} : W.Flow},
          jump: {P.run(T.angle_decision(),run(out,st),m) == W.Jump{1n,out,st} : W.Flow}) ->
  {P.run(prefix(),begin(c,h,a),m) == W.Jump{1n,out,st} : W.Flow}:
  +ls = bound(c,h,a)
  +s = A.state(original(c,h))
  +end : W.Flow = W.Jump{1n,out,st}
  +hit : W.Flow = W.Jump{0n,out,st}
  sequence(J.prefix(T.angle_bind()),W.Block{choice(),T.angle_decision()},begin(c,h,a),run(ls,s),end,m,opened(c,h,a,m),
    block(choice(),T.angle_decision(),ls,s,hit,end,m,
      block(T.angle_compare(),T.angle_accept(),ls,s,W.Jump{0n,tested(c,h,a),s},hit,m,
        compared(c,h,a,m),{==},yes),{==},jump))

def decided(+c: P.Cursor,+h: Match,+a: Args,+m: Nat,ok: fast(c)) ->
  {P.run(prefix(),begin(c,h,a),m) == W.Jump{1n,success(c,result(c,h,a)),updated(c)} : W.Flow}:
  leave(c,h,a,success(c,result(c,h,a)),updated(c),m,taken(c,h,a,m,ok),{==})

def report() -> W.Code:
  W.Block{J.emit(J.prefix(T.angle_split()),T.angle_store()),
    J.emit(J.prefix(T.angle_arguments()),W.Call{T.angle_target(),3n,T.parser(),W.End{}})}

# Execution starts on the entire checked quotation. The final jump
# skips both the >> write and the parse_error call.
def closed(+c: P.Cursor,+h: Match,+a: Args,+out: W.Locals,+st: W.State,+m: Nat,
           jump: {P.run(prefix(),begin(c,h,a),m) == W.Jump{1n,out,st} : W.Flow}) ->
  matches(h) & {P.run(T.angle_code(),begin(c,h,a),m) == run(out,st) : W.Flow}:
  +ls = A.inputs(original(c,h),program(a),image(a))
  +s = A.state(original(c,h))
  %A.split() : matches(h) &
    {P.run(_,begin(c,h,a),m) == run(out,st) : W.Flow}
  (source(h),
    block(W.Block{prefix(),report()},W.End{},ls,s,W.Jump{0n,out,st},run(out,st),m,
      block(prefix(),report(),ls,s,W.Jump{1n,out,st},W.Jump{0n,out,st},m,jump,{==},{==}),{==},{==}))

def accepted(+c: P.Cursor,+h: Match,+a: Args,+m: Nat,ok: fast(c)) ->
  matches(h) &
  {P.run(T.angle_code(),begin(c,h,a),m) == run(success(c,result(c,h,a)),updated(c)) : W.Flow}:
  closed(c,h,a,success(c,result(c,h,a)),updated(c),m,decided(c,h,a,m,ok))
