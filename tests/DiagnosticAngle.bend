import Base
import ./Goose.bend as G
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./CodeJoin.bend as J
import ./Target.bend as T
import ./KindSource.bend as K
import ./DiagnosticParser.bend as P

# Split only at empty-stack block boundaries. The code of the accepted
# token arm, including the parse_next loop, stays in the quotation.
def accept() -> W.Code:
  W.Block{J.emit(J.prefix(T.angle_bind()),
    W.Block{W.Block{T.angle_compare(),T.angle_accept()},T.angle_decision()}),W.End{}}

def split() ->
  {W.Block{J.emit(J.prefix(accept()),W.Block{J.emit(J.prefix(T.angle_split()),T.angle_store()),
     J.emit(J.prefix(T.angle_arguments()),W.Call{T.angle_target(),3n,T.parser(),W.End{}})}),W.End{}} ==
   T.angle_code() : W.Code}:
  {==}

# The slice is supplied by the active data segments, not by a view
# of the program or the token. Its location is the packed immediate.
def image(q: Nat) -> W.Locals:
  W.ImageAt{72n,30n,2n,q,T.angle_text(),W.BaseLocals{}}

def read(k: Nat) -> S.Value:
  G.eval(K.tree(),K.inputs(k,False{}),S.Exact{})

def bit(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{b}}: b
    case _: False{}

def greater(k: Nat) -> Bool:
  bit(S.binary(S.Eq{},S.Exact{},read(k),S.word(40n)))

def shift(k: Nat) -> Bool:
  bit(S.binary(S.Eq{},S.Exact{},read(k),S.word(44n)))

def captured(+k: Nat) ->
  {read(k) == S.word(k) : S.Value} &
  {S.binary(S.Ne{},S.Exact{},read(k),S.word(40n)) == S.bit(Bool.not(greater(k))) : S.Value} &
  {S.binary(S.Eq{},S.Exact{},read(k),S.word(44n)) == S.bit(shift(k)) : S.Value}:
  ({==},{==},{==})

# Keep every field already present on the parse_error receiver.
# The separate inputs k and c supply one logical cursor. Neither
# reading the cached kind nor splitting >> examines the token slice.
def base(c: P.Cursor) -> Nat:
  match c:
    case P.At{_,p,_,_,_,_,_,_}: p

def cursor(+c: P.Cursor,k: Nat,b: Bool) -> P.Cursor:
  P.At{P.address(c),base(c),P.position(c),P.limit(c),P.rows(c),P.tentative(c),P.failed(c),
    W.Entry{32n,4n,W.Small{k},W.Entry{37n,9n,W.Flag{b},P.retained(c)}}}

def current(c: P.Cursor,k: Nat) -> P.Cursor:
  cursor(c,k,False{})

def state(+c: P.Cursor) -> W.State:
  W.Editing{W.Saved{},P.fields(c,P.failed(c))}

def inputs(c: P.Cursor,p: W.Slot,q: Nat) -> W.Locals:
  W.SetAt{1n,P.pointer(c,0n),W.SetAt{0n,p,image(q)}}

def tested(+c: P.Cursor,k: Nat,p: W.Slot,q: Nat) -> W.Locals:
  W.SetAt{7n,W.Long{k},W.SetAt{4n,P.pointer(c,0n),W.SetAt{3n,P.pointer(c,0n),inputs(c,p,q)}}}

def missed(ls: W.Locals) -> W.Locals:
  W.SetAt{2n,W.Flag{False{}},ls}

def check(ls: W.Locals,+m: Nat) -> W.Flow:
  P.run(T.angle_compare(),P.run(T.angle_bind(),P.begin(ls),m),m)

def compared(+c: P.Cursor,+k: Nat,+p: W.Slot,+q: Nat,+m: Nat) ->
  {check(inputs(current(c,k),p,q),m) ==
   Bool.pick(W.Flow,greater(k),
    W.Jump{0n,tested(current(c,k),k,p,q),state(current(c,k))},
    W.Jump{1n,missed(tested(current(c,k),k,p,q)),state(current(c,k))}) : W.Flow}:
  {==}

def bypass(f: W.Flow,+m: Nat) -> W.Flow:
  W.leave(P.run(T.angle_decision(),W.leave(P.run(T.angle_accept(),W.leave(f),m)),m))

def skipped(+ls: W.Locals,+s: W.State,+m: Nat) ->
  {bypass(W.Jump{1n,missed(ls),s},m) == W.Run{missed(ls),W.EmptyStack{},s} : W.Flow}:
  {==}

def guard(k: Nat) -> Data:
  {greater(k) == False{} : Bool}

def ready(+c: P.Cursor,+k: Nat,+p: W.Slot,+q: Nat,+m: Nat,no: guard(k)) ->
  {bypass(check(inputs(current(c,k),p,q),m),m) ==
   W.Run{missed(tested(current(c,k),k,p,q)),W.EmptyStack{},state(current(c,k))} : W.Flow}:
  +t = current(c,k)
  +ls = tested(t,k,p,q)
  +s = state(t)
  +jump : W.Flow = W.Jump{1n,missed(ls),s}
  +stop : W.Flow = W.Jump{0n,ls,s}
  %Equal.sym(W.Flow,check(inputs(t,p,q),m),Bool.pick(W.Flow,greater(k),stop,jump),compared(c,k,p,q,m)) :
    {bypass(_,m) == W.Run{missed(ls),W.EmptyStack{},s} : W.Flow}
  %Equal.sym(Bool,greater(k),False{},no) :
    {bypass(Bool.pick(W.Flow,_,stop,jump),m) == W.Run{missed(ls),W.EmptyStack{},s} : W.Flow}
  skipped(ls,s,m)

def again(+c: P.Cursor,+k: Nat,p: W.Slot,q: Nat) -> W.Locals:
  W.SetAt{9n,W.Long{k},W.SetAt{2n,P.pointer(c,0n),missed(tested(c,k,p,q))}}

def selected(+ls: W.Locals,+s: W.State,b: Bool) -> W.Flow:
  Bool.pick(W.Flow,Bool.not(b),W.Jump{0n,ls,s},W.Run{ls,W.EmptyStack{},s})

def reread(+c: P.Cursor,+k: Nat,+p: W.Slot,+q: Nat,+m: Nat) ->
  {P.run(T.angle_split(),W.Run{missed(tested(current(c,k),k,p,q)),W.EmptyStack{},state(current(c,k))},m) ==
   selected(again(current(c,k),k,p,q),state(current(c,k)),shift(k)) : W.Flow}:
  {==}

def take(ls: W.Locals,+m: Nat) -> W.Flow:
  P.run(T.angle_split(),bypass(check(ls,m),m),m)

def chosen(+c: P.Cursor,+k: Nat,+p: W.Slot,+q: Nat,+m: Nat,no: guard(k)) ->
  {take(inputs(current(c,k),p,q),m) ==
   selected(again(current(c,k),k,p,q),state(current(c,k)),shift(k)) : W.Flow}:
  +t = current(c,k)
  +ls = missed(tested(t,k,p,q))
  %Equal.sym(W.Flow,bypass(check(inputs(t,p,q),m),m),W.Run{ls,W.EmptyStack{},state(t)},ready(c,k,p,q,m,no)) :
    {P.run(T.angle_split(),_,m) == selected(again(t,k,p,q),state(t),shift(k)) : W.Flow}
  reread(c,k,p,q,m)

def finish(f: W.Flow,+m: Nat) -> W.Flow:
  P.run(T.angle_arguments(),W.leave(P.run(T.angle_store(),f,m)),m)

def branch(ls: W.Locals,+m: Nat) -> W.Flow:
  finish(take(ls,m),m)

def stored(+c: P.Cursor,+k: Nat,+p: W.Slot,+q: Nat) -> W.Locals:
  W.SetAt{3n,W.Flag{True{}},W.SetAt{2n,P.pointer(c,37n),again(c,k,p,q)}}

def wrote(+c: P.Cursor,+k: Nat,+p: W.Slot,+q: Nat,+m: Nat) ->
  {finish(selected(again(current(c,k),k,p,q),state(current(c,k)),True{}),m) ==
   W.Jump{0n,stored(current(c,k),k,p,q),state(cursor(c,k,True{}))} : W.Flow}:
  {==}

# Here parse_accept failed and the second comparison succeeds. The
# branch at depth one bypasses the static message and the call.
def shifted(+c: P.Cursor,+p: W.Slot,+q: Nat,+m: Nat) ->
  {W.leave(branch(inputs(current(c,44n),p,q),m)) ==
   W.Run{stored(current(c,44n),44n,p,q),W.EmptyStack{},state(cursor(c,44n,True{}))} : W.Flow}:
  +t = current(c,44n)
  +f = selected(again(t,44n,p,q),state(t),True{})
  +ls = stored(t,44n,p,q)
  +s = state(cursor(c,44n,True{}))
  %Equal.sym(W.Flow,take(inputs(t,p,q),m),f,chosen(c,44n,p,q,m,{==})) :
    {W.leave(finish(_,m)) == W.Run{ls,W.EmptyStack{},s} : W.Flow}
  %Equal.sym(W.Flow,finish(f,m),W.Jump{0n,ls,s},wrote(c,44n,p,q,m)) :
    {W.leave(_) == W.Run{ls,W.EmptyStack{},s} : W.Flow}
  {==}

def stack(c: P.Cursor,p: W.Slot,q: Nat) -> W.Stack:
  W.Push{P.view(q,T.angle_text()),W.Push{P.pointer(c,0n),W.Push{p,W.EmptyStack{}}}}

def packed(+c: P.Cursor,+k: Nat,+owner: Nat,+p: W.Slot,+q: Nat,+m: Nat) ->
  {finish(selected(again(current(c,k),k,W.Record{owner,0n,p},q),state(current(c,k)),False{}),m) ==
   W.Run{again(current(c,k),k,W.Record{owner,0n,p},q),stack(current(c,k),W.Record{owner,0n,p},q),state(current(c,k))} : W.Flow}:
  {==}

def reports(+k: Nat) -> Type:
  guard(k) & {shift(k) == False{} : Bool}

def passed(+c: P.Cursor,+k: Nat,+owner: Nat,+p: W.Slot,+q: Nat,+m: Nat,send: reports(k)) ->
  {branch(inputs(current(c,k),W.Record{owner,0n,p},q),m) ==
   W.Run{again(current(c,k),k,W.Record{owner,0n,p},q),stack(current(c,k),W.Record{owner,0n,p},q),state(current(c,k))} : W.Flow}:
  (no,different) = send
  +t = current(c,k)
  +ls = again(t,k,W.Record{owner,0n,p},q)
  +s = state(t)
  +out : W.Flow = W.Run{ls,stack(t,W.Record{owner,0n,p},q),s}
  %Equal.sym(W.Flow,take(inputs(t,W.Record{owner,0n,p},q),m),selected(ls,s,shift(k)),chosen(c,k,W.Record{owner,0n,p},q,m,no)) :
    {finish(_,m) == out : W.Flow}
  %Equal.sym(Bool,shift(k),False{},different) :
    {finish(selected(ls,s,_),m) == out : W.Flow}
  packed(c,k,owner,p,q,m)
