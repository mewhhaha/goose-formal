import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W
import ./SizeReturn.bend as R
import ./SelectedFlow.bend as F

# One struct with matching memo key, a positive answer in bits 6..7
# and an empty node table. A hit returns before reading a declaration.
def rows() -> List<&2,List<&2,Nat>>:
  [[8n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,130n,0n,0n]]

def record() -> S.Value:
  S.put(4n,S.table([]),S.put(5n,S.table(rows()),S.blank()))

def cached() -> S.Value:
  S.apply(~S.pair,S.bit(True{}),record())

def captured() ->
  {G.eval(C.tree(),C.inputs([],rows(),0n),S.Modulo{0n}) == cached() : S.Value}:
  {==}

def lowered() -> {M.run([],rows(),0n) == cached() : S.Value}:
  {==}

def params() -> W.Locals:
  T.inputs([],rows(),0n,64n,512n,768n,800n,1536n)

def header(r: W.Slot) -> W.Slot:
  match r:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,h,_}}}: h
    case _: W.Unknown{}

def next() -> W.Flow:
  W.Jump{0n,W.SetAt{5n,header(W.get(params(),0n)),params()},R.state(rows())}

def start() -> W.Flow:
  R.start(params(),rows())

def end() -> W.Flow:
  W.Run{W.BaseLocals{},W.Push{W.Flag{True{}},W.EmptyStack{}},R.state(rows())}

# The caller uses two query levels and one field visit at these table
# lengths. No frame call is reached, so the proof can leave the linked
# frame body arbitrary until the last step.
def linked(child: W.Code) -> W.Code:
  caller = W.assisted(W.layered(T.code(),[T.target2816()],T.queries(),2n,1n),T.target2816(),child)
  W.budgeted(caller,1n,0n,[])

# Split the actual linked control tree at the two enclosing blocks.
# The selected() proof also checks the reconstruction of the whole code.
def first(c: W.Code) -> W.Code:
  match c:
    case W.Block{W.Block{a,_},_}: a
    case _: W.End{}

def second(c: W.Code) -> W.Code:
  match c:
    case W.Block{W.Block{_,b},_}: b
    case _: W.End{}

def last(c: W.Code) -> W.Code:
  match c:
    case W.Block{_,z}: z
    case _: W.End{}

def after(b: W.Code,z: W.Code,f: W.Flow) -> W.Flow:
  W.limited(z,W.leave(W.limited(b,W.leave(f),0n,1n)),0n,1n)

# The initial bounds check leaves local 5 holding the types header.
# Continue from the exact selected state, including all earlier locals.
def bound(+child: W.Code) ->
  {F.path(W.limited(first(linked(child)),start(),0n,1n)) == next() : W.Flow}:
  {==}

def read(+child: W.Code) ->
  {R.finish(after(second(linked(child)),last(linked(child)),next())) == end() : W.Flow}:
  {==}

# Use path equality under a block exit, preserving trap and jump states
# until R.finish discards private locals at the function boundary.
def keep(+m: Nat,+visits: Nat,+c: W.Code,+f: W.Flow,+g: W.Flow,ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(W.limited(c,W.leave(f),m,visits)) == F.path(W.limited(c,W.leave(g),m,visits)) : W.Flow}:
  +step = Equal.trans(W.Flow,F.path(W.leave(f)),F.path(W.leave(F.path(g))),F.path(W.leave(g)),
    F.leave(f,F.path(g),ok),Equal.sym(W.Flow,F.path(W.leave(g)),F.path(W.leave(F.path(g))),F.leaving(g)))
  Equal.trans(W.Flow,F.path(W.limited(c,W.leave(f),m,visits)),F.path(W.limited(c,F.path(W.leave(g)),m,visits)),
    F.path(W.limited(c,W.leave(g),m,visits)),F.exec_at(c,W.leave(f),m,visits,F.path(W.leave(g)),step),
    Equal.sym(W.Flow,F.path(W.limited(c,W.leave(g),m,visits)),F.path(W.limited(c,F.path(W.leave(g)),m,visits)),
      F.through_limit(c,W.leave(g),m,W.scratch(),visits)))

def publish(+f: W.Flow,ok: {R.finish(f) == end() : W.Flow}) ->
  {W.revision_result(f,5n,record()) == cached() : S.Value}:
  %Equal.sym(S.Value,W.revision_result(f,5n,record()),R.observe(R.finish(f),5n,record()),R.result(f,5n,record())) :
    {_ == cached() : S.Value}
  %Equal.sym(W.Flow,R.finish(f),end(),ok) : {R.observe(_,5n,record()) == cached() : S.Value}
  {==}

def join(+a: W.Code,+b: W.Code,+z: W.Code,
         first_ok: {F.path(W.limited(a,start(),0n,1n)) == next() : W.Flow},
         rest_ok: {R.finish(after(b,z,next())) == end() : W.Flow}) ->
  {W.revision_result(W.limited(W.Block{W.Block{a,b},z},start(),0n,1n),5n,record()) == cached() : S.Value}:
  +x = W.limited(a,start(),0n,1n)
  +left = W.limited(b,W.leave(x),0n,1n)
  +right = W.limited(b,W.leave(next()),0n,1n)
  publish(after(b,z,x),R.use(after(b,z,x),after(b,z,next()),end(),
    keep(0n,1n,z,left,right,keep(0n,1n,b,x,next(),first_ok)),rest_ok))

def selected(+child: W.Code) ->
  {W.revision_result(W.limited(linked(child),start(),0n,1n),5n,record()) == cached() : S.Value}:
  +c = linked(child)
  join(first(c),second(c),last(c),bound(child),read(child))

# Instantiate the theorem with the complete linked frame pair.
def compiled() ->
  {W.enter_scan(T.code(),T.inputs([],rows(),0n,64n,512n,768n,800n,1536n),0n,
    T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),rows(),5n,record(),[]) == cached() : S.Value}:
  +v = T.target2816()
  +ids = T.queries()
  selected(W.descend_pair(2n,1n,v,T.helper(),W.layered(T.callee2817(),[v],ids,2n,1n),
    W.layered(T.callee2816(),[v],ids,2n,1n)))
