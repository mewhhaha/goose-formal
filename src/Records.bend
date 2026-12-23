import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Memory.bend as M
import ./Endian.bend as E

# A record may start anywhere in memory. Its field offset counts bytes
# from the start of the record, including fields the program never reads.
def read(width: W.Width, bytes: List<&2, Nat>) -> W.Slot:
  match width bytes:
    case W.Boolean{} 0n <> rest:
      W.Flag{False{}}
    case W.Boolean{} 1n <> rest:
      W.Flag{True{}}
    case W.Byte{} x <> rest:
      W.Small{x}
    case W.Halfword{} a <> b <> rest:
      W.Signed16{E.decode([a,b])}
    case W.Unsigned16{} a <> b <> rest:
      W.Half{E.decode([a,b])}
    case W.Dword{} a <> b <> c <> d <> rest:
      W.Full32{E.decode([a,b,c,d])}
    case W.Word{} a <> b <> c <> d <> e <> f <> g <> h <> rest:
      W.Long{E.decode([a,b,c,d,e,f,g,h])}
    case _ _:
      W.Unknown{}

def instruction(width: W.Width) -> W.Instr:
  match width:
    case W.Halfword{}:
      W.LoadS16{}
    case W.Unsigned16{}:
      W.LoadU16{}
    case W.Dword{}:
      W.Load32{0n}
    case W.Word{}:
      W.Load64{}
    case _:
      W.Load8{}

def offset(prefix: List<&2, Nat>, i: Nat, xs: List<&2, Nat>) ->
  {E.skip(Nat.add(S.count(prefix), i), M.append(prefix, xs)) == E.skip(i, xs) : List<&2, Nat>}:
  match prefix:
    case Nil{}:
      {==}
    case h <> t:
      offset(t, i, xs)

def start(pad: List<&2, Nat>, tail: List<&2, Nat>) ->
  {E.skip(S.count(pad), M.append(pad, tail)) == tail : List<&2, Nat>}:
  match pad:
    case Nil{}:
      {==}
    case h <> t:
      start(t, tail)

def absolute(+prefix: List<&2, Nat>, +pad: List<&2, Nat>, tail: List<&2, Nat>) -> List<&2, Nat>:
  E.skip(Nat.add(S.count(prefix), S.count(pad)), M.append(prefix, M.append(pad, tail)))

def address(+prefix: List<&2, Nat>, +pad: List<&2, Nat>, +tail: List<&2, Nat>) ->
  {absolute(prefix, pad, tail) == tail : List<&2, Nat>}:
  Equal.trans(List<&2, Nat>, absolute(prefix,pad,tail), E.skip(S.count(pad), M.append(pad,tail)), tail,
    offset(prefix, S.count(pad), M.append(pad,tail)), start(pad,tail))

def load(+width: W.Width, base: Nat, +at: Nat, +cells: W.Slot,
         stack: W.Stack, ls: W.Locals, state: W.State, m: Nat) ->
  {W.step(instruction(width), W.Push{W.Record{base, at, cells}, stack}, ls, state, m) ==
   W.read_field(W.field(cells, at), width, ls, stack, state) : W.Flow}:
  match width:
    case W.Boolean{}:
      {==}
    case W.Byte{}:
      {==}
    case W.Halfword{}:
      {==}
    case W.Unsigned16{}:
      {==}
    case W.Dword{}:
      {==}
    case W.Word{}:
      {==}

# The premise is exactly the representation assumption for the field
# being read. The conclusion relates the interpreter's actual load step
# to a little-endian read from the entire linear memory.
law linear_load:
  for +width: W.Width
  for +prefix: List<&2, Nat>
  for +pad: List<&2, Nat>
  for +tail: List<&2, Nat>
  for +cells: W.Slot
  for stack: W.Stack
  for ls: W.Locals
  for state: W.State
  for m: Nat
  for stored: {W.field(cells, S.count(pad)) == read(width, tail) : W.Slot}
  {W.step(instruction(width), W.Push{W.Record{S.count(prefix), S.count(pad), cells}, stack}, ls, state, m) ==
    W.read_field(read(width, absolute(prefix,pad,tail)), width, ls, stack, state) : W.Flow}

def linear_load(width, prefix, pad, tail, cells, stack, ls, state, m, stored):
  +width = width
  +prefix = prefix
  +pad = pad
  +cells = cells
  +stack = stack
  +ls = ls
  +state = state
  +m = m
  %Equal.sym(List<&2, Nat>, absolute(prefix,pad,tail), tail, address(prefix,pad,tail)) :
    {W.step(instruction(width), W.Push{W.Record{S.count(prefix), S.count(pad), cells}, stack}, ls, state, m) ==
     W.read_field(read(width, _), width, ls, stack, state) : W.Flow}
  %stored :
    {W.step(instruction(width), W.Push{W.Record{S.count(prefix), S.count(pad), cells}, stack}, ls, state, m) ==
     W.read_field(_, width, ls, stack, state) : W.Flow}
  load(width, S.count(prefix), S.count(pad), cells, stack, ls, state, m)
