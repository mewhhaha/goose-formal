import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Memory.bend as M
import ./Endian.bend as E

# A record may start anywhere in memory. Its field offset counts bytes
# from the start of the record, including fields the program never reads.
type Width is Data:
  Boolean{}
  Byte{}
  Word{}

def read(width: Width, bytes: List<&2, Nat>) -> W.Slot:
  match width bytes:
    case Boolean{} 0n <> rest:
      W.Flag{False{}}
    case Boolean{} 1n <> rest:
      W.Flag{True{}}
    case Byte{} x <> rest:
      W.Small{x}
    case Word{} a <> b <> c <> d <> e <> f <> g <> h <> rest:
      W.Long{E.decode([a,b,c,d,e,f,g,h])}
    case _ _:
      W.Unknown{}

def instruction(width: Width) -> W.Instr:
  match width:
    case Word{}:
      W.Load64{}
    case _:
      W.Load8{}

def wide(width: Width) -> Bool:
  match width:
    case Word{}:
      True{}
    case _:
      False{}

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

def load(+width: Width, base: Nat, +at: Nat, +cells: W.Slot,
         stack: W.Stack, ls: W.Locals, state: W.State, m: Nat) ->
  {W.step(instruction(width), W.Push{W.Record{base, at, cells}, stack}, ls, state, m) ==
   W.load_field(W.field(cells, at), wide(width), ls, stack, state) : W.Flow}:
  match width:
    case Boolean{}:
      {==}
    case Byte{}:
      {==}
    case Word{}:
      {==}

# The premise is exactly the representation assumption for the field
# being read. The conclusion relates the interpreter's actual load step
# to a little-endian read from the entire linear memory.
law linear_load:
  for +width: Width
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
    W.load_field(read(width, absolute(prefix,pad,tail)), wide(width), ls, stack, state) : W.Flow}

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
     W.load_field(read(width, _), wide(width), ls, stack, state) : W.Flow}
  %stored :
    {W.step(instruction(width), W.Push{W.Record{S.count(prefix), S.count(pad), cells}, stack}, ls, state, m) ==
     W.load_field(_, wide(width), ls, stack, state) : W.Flow}
  load(width, S.count(prefix), S.count(pad), cells, stack, ls, state, m)
