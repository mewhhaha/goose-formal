import Base
import ./Capture.bend as C
import ./FloatBytes.bend as F
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def field(v: S.Value, +old: Nat) -> S.Value:
  S.seq(S.put(0n,S.word(old),S.blank()),S.update(v,S.put(0n,S.word(old),S.blank()),0n))

# The machine stores the value in its frame, reads one byte per trip and
# writes the joined word to the record.
def machine(+old: Nat, +x: Nat, +record: Nat, +m: Nat) ->
  {W.run_values(Target.code(),Target.inputs(old,x,record),m) == field(S.word(F.trips(x)),old) : S.Value}:
  {==}

def source(+old: Nat, +x: Nat, +m: Nat) ->
  {G.eval(C.tree(),C.inputs(old,x),S.Modulo{m}) == field(F.loop(S.Modulo{m},x),old) : S.Value}:
  {==}

def Target.execution(old,x,record,m):
  +old = old
  +x = x
  +record = record
  +m = m
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(old,x),S.Modulo{m}),field(F.loop(S.Modulo{m},x),old),source(old,x,m)) :
    {W.run_values(Target.code(),Target.inputs(old,x,record),m) == _ : S.Value}
  %Equal.sym(S.Value,F.loop(S.Modulo{m},x),S.word(F.trips(x)),F.modulo(x,m)) :
    {W.run_values(Target.code(),Target.inputs(old,x,record),m) == field(_,old) : S.Value}
  machine(old,x,record,m)
