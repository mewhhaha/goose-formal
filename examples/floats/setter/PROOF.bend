import Base
import ./FloatBytes.bend as F
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S

def field(v: S.Value, +old: Nat) -> S.Value:
  S.seq(S.put(0n,S.word(old),S.blank()),S.update(v,S.put(0n,S.word(old),S.blank()),0n))

def looped(+old: Nat, +x: Nat) -> {Model.run(old,x) == field(F.loop(S.Exact{},x),old) : S.Value}:
  {==}

def L.stored(old,x):
  +old = old
  +x = x
  %F.joined(x) : {Model.run(old,x) == S.put(0n,S.word(_),S.blank()) : S.Value}
  %Equal.sym(S.Value,Model.run(old,x),field(F.loop(S.Exact{},x),old),looped(old,x)) :
    {_ == S.put(0n,S.word(F.trips(x)),S.blank()) : S.Value}
  %Equal.sym(S.Value,F.loop(S.Exact{},x),S.word(F.trips(x)),F.exact(x)) :
    {field(_,old) == S.put(0n,S.word(F.trips(x)),S.blank()) : S.Value}
  {==}

def Safety.total(old,x):
  +old = old
  +x = x
  (S.Field{0n,S.Word{S.bits64(x)},S.EmptyRecord{}},L.stored(old,x))
