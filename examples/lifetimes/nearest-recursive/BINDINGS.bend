import Base
import ./Semantics.bend as S
import ./Model.bend as M

def borrow() -> Bool: False{}

def search(n: Nat, +r: S.Value, frame: S.Value, i: S.Value) -> S.Value:
  M.loop0_0(n,r,frame,r,i,S.word(0n))

def fill(n: Nat, r: S.Value, frame: S.Value, old: S.Value, stop: S.Value, a: S.Value, found: S.Value, i: S.Value) -> S.Value:
  M.loop0_1(n,r,frame,old,stop,a,found,i)

def done(r: S.Value, a: S.Value, i: S.Value) -> S.Value:
  S.apply(~S.pair,a,r)
