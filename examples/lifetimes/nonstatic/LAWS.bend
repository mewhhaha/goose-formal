import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as Model
import ./Sentinel.bend as N
import ./Cursor32.bend as D

def body() -> G.Expr:
  C.tree()

def slot() -> Nat:
  2n

def cursor(n: Nat, +env: G.Env, v: S.Value) -> S.Value:
  Model.walk(n,G.lookup(env,0n),G.lookup(env,1n),v)

def inputs(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat) -> G.Env:
  C.inputs(xs,ys,i)

# A nonzero root identifies a non-static alternative.
def key() -> Nat:
  0n

def hit(+table: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) -> Bool:
  Nat.is_ne(S.cell(row,key()),0n)

def scan(n: Nat, ys: List<&2,List<&2,Nat>>, j: Nat) -> S.Value:
  N.scan(~hit,n,ys,Nil{},4n,True{},D.wide(j),S.bit(True{}),S.bit(False{}))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(xs)),scan(1n+S.rows(ys),ys,D.value(xs,i,0n)))

law search:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(xs,ys,i) == S.predicate(result(xs,ys,i)) : Maybe<&2,Bool>}
