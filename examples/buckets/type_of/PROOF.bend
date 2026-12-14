import Base
import ./Query.bend as Q
import ./Bits.bend as B
import ./Mix.bend as M
import ./Bucket.bend as K
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Safety.bend as Safety
import ./TypeHash.bend as T

def read(+r: S.Value) -> S.Value:
  S.seq(r,Model.callee0(S.member(r,0n),S.member(r,1n),S.member(r,2n),S.member(r,5n),S.member(r,3n)))

def components(+row: List<&2,Nat>, +n: Nat, +prime: Nat, +seed: Nat, +z: Nat) ->
  {S.word(B.half(M.fold([S.cell(row,0n),S.cell(row,1n),S.cell(row,2n),S.cell(row,5n),
     T.last(Nat.is_eq(S.cell(row,0n),5n),S.cell(row,3n),z)],n,prime,29n,seed))) ==
   S.word(L.hash(row,n,prime,seed,z)) : S.Value}:
  {==}

def loaded(+inside: Bool, +row: List<&2,Nat>) ->
  {read(S.within(inside,S.Good{S.Row{row}})) ==
    S.within(inside,T.choice(S.Exact{},
      T.prefix(S.cell(row,0n),S.cell(row,1n),S.cell(row,2n),S.cell(row,5n)),
      S.cell(row,3n),Nat.is_eq(S.cell(row,0n),5n),0n)) : S.Value}:
  match inside:
    case True{}:
      {==}
    case False{}:
      {==}

def lookup(+inside: Bool, +row: List<&2,Nat>) ->
  {read(S.within(inside,S.Good{S.Row{row}})) ==
   S.within(inside,S.word(L.hash(row,64n,B.value(K.prime()),B.value(K.seed()),0n))) : S.Value}:
  %components(row,64n,B.value(K.prime()),B.value(K.seed()),0n) :
    {read(S.within(inside,S.Good{S.Row{row}})) == S.within(inside,_) : S.Value}
  %T.sound(S.cell(row,0n),S.cell(row,1n),S.cell(row,2n),S.cell(row,5n),S.cell(row,3n),0n) :
    {read(S.within(inside,S.Good{S.Row{row}})) == S.within(inside,_) : S.Value}
  loaded(inside,row)

def L.lookup(xs,id):
  +xs = xs
  +id = id
  %lookup(Nat.is_lt(id,S.rows(xs)),S.row_at(xs,id)) : {Model.run(xs,id) == _ : S.Value}
  {==}

def valid(+inside: Bool, +v: S.Value, +h: Nat, ok: {S.bit(inside) == S.bit(True{}) : S.Value},
          proof: {v == S.within(inside,S.word(h)) : S.Value}) ->
  (&a:S.Atom -> {v == S.Good{a} : S.Value}):
  (S.Word{h},
    %ok : {v == S.within(Q.flag(_),S.word(h)) : S.Value}
    proof)

def Safety.total(xs,id,ok):
  +xs = xs
  +id = id
  valid(Nat.is_lt(id,S.rows(xs)),Model.run(xs,id),
    L.hash(S.row_at(xs,id),64n,B.value(K.prime()),B.value(K.seed()),0n),
    ok,L.lookup(xs,id))

def Safety.satisfiable():
  (Nil{} <> Nil{}, (0n, {==}))
