import Base
import ./LAWS.bend as L
import ./DecimalAgreement.bend as D
import ./ListLinks.bend as N
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T
import ./Wasm.bend as W

def same(+xs: List<&2,Nat>,+i: Nat) -> {W.byte(xs,i) == S.cell(xs,i) : Nat}:
  match xs i:
    case Nil{} _: {==}
    case h <> t 0n: {==}
    case h <> t 1n+j: same(t,j)

# The source with its byte read left open.
def body(byte: S.Value,+xs: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  S.chain(S.update(S.apply(~S.revise,S.table(xs),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),byte))),
    S.Good{S.Field{0n,S.Table{xs},S.EmptyRecord{}}},0n),+v =>
    S.apply(~S.pair,S.Good{S.Field{0n,S.Word{i},S.EmptyRecord{}}},v))

def stored(set: S.Value,xs: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  S.chain(S.update(set,S.Good{S.Field{0n,S.Table{xs},S.EmptyRecord{}}},0n),+v =>
    S.apply(~S.pair,S.Good{S.Field{0n,S.Word{i},S.EmptyRecord{}}},v))

def inside(+ok: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {stored(S.within(ok,S.table(ys)),xs,i) == S.within(ok,S.Good{L.result(i,ys)}) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def row(+xs: List<&2,List<&2,Nat>>,+i: Nat,+b: Nat) ->
  {body(S.word(b),xs,i) == S.within(Nat.is_lt(i,S.rows(xs)),S.Good{L.result(i,S.replaced(xs,i,0n,b))}) : S.Value}:
  +ok = Nat.is_lt(i,S.rows(xs))
  +ys = S.replaced(xs,i,0n,b)
  %Equal.sym(S.Value,S.set_row(xs,i,0n,b),S.within(ok,S.table(ys)),N.edit(xs,i,0n,b)) :
    {stored(_,xs,i) == S.within(ok,S.Good{L.result(i,ys)}) : S.Value}
  inside(ok,xs,ys,i)

def read(+there: Bool,+xs: List<&2,List<&2,Nat>>,+i: Nat,+b: Nat) ->
  {body(S.within(there,S.word(b)),xs,i) ==
    S.within(there,S.within(Nat.is_lt(i,S.rows(xs)),S.Good{L.result(i,S.replaced(xs,i,0n,b))})) : S.Value}:
  match there:
    case True{}: row(xs,i,b)
    case False{}: {==}

def twice(+b: Bool,v: S.Value) -> {S.within(b,S.within(b,v)) == S.within(b,v) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def source(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,Nat>,+i: Nat) ->
  {body(S.within(Nat.is_lt(i,S.count(ys)),S.fetch(ys,i)),xs,i) ==
    S.within(Nat.is_lt(i,S.count(ys)),S.within(Nat.is_lt(i,S.rows(xs)),
      S.Good{L.result(i,S.replaced(xs,i,0n,W.byte(ys,i)))})) : S.Value}:
  +there = Nat.is_lt(i,S.count(ys))
  +b = W.byte(ys,i)
  +end = S.within(there,S.within(Nat.is_lt(i,S.rows(xs)),S.Good{L.result(i,S.replaced(xs,i,0n,b))}))
  %Equal.sym(S.Value,S.fetch(ys,i),S.within(there,S.word(b)),D.fetched(ys,i)) :
    {body(S.within(there,_),xs,i) == end : S.Value}
  %Equal.sym(S.Value,S.within(there,S.within(there,S.word(b))),S.within(there,S.word(b)),twice(there,S.word(b))) :
    {body(_,xs,i) == end : S.Value}
  read(there,xs,i,b)

def bounds(+a: Bool,+b: Bool,+v: S.Value,
           ok: T.Active(S.choose(S.bit(a),S.bit(b),S.bit(False{})))) ->
  {S.within(b,S.within(a,v)) == v : S.Value}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: match ok:
    case False{} _: match ok:

def L.copy(last,xs,ys,i,ok):
  +there = Nat.is_lt(i,S.count(ys))
  +room = Nat.is_lt(i,S.rows(xs))
  %same(ys,i) : {Model.run(last,xs,ys,i) == S.Good{L.result(i,S.replaced(xs,i,0n,_))} : S.Value}
  +out : S.Value = S.Good{L.result(i,S.replaced(xs,i,0n,W.byte(ys,i)))}
  %bounds(room,there,out,T.yes(S.choose(S.bit(room),S.bit(there),S.bit(False{})),ok)) : {Model.run(last,xs,ys,i) == _ : S.Value}
  source(xs,ys,i)

def Safety.total(last,xs,ys,i,ok):
  (L.result(i,S.replaced(xs,i,0n,S.cell(ys,i))),L.copy(last,xs,ys,i,ok))

def Safety.satisfiable():
  (0n,[[0n]],[0n],0n,{==})
