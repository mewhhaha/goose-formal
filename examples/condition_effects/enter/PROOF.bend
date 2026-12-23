import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./GuardedStore.bend as K
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

def both(+a: Bool, +b: Bool, +v: S.Atom, ok: T.Active(S.binary(S.And{},S.Exact{},S.bit(a),S.within(a,S.bit(b))))) ->
  {S.within(a,S.within(b,S.Good{v})) == S.Good{v} : S.Value}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: match ok:
    case False{} _: match ok:

def shared(+xs: List<&2,List<&2,Nat>>, +serial: Nat, +live: Nat, +i: Nat) ->
  {Model.run(xs,serial,live,i) == K.enter(S.within(Nat.is_lt(i,S.rows(xs)),S.word(K.cell(xs,i,0n))),xs,serial,live,i,S.Exact{}) : S.Value}:
  +k = S.within(Nat.is_lt(i,S.rows(xs)),S.word(K.cell(xs,i,0n)))
  K.shared(S.seq(k,K.called(K.read(k,xs),S.seq(k,K.write(k,xs)),S.Exact{})),serial,live,i)

def translation(+xs: List<&2,List<&2,Nat>>, +serial: Nat, +live: Nat, +i: Nat) ->
  {Model.run(xs,serial,live,i) == G.eval(C.tree(),C.inputs(xs,serial,live,i),S.Exact{}) : S.Value}:
  shared(xs,serial,live,i)

def model(+xs: List<&2,List<&2,Nat>>, +serial: Nat, +live: Nat, +i: Nat) ->
  {Model.run(xs,serial,live,i) == S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(K.cell(xs,i,0n),S.rows(xs)),S.Good{K.answer(xs,serial,live,i)})) : S.Value}:
  Equal.trans(S.Value,Model.run(xs,serial,live,i),K.enter(S.within(Nat.is_lt(i,S.rows(xs)),S.word(K.cell(xs,i,0n))),xs,serial,live,i,S.Exact{}),
    S.within(Nat.is_lt(i,S.rows(xs)),S.within(Nat.is_lt(K.cell(xs,i,0n),S.rows(xs)),S.Good{K.answer(xs,serial,live,i)})),
    shared(xs,serial,live,i),K.effect(xs,serial,live,i,S.Exact{}))

def L.entered(xs,serial,live,i,ok):
  +xs = xs
  +serial = serial
  +live = live
  +i = i
  +key = K.cell(xs,i,0n)
  +a = Nat.is_lt(i,S.rows(xs))
  +b = Nat.is_lt(key,S.rows(xs))
  +v = K.answer(xs,serial,live,i)
  Equal.trans(S.Value,Model.run(xs,serial,live,i),S.within(a,S.within(b,S.Good{v})),S.Good{v},model(xs,serial,live,i),
    both(a,b,v,K.ready(a,key,S.rows(xs),ok)))


def Safety.total(xs,serial,live,i,ok):
  +xs = xs
  +serial = serial
  +live = live
  +i = i
  (K.answer(xs,serial,live,i),L.entered(xs,serial,live,i,ok))

def Safety.satisfiable():
  ([[0n,0n]],(0n,(0n,(0n,{==}))))

def L.own(w,serial,live):
  {==}
