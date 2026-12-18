import Base
import ./LAWS.bend as Laws
import ./LeafStamp.bend as L
import ./Semantics.bend as S
import ./Safety.bend as Safety
import ./Token.bend as T

def product(check: Bool,v: S.Value) -> S.Value:
  S.binary(S.SignedMul{check},S.Exact{},v,S.power(32n))

def condition(inside: Bool,+v: S.Value,e: Nat) -> S.Value:
  S.choose(S.bit(inside),
    S.binary(S.And{},S.Exact{},product(True{},v),S.calculate(S.Plus{},True{},S.Exact{},product(False{},v),S.word(e))),
    S.bit(False{}))

def valid(live: Bool,inside: Bool,v: S.Value,e: Nat) -> S.Value:
  S.choose(S.bit(live),condition(inside,v,e),S.bit(False{}))

def result(inside: Bool,cell: Nat,v: S.Value,e: Nat) -> S.Value:
  L.compare(inside,cell,S.calculate(S.Plus{},False{},S.Exact{},product(False{},v),S.word(e)))

def run(inside: Bool,cell: Nat,+v: S.Value,e: Nat) -> S.Value:
  S.seq(v,result(inside,cell,v,e))

def read(+live: Bool,+inside: Bool,+cell: Nat,+a: Nat,+e: Nat,
         ok: T.Active(valid(live,inside,S.within(live,S.word(a)),e))) ->
  {run(inside,cell,S.within(live,S.word(a)),e) == S.bit(Nat.is_eq(cell,L.stamp(a,e))) : S.Value}:
  match live:
    case True{}: L.selected(inside,cell,L.fits(a),L.base(a),e,ok)
    case False{}: match ok:

def Laws.current(fs,epoch,xs,frame,leaf,ok):
  +fs = fs
  +frame = frame
  +xs = xs
  +epoch = epoch
  +i = S.bits64(leaf)
  +live = Nat.is_lt(frame,S.rows(fs))
  +inside = Nat.is_lt(i,S.rows(xs))
  +a = Laws.activation(fs,frame)
  +v = S.within(live,S.word(a))
  +cell = S.cell(S.row_at(xs,i),0n)
  L.answer(run(inside,cell,v,epoch),Nat.is_eq(cell,L.stamp(a,epoch)),
    read(live,inside,cell,a,epoch,T.yes(valid(live,inside,v,epoch),ok)))

def Safety.total(fs,epoch,xs,frame,leaf,ok):
  +fs = fs
  +frame = frame
  +xs = xs
  +epoch = epoch
  +leaf = leaf
  (Laws.matches(fs,epoch,xs,frame,leaf),Laws.current(fs,epoch,xs,frame,leaf,ok))

def Safety.satisfiable():
  ([[0n]],(0n,([[0n]],(0n,(0n,{==})))))
