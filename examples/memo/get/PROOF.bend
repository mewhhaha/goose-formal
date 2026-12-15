import Base
import ./Signed.bend as Z
import ./Capture.bend as C
import ./Goose.bend as G
import ./Memo.bend as M
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Token.bend as T

def L.read(xs,id,predicate,ok):
  +xs = xs
  +id = id
  +predicate = predicate
  M.use(Model.callee0(S.put(5n,S.table(xs),S.blank()),S.word64(id),S.word64(predicate)),
    M.bits(xs,id,predicate),
    M.proof(xs,S.bits64(id),S.bits64(predicate),T.yes(G.eval(Requires.entry(),C.inputs(xs,id,predicate),S.Exact{}),ok)))

def Safety.total(xs,id,predicate,ok):
  +xs = xs
  +id = id
  +predicate = predicate
  (M.answer(M.bits(xs,id,predicate)),L.read(xs,id,predicate,ok))

def witness(+x: Nat, inside: T.Active(S.bit(Nat.is_lt(S.bits64(x),1n))),
            fit: Z.Below(Nat.add(S.bits64(x),1n),Z.weight(63n))) ->
  {G.eval(Requires.entry(),C.inputs([[]],x,0n),S.Exact{}) == S.bit(True{}) : S.Value}:
  M.example(Nat.is_lt(S.bits64(x),1n),S.bits64(x),inside,fit)

def Safety.satisfiable():
  ([[]],(0n,(0n,witness(0n,Unit{},Unit{}))))
