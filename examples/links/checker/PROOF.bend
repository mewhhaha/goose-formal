import Base
import ./Signed.bend as Z
import ./Positive.bend as P
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Token.bend as T
import ./ListLinks.bend as L
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def checks(safe: Bool, empty: Bool, valid: Bool) -> S.Value:
  S.choose(S.bit(safe),S.choose(S.bit(empty),S.bit(True{}),S.bit(valid)),S.bit(False{}))

def run(+xs: List<&2,List<&2,Nat>>, first: Nat, last: Nat, count: Nat, v: Nat,
        safe: Bool, empty: Bool) -> S.Value:
  +ys = S.extend_cells(xs,Laws.item(v))
  +id = S.rows(xs)
  +ends = L.pair(S.word(id),S.checked(safe,S.sum(64n,count,1n)))
  S.choose(S.bit(empty),L.pair(S.table(ys),L.pair(S.word(id),ends)),
    L.pair(S.set_row(ys,last,1n,id),L.pair(S.word(first),ends)))

def paths(+xs: List<&2,List<&2,Nat>>, +first: Nat, +last: Nat, +count: Nat, +v: Nat, +safe: Bool, +empty: Bool,
          ok: T.Active(checks(safe,empty,Nat.is_lt(last,S.rows(xs))))) ->
  {run(xs,first,last,count,v,safe,empty) == S.Good{Laws.result(xs,first,last,count,v,empty)} : S.Value}:
  match safe empty:
    case False{} _: match ok:
    case True{} True{}: {==}
    case True{} False{}:
      +id = S.rows(xs)
      +ends = L.pair(S.word(first),L.pair(S.word(id),S.word(S.sum(64n,count,1n))))
      %L.previous(xs,last,1n,id,Laws.item(v),ok) :
        {run(xs,first,last,count,v,True{},False{}) == L.pair(_,ends) : S.Value}
      {==}

def Laws.append(xs,first,last,count,v,ok):
  +xs = xs
  +last = last
  +count = count
  +safe = S.safe(S.Plus{},63n,count,1n)
  +empty = Cmp.is_lt(L.sign(last))
  paths(xs,first,last,count,v,safe,empty,T.yes(checks(safe,empty,Nat.is_lt(last,S.rows(xs))),ok))

def Safety.total(xs,first,last,count,v,ok):
  +xs = xs
  +first = first
  +last = last
  +count = count
  +v = v
  (Laws.result(xs,first,last,count,v,Cmp.is_lt(L.sign(last))),Laws.append(xs,first,last,count,v,ok))

def initial(+count: Nat, valid: Z.Below(Nat.add(count,1n),Z.weight(63n))) ->
  {G.eval(Requires.entry(),C.inputs([Nil{}],0n,0n,count,0n),S.Exact{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,S.safe(S.Plus{},63n,count,1n),True{},P.safe(63n,count,1n,valid)) :
    {checks(_,False{},True{}) == S.bit(True{}) : S.Value}
  {==}

def Safety.satisfiable():
  ([Nil{}],(0n,(0n,(0n,(0n,initial(0n,Unit{}))))))
