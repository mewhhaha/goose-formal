import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Token.bend as T
import ./ListLinks.bend as L
import ./NodeWrites.bend as N
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def update(+xs: List<&2,List<&2,Nat>>, first: Nat, last: Nat, node: Nat, value: S.Value) -> S.Value:
  change = L.pair(S.word(last),L.pair(S.word(6n),value))
  L.pair(S.apply(~S.revise,S.table(xs),change),L.pair(S.word(first),S.word(node)))

def append(+xs: List<&2,List<&2,Nat>>, +first: Nat, +last: Nat, +node: Nat,
           proof: {Nat.is_lt(last,S.rows(xs)) == True{} : Bool} &
                  {S.bit(N.valid(node)) == S.bit(True{}) : S.Value}) ->
  {update(xs,first,last,node,S.cast32(S.Exact{},S.word(node))) ==
   S.Good{Laws.result(xs,first,last,node,False{},False{})} : S.Value}:
  (valid,fits) = proof
  +x = B.low(32n,node)
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(node)),S.word(x),N.cast(node,fits)) :
    {update(xs,first,last,node,_) == S.Good{Laws.result(xs,first,last,node,False{},False{})} : S.Value}
  %L.allowed(xs,last,6n,x,valid) :
    {update(xs,first,last,node,S.word(x)) == L.pair(_,L.pair(S.word(first),S.word(node))) : S.Value}
  {==}

def checks(+skip: Bool, +empty: Bool, within: Bool, fits: Bool) -> S.Value:
  S.choose(S.bit(skip),S.bit(True{}),S.choose(S.bit(empty),S.bit(True{}),
    S.choose(S.bit(within),S.bit(fits),S.bit(False{}))))

def split(+b: Bool, +f: Bool, ok: T.Active(checks(False{},False{},b,f))) ->
  {b == True{} : Bool} & {S.bit(f) == S.bit(True{}) : S.Value}:
  match b f:
    case True{} True{}: ({==},{==})
    case True{} False{}: match ok:
    case False{} _: match ok:

def paths(+xs: List<&2,List<&2,Nat>>, +first: Nat, +last: Nat, +node: Nat, +skip: Bool, +empty: Bool,
          ok: T.Active(checks(skip,empty,Nat.is_lt(last,S.rows(xs)),N.valid(node)))) ->
  {S.choose(S.bit(skip),S.Good{Laws.state(xs,first,last)},
     S.choose(S.bit(empty),S.Good{Laws.state(xs,node,node)},update(xs,first,last,node,S.cast32(S.Exact{},S.word(node))))) ==
   S.Good{Laws.result(xs,first,last,node,skip,empty)} : S.Value}:
  match skip empty:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}:
      append(xs,first,last,node,split(Nat.is_lt(last,S.rows(xs)),N.valid(node),ok))

def Laws.link(xs,first,last,node,ok):
  +xs = xs
  +first = first
  +last = last
  +node = node
  +skip = Cmp.is_lt(L.sign(node))
  +empty = Cmp.is_lt(L.sign(first))
  paths(xs,first,last,node,skip,empty,T.yes(checks(skip,empty,Nat.is_lt(last,S.rows(xs)),N.valid(node)),ok))

def Safety.total(xs,first,last,node,ok):
  +xs = xs
  +first = first
  +last = last
  +node = node
  (Laws.result(xs,first,last,node,Cmp.is_lt(L.sign(node)),Cmp.is_lt(L.sign(first))),Laws.link(xs,first,last,node,ok))

def Safety.satisfiable():
  ([Nil{}],(0n,(0n,(0n,{==}))))
