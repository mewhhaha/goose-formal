import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

# Row `frame` of the frame table has the first class root in column 39
# and the number of classes in each of its three groups in column 41.
def field(frames: List<&2,List<&2,Nat>>, frame: Nat, column: Nat) -> Nat:
  S.cell(S.row_at(frames,S.bits64(frame)),column)

# The frame's own classes come in k groups of `base`, after `first`.
def own(+k: Nat, +base: Nat) -> Nat:
  S.multiply(64n,k,base)

def inside(+root: Nat, +first: Nat, +own: Nat) -> Bool:
  Bool.and(Cmp.is_ge(Z.compare(root,first)),Cmp.is_lt(Z.compare(root,S.sum(64n,first,own))))

# Position of the first row that holds the root.
def position(xs: List<&2,List<&2,Nat>>, +root: Nat, +i: Nat) -> Maybe<&2,Nat>:
  match xs:
    case Nil{}: None{}
    case row <> rest: Bool.pick(Maybe<&2,Nat>,Nat.is_eq(S.cell(row,0n),root),Some{i},position(rest,root,1n+i))

def later(start: Nat, found: Maybe<&2,Nat>) -> S.Atom:
  match found:
    case Some{i}: S.Word{Nat.add(start,i)}
    case None{}: S.Limit{True{},0n}

def ordinal(+k: Nat, +root: Nat, +first: Nat, +base: Nat, typed: List<&2,List<&2,Nat>>) -> S.Atom:
  Bool.pick(S.Atom,inside(root,first,own(k,base)),S.Word{S.difference(64n,root,first)},later(own(k,base),position(typed,root,0n)))

# A root of the frame's own classes gives its offset from the first one.
# Any other root gives its place in the typed list, counted after the
# frame's classes, or -1 when the list does not have it.
law class_ordinal:
  for +frames: List<&2,List<&2,Nat>>
  for +frame: Nat
  for +root: Nat
  for +typed: List<&2,List<&2,Nat>>
  for ok: {G.eval(Requires.entry(),C.inputs(frames,frame,root,typed),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(frames,frame,root,typed) ==
   S.Good{ordinal(3n,S.bits64(root),field(frames,frame,39n),field(frames,frame,41n),typed)} : S.Value}
