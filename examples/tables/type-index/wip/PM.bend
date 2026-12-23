import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TypeIndex.bend as I

def sizes(n: Nat, +r: S.Value, +v1: S.Value, +x: S.Value) -> {Model.repeat0(n,r,v1,x) == I.sizes(n,S.Exact{},S.member(r,5n),x) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++n:
      I.step(S.binary(S.SignedLt{},S.Exact{},x,S.binary(S.SignedMul{False{}},S.Exact{},S.word(2n),S.length(S.member(r,5n)))),
        S.binary(S.ShiftLeft{64n},S.Exact{},x,S.word(1n)),x,+x => Model.repeat0(n,r,v1,x),+x => I.sizes(n,S.Exact{},S.member(r,5n),x),
        +a => sizes(n,r,v1,S.Good{a}))

def relinks(n: Nat, +r: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value, +i: S.Value, +limit: S.Value) ->
  {Model.repeat1(n,r,v1,v2,v3,i,limit) == I.relinks(False{},n,S.Exact{},r,i,limit) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++n:
      +j = I.next(S.Exact{},i)
      I.step(S.binary(S.SignedLt{},S.Exact{},i,limit),I.link(False{},S.Exact{},r,i),r,
        +r => S.bind(j, +i => Model.repeat1(n,r,v1,v2,v3,i,limit)),+r => S.bind(j, +i => I.relinks(False{},n,S.Exact{},r,i,limit)),
        +a => I.bound(j,+i => Model.repeat1(n,S.Good{a},v1,v2,v3,i,limit),+i => I.relinks(False{},n,S.Exact{},S.Good{a},i,limit),
          relinks(n,S.Good{a},v1,v2,v3,j,limit)))

def adds(n: Nat, +r: S.Value, +v1: S.Value) -> {Model.repeat2(n,r,v1) == I.adds(False{},n,S.Exact{},r) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++n:
      I.step(S.binary(S.SignedLt{},S.Exact{},S.member(r,18n),S.length(S.member(r,5n))),I.added(False{},S.Exact{},r),r,
        +r => Model.repeat2(n,r,v1),+r => I.adds(False{},n,S.Exact{},r),+a => adds(n,S.Good{a},v1))

def filling(+n: Nat, +r: S.Value, +v1: S.Value, +size: S.Value) ->
  {S.chain(I.cleared(r), +r => S.chain(I.refilled(r,size), +r =>
     S.bind(S.member(r,18n), +limit => Model.repeat1(n,r,v1,S.word(1024n),size,S.word(0n),limit)))) == I.filling(False{},n,S.Exact{},r,size) : S.Value}:
  I.chained(I.cleared(r),
    +r => S.chain(I.refilled(r,size), +r => S.bind(S.member(r,18n), +limit => Model.repeat1(n,r,v1,S.word(1024n),size,S.word(0n),limit))),
    +r => S.chain(I.refilled(r,size), +r => S.bind(S.member(r,18n), +limit => I.relinks(False{},n,S.Exact{},r,S.word(0n),limit))),
    +a => I.chained(I.refilled(S.Good{a},size),
      +r => S.bind(S.member(r,18n), +limit => Model.repeat1(n,r,v1,S.word(1024n),size,S.word(0n),limit)),
      +r => S.bind(S.member(r,18n), +limit => I.relinks(False{},n,S.Exact{},r,S.word(0n),limit)),
      +b => I.bound(S.member(S.Good{b},18n),+limit => Model.repeat1(n,S.Good{b},v1,S.word(1024n),size,S.word(0n),limit),
        +limit => I.relinks(False{},n,S.Exact{},S.Good{b},S.word(0n),limit),
        relinks(n,S.Good{b},v1,S.word(1024n),size,S.word(0n),S.member(S.Good{b},18n)))))

def rebuild(+n: Nat, +r: S.Value, +v1: S.Value) -> S.Value:
  S.bind(Model.repeat0(n,r,v1,S.word(1024n)), +size => S.chain(I.cleared(r), +r => S.chain(I.refilled(r,size), +r =>
    S.bind(S.member(r,18n), +limit => Model.repeat1(n,r,v1,S.word(1024n),size,S.word(0n),limit)))))

def rebuilt(+n: Nat, +r: S.Value, +v1: S.Value) -> {rebuild(n,r,v1) == I.rebuilt(False{},n,S.Exact{},r) : S.Value}:
  +size = I.sizes(n,S.Exact{},S.member(r,5n),S.word(1024n))
  %Equal.sym(S.Value,Model.repeat0(n,r,v1,S.word(1024n)),size,sizes(n,r,v1,S.word(1024n))) :
    {S.bind(_, +size => S.chain(I.cleared(r), +r => S.chain(I.refilled(r,size), +r =>
       S.bind(S.member(r,18n), +limit => Model.repeat1(n,r,v1,S.word(1024n),size,S.word(0n),limit))))) == I.rebuilt(False{},n,S.Exact{},r) : S.Value}
  I.bound(size,
    +size => S.chain(I.cleared(r), +r => S.chain(I.refilled(r,size), +r =>
       S.bind(S.member(r,18n), +limit => Model.repeat1(n,r,v1,S.word(1024n),size,S.word(0n),limit)))),
    +size => I.filling(False{},n,S.Exact{},r,size),filling(n,r,v1,size))

# The model repeats every loop at most once more than there are types.
def synced(+r: S.Value) -> {Model.fn23169(r) == I.whole(False{},S.Exact{},r) : S.Value}:
  +n = S.visits(S.member(r,5n))
  +some = S.binary(S.SignedLt{},S.Exact{},S.length(S.member(r,16n)),S.length(S.member(r,5n)))
  +same = S.binary(S.Eq{},S.Exact{},S.member(r,18n),S.length(S.member(r,5n)))
  %rebuilt(n,r,r) : {Model.fn23169(r) ==
    S.seq(r,S.seq(r,S.choose(same,r,S.chain(S.choose(some,_,r), +r => I.adds(False{},n,S.Exact{},r))))) : S.Value}
  %I.chained(S.choose(some,rebuild(n,r,r),r),+s => Model.repeat2(n,s,r),+s => I.adds(False{},n,S.Exact{},s),+a => adds(n,S.Good{a},r)) :
    {Model.fn23169(r) == S.seq(r,S.seq(r,S.choose(same,r,_))) : S.Value}
  {==}

def modelled(+types: List<&2,List<&2,Nat>>, +buckets: List<&2,List<&2,Nat>>, +links: List<&2,List<&2,Nat>>, +count: Nat) ->
  {Model.run(types,buckets,links,count) == I.whole(False{},S.Exact{},I.input(types,buckets,links,count)) : S.Value}:
  synced(I.input(types,buckets,links,count))
