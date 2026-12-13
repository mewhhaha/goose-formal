import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Lookup.bend as D
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety

def source(hit: Bool, outside: Bool, +bound: Nat, raw: Nat, +p: S.Policy) -> S.Value:
  +depth = S.wrap_i16(S.within(hit,S.word(raw)))
  S.seq(depth,S.choose(S.binary(S.And{},p,S.bit(outside),
    S.binary(S.SignedGt32{},p,S.word(bound),S.widen16(depth))),
    S.widen32(S.word(bound)),S.widen32(S.widen16(depth))))

def maximum(+outside: Bool, +greater: Bool, +bound: Nat, +depth: Nat) ->
  {S.choose(S.choose(S.bit(outside),S.bit(greater),S.bit(False{})),
    S.word(L.wide(bound)),S.word(L.wide(depth))) ==
   S.word(L.wide(Bool.pick(Nat,Bool.and(outside,greater),bound,depth))) : S.Value}:
  match outside greater:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}

def exact(+hit: Bool, +outside: Bool, +bound: Nat, +raw: Nat, p: S.Policy) ->
  {source(hit,outside,bound,raw,p) == S.within(hit,S.word(L.answer(outside,bound,raw))) : S.Value}:
  match hit:
    case False{}:
      {==}
    case True{}:
      +depth = B.extend(15n,16n,raw)
      maximum(outside,Cmp.is_gt(Z.compare32(bound,depth)),bound,depth)

def L.depth(roots,island,root,bound):
  +roots = roots
  +i = L.wide(root)
  exact(D.inside(roots,i),Nat.is_eq(island,0n),bound,D.field(roots,i,15n),S.Exact{})

def Safety.total(roots,island,root,bound,ok):
  +roots = roots
  +island = island
  +root = root
  +bound = bound
  +i = L.wide(root)
  +hit = D.inside(roots,i)
  +answer = L.answer(Nat.is_eq(island,0n),bound,D.field(roots,i,15n))
  (S.Word{answer},D.defined(Model.run(roots,island,root,bound),hit,answer,S.bit(hit),
    L.depth(roots,island,root,bound),{==},ok))

def Safety.satisfiable():
  (Nil{} <> Nil{}, (0n, (0n, (0n, {==}))))
