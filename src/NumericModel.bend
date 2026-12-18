import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./NumericRange.bend as NR
import ./NumericWalk.bend as NW

def row(xs: List<&2,List<&2,Nat>>,id: Nat) -> S.Value:
  S.apply(~S.index,S.table(xs),S.word(id))

def first(v: S.Value,+p: S.Policy) -> S.Value:
  S.choose(S.binary(S.Ne{},p,S.binary(S.BitAnd{64n},p,S.member(v,5n),S.word(1n)),S.word(0n)),
    S.word(6n),S.word(2n))

def body(+id: Nat,+v: S.Value,+p: S.Policy,tail: S.Value) -> S.Value:
  +f = first(v,p)
  S.choose(S.binary(S.SignedLt{},p,S.word(id),S.word(0n)),S.word(id),
  S.choose(S.binary(S.SignedLe{},p,S.word(id),S.word(11n)),S.word(id),
  S.seq(v,S.choose(S.binary(S.Eq{},p,S.member(v,0n),S.word(4n)),
    S.choose(S.binary(S.Eq{},p,S.member(v,2n),S.word(32n)),S.word(10n),S.word(11n)),
  S.choose(S.binary(S.Ne{},p,S.member(v,0n),S.word(3n)),S.word(id),
  S.choose(S.binary(S.Eq{},p,S.member(v,10n),S.word(1n)),S.word(5n),
    S.seq(f,S.seq(f,tail))))))))

def run(+xs: List<&2,List<&2,Nat>>,+id: Nat,+p: S.Policy) -> S.Value:
  +v = row(xs,id)
  +f = first(v,p)
  body(id,v,p,NR.run(1n+S.rows(xs),S.table(xs),S.word(id),S.member(v,2n),f,f,p))

def env(+xs: List<&2,List<&2,Nat>>,+ty: Nat,p: S.Policy) -> G.Env:
  +v = row(xs,S.bits64(ty))
  G.Bind{3n,first(v,p),G.Bind{3n,S.word(2n),G.Bind{2n,v,C.inputs(xs,ty)}}}

def raw(+xs: List<&2,List<&2,Nat>>,+ty: Nat,+p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ty),p) == run(xs,S.bits64(ty),p) : S.Value}:
  +id = S.bits64(ty)
  +v = row(xs,id)
  %NW.walk(1n+S.rows(xs),True{},env(xs,ty,p),first(v,p),p) :
    {G.eval(C.tree(),C.inputs(xs,ty),p) == body(id,v,p,_) : S.Value}
  {==}

def model(+xs: List<&2,List<&2,Nat>>,+ty: Nat) ->
  {M.run(xs,ty) == run(xs,S.bits64(ty),S.Exact{}) : S.Value}:
  +p : S.Policy = S.Exact{}
  +id = S.bits64(ty)
  +v = row(xs,id)
  %NW.walk(1n+S.rows(xs),False{},env(xs,ty,p),first(v,p),p) :
    {M.run(xs,ty) == body(id,v,p,_) : S.Value}
  {==}
