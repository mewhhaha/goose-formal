import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./IntervalModel.bend as W
import ./IntervalSource.bend as Q
import ./EffectSpec.bend as E
import ./EffectModel.bend as V
import ./EffectSource.bend as X

def record(+roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{1n,S.Table{roots},S.Field{5n,S.Table{sets},S.Field{6n,S.Table{xs},S.Field{7n,S.Table{cs},S.Field{9n,S.Table{frames},S.EmptyRecord{}}}}}}

# Any number of rounds in the nested search. The literal comes last.
def agrees(+n: Nat, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>,
           +place: Nat, +frame: Nat, +p: S.Policy) ->
  {G.execute(X.program(X.alternatives(1n+S.rows(xs),False{},1n+S.rows(cs),1n+n)),C.inputs(roots,sets,xs,cs,frames,place,frame),p) ==
   E.value(E.walk(1n+S.rows(xs),1n+S.rows(cs),1n+n,p,roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame))) : S.Value}:
  +k : Nat = 1n+S.rows(xs)
  %V.walked(True{},k,S.rows(cs),n,p,record(roots,sets,xs,cs,frames),roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame)) :
    {G.execute(X.program(X.alternatives(1n+S.rows(xs),False{},1n+S.rows(cs),1n+n)),C.inputs(roots,sets,xs,cs,frames,place,frame),p) == _ : S.Value}
  X.source(k,False{},1n+S.rows(cs),1n+n,p,C.inputs(roots,sets,xs,cs,frames,place,frame))

def capped(+n: Nat, same: {1n+n == 65n : Nat}) -> {X.capped(False{},1n+n) == C.tree() : G.Expr}:
  %Equal.sym(Nat,1n+n,65n,same) : {X.capped(False{},_) == C.tree() : G.Expr}
  X.whole()

def rounds(+n: Nat, same: {1n+n == 65n : Nat}, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>,
           +place: Nat, +frame: Nat, +p: S.Policy) ->
  {E.walk(1n+S.rows(xs),1n+S.rows(cs),1n+n,p,roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame)) == E.result(p,roots,sets,xs,cs,frames,place,frame) : E.Answer()}:
  %Equal.trans(Nat,1n+n,65n,S.paced(S.rows(xs),65n),same,Equal.sym(Nat,S.paced(S.rows(xs),65n),65n,Q.paced(S.rows(xs),65n))) :
    {E.walk(1n+S.rows(xs),1n+S.rows(cs),1n+n,p,roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame)) ==
     E.walk(1n+S.rows(xs),1n+S.rows(cs),_,p,roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame)) : E.Answer()}
  {==}

def counted(+n: Nat, +same: {1n+n == 65n : Nat}, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>,
            +place: Nat, +frame: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(roots,sets,xs,cs,frames,place,frame),p) == E.value(E.result(p,roots,sets,xs,cs,frames,place,frame)) : S.Value}:
  +env = C.inputs(roots,sets,xs,cs,frames,place,frame)
  +k : Nat = 1n+S.rows(xs)
  +m : Nat = 1n+S.rows(cs)
  +code = X.program(X.alternatives(k,False{},m,1n+n))
  %capped(n,same) : {G.eval(_,C.inputs(roots,sets,xs,cs,frames,place,frame),p) == E.value(E.result(p,roots,sets,xs,cs,frames,place,frame)) : S.Value}
  Q.ran(X.capped(False{},1n+n),code,env,p,E.value(E.result(p,roots,sets,xs,cs,frames,place,frame)),
    Equal.sym(G.Expr,G.prepare(X.capped(False{},1n+n),env),code,X.expanded(False{},1n+n,env,k,m,{==},{==})),
    (%rounds(n,same,roots,sets,xs,cs,frames,place,frame,p) : {G.execute(code,env,p) == E.value(_) : S.Value}
     agrees(n,roots,sets,xs,cs,frames,place,frame,p)))

def source(+roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>,
           +place: Nat, +frame: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(roots,sets,xs,cs,frames,place,frame),p) == E.value(E.result(p,roots,sets,xs,cs,frames,place,frame)) : S.Value}:
  counted(64n,{==},roots,sets,xs,cs,frames,place,frame,p)

# The extracted walks are the same two walks in a checked build.
def search(+n: Nat, +same: {1n+n == 65n : Nat}, +v0: S.Value, +v1: S.Value, +v2: S.Value) ->
  {M.callee0(v0,v1,v2) == W.call(False{},1n+n,S.Exact{},v0,S.member(v0,5n),S.member(v0,6n),v1,v2) : S.Value}:
  %Q.model(1n+n,v0,v1,v2) : {M.callee0(v0,v1,v2) == _ : S.Value}
  %Q.limited(n,same,v0,v1,v2) : {M.callee0(v0,v1,v2) == Q.model_call(_,v0,v1,v2) : S.Value}
  {==}

def inner(k: Nat, +n: Nat, +same: {1n+n == 65n : Nat}, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value) ->
  {M.inner(k,v0,v1,v2,v3,v4,v5) == V.inner(k,False{},False{},1n+n,S.Exact{},v0,S.member(v0,5n),S.member(v0,6n),S.member(v0,7n),v4,v5) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +row = S.apply(~S.index,S.member(v0,7n),v5)
      +next = S.widen32(S.member(row,18n))
      %inner(j,n,same,v0,v1,v2,v3,v4,next) : {M.inner(1n+j,v0,v1,v2,v3,v4,v5) ==
        S.choose(S.binary(S.SignedGe{},S.Exact{},v5,S.word(0n)),S.seq(row,S.choose(S.binary(S.SignedGe{},S.Exact{},
          W.call(False{},1n+n,S.Exact{},v0,S.member(v0,5n),S.member(v0,6n),S.widen32(S.member(row,4n)),S.widen32(v4)),S.word(0n)),S.bit(True{}),S.seq(next,_))),S.bit(False{})) : S.Value}
      %search(n,same,v0,S.widen32(S.member(row,4n)),S.widen32(v4)) : {M.inner(1n+j,v0,v1,v2,v3,v4,v5) ==
        S.choose(S.binary(S.SignedGe{},S.Exact{},v5,S.word(0n)),S.seq(row,S.choose(S.binary(S.SignedGe{},S.Exact{},_,S.word(0n)),S.bit(True{}),
          S.seq(next,M.inner(j,v0,v1,v2,v3,v4,next)))),S.bit(False{})) : S.Value}
      {==}

def visit(+v0: S.Value, +v2: S.Value, +v3: S.Value, +asked: S.Value, +rest: S.Value) -> S.Value:
  +i = S.widen32(v3)
  +t = S.member(v0,6n)
  +v4 = V.read(t,i,0n)
  +after = S.seq(V.read(t,i,4n),rest)
  S.choose(S.binary(S.SignedGe32{},S.Exact{},v3,S.word(0n)),S.seq(v4,S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Ne{},S.Exact{},v4,S.word(0n)),
    S.binary(S.Eq{},S.Exact{},S.widen32(V.read(S.member(v0,1n),S.widen32(v4),1n)),v2)),S.choose(asked,S.bit(True{}),after),after)),S.bit(False{}))

def outer(k: Nat, +n: Nat, +same: {1n+n == 65n : Nat}, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value) ->
  {M.walk(k,v0,v1,v2,v3) == V.outer(k,S.visits(S.member(v0,7n)),False{},False{},1n+n,S.Exact{},v0,S.member(v0,1n),S.member(v0,5n),S.member(v0,6n),S.member(v0,7n),S.member(v0,9n),v2,v3) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +m = S.visits(S.member(v0,7n))
      +i = S.widen32(v3)
      +v4 = V.read(S.member(v0,6n),i,0n)
      +next = V.read(S.member(v0,6n),i,4n)
      +first = V.read(S.member(v0,9n),v2,16n)
      %outer(j,n,same,v0,v1,v2,next) : {M.walk(1n+j,v0,v1,v2,v3) == visit(v0,v2,v3,V.inner(m,False{},False{},1n+n,S.Exact{},v0,S.member(v0,5n),S.member(v0,6n),S.member(v0,7n),v4,first),_) : S.Value}
      %inner(m,n,same,v0,v1,v2,v3,v4,first) : {M.walk(1n+j,v0,v1,v2,v3) == visit(v0,v2,v3,_,M.walk(j,v0,v1,v2,next)) : S.Value}
      {==}

def observed(+r: E.Answer()) -> {S.predicate(E.value(r)) == r : E.Answer()}:
  match r:
    case None{}: {==}
    case Some{b}: {==}

def checked(+n: Nat, +same: {1n+n == 65n : Nat}, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>,
            +place: Nat, +frame: Nat) ->
  {M.run(roots,sets,xs,cs,frames,place,frame) == S.predicate(E.value(E.result(S.Exact{},roots,sets,xs,cs,frames,place,frame))) : Maybe<&2,Bool>}:
  +o : S.Value = S.Good{record(roots,sets,xs,cs,frames)}
  +k : Nat = 1n+S.rows(xs)
  +v1 = S.word64(place)
  +v2 = S.word64(frame)
  +first = V.read(S.table(sets),v1,0n)
  +whole = M.run(roots,sets,xs,cs,frames,place,frame)
  %rounds(n,same,roots,sets,xs,cs,frames,place,frame,S.Exact{}) : {whole == S.predicate(E.value(_)) : Maybe<&2,Bool>}
  %V.walked(False{},k,S.rows(cs),n,S.Exact{},record(roots,sets,xs,cs,frames),roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame)) : {whole == S.predicate(_) : Maybe<&2,Bool>}
  %outer(k,n,same,o,v1,v2,first) : {whole == S.predicate(S.seq(first,_)) : Maybe<&2,Bool>}
  {==}

def exact(+roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +frames: List<&2,List<&2,Nat>>, +place: Nat, +frame: Nat) ->
  {M.run(roots,sets,xs,cs,frames,place,frame) == E.result(S.Exact{},roots,sets,xs,cs,frames,place,frame) : E.Answer()}:
  +whole = M.run(roots,sets,xs,cs,frames,place,frame)
  %observed(E.result(S.Exact{},roots,sets,xs,cs,frames,place,frame)) : {whole == _ : E.Answer()}
  checked(64n,{==},roots,sets,xs,cs,frames,place,frame)
