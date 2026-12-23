import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./IntervalSpec.bend as L
import ./IntervalModel.bend as V
import ./IntervalSource.bend as Q

# Any number of rounds. The literal of the source is supplied last.
def agrees(+n: Nat, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +p: S.Policy) ->
  {G.execute(Q.code(1n+n),C.inputs(sets,xs,i,x),p) == L.value(L.find(1n+n,p,sets,xs,S.bits64(i),S.bits64(x))) : S.Value}:
  +record : S.Atom = S.Field{5n,S.Table{sets},S.Field{6n,S.Table{xs},S.EmptyRecord{}}}
  %V.found(True{},n,p,record,sets,xs,S.bits64(i),S.bits64(x)) : {G.execute(Q.code(1n+n),C.inputs(sets,xs,i,x),p) == _ : S.Value}
  Q.source(1n+n,C.inputs(sets,xs,i,x),p)

# The rounds are counted by a name, since the literal would be unrolled.
def capped(+n: Nat, same: {1n+n == 65n : Nat}) -> {Q.capped(1n+n) == C.tree() : G.Expr}:
  %Equal.sym(Nat,1n+n,65n,same) : {Q.capped(_) == C.tree() : G.Expr}
  {==}

def rounds(+n: Nat, same: {1n+n == 65n : Nat}, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +p: S.Policy) ->
  {L.find(1n+n,p,sets,xs,S.bits64(i),S.bits64(x)) == L.result(p,sets,xs,i,x) : L.Reply}:
  %Equal.trans(Nat,1n+n,65n,S.paced(S.rows(xs),65n),same,Equal.sym(Nat,S.paced(S.rows(xs),65n),65n,Q.paced(S.rows(xs),65n))) :
    {L.find(1n+n,p,sets,xs,S.bits64(i),S.bits64(x)) == L.find(_,p,sets,xs,S.bits64(i),S.bits64(x)) : L.Reply}
  {==}

def counted(+n: Nat, +same: {1n+n == 65n : Nat}, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(sets,xs,i,x),p) == L.value(L.result(p,sets,xs,i,x)) : S.Value}:
  %capped(n,same) : {G.eval(_,C.inputs(sets,xs,i,x),p) == L.value(L.result(p,sets,xs,i,x)) : S.Value}
  Q.ran(Q.capped(1n+n),Q.code(1n+n),C.inputs(sets,xs,i,x),p,L.value(L.result(p,sets,xs,i,x)),Q.expanded(1n+n,C.inputs(sets,xs,i,x)),
    (%rounds(n,same,sets,xs,i,x,p) : {G.execute(Q.code(1n+n),C.inputs(sets,xs,i,x),p) == L.value(_) : S.Value}
     agrees(n,sets,xs,i,x,p)))

def source(+sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(sets,xs,i,x),p) == L.value(L.result(p,sets,xs,i,x)) : S.Value}:
  counted(64n,{==},sets,xs,i,x,p)

def checked(+n: Nat, +same: {1n+n == 65n : Nat}, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat) ->
  {M.run(sets,xs,i,x) == L.value(L.result(S.Exact{},sets,xs,i,x)) : S.Value}:
  +record : S.Atom = S.Field{5n,S.Table{sets},S.Field{6n,S.Table{xs},S.EmptyRecord{}}}
  %rounds(n,same,sets,xs,i,x,S.Exact{}) : {M.run(sets,xs,i,x) == L.value(_) : S.Value}
  %V.found(False{},n,S.Exact{},record,sets,xs,S.bits64(i),S.bits64(x)) : {M.run(sets,xs,i,x) == _ : S.Value}
  %Q.model(1n+n,S.Good{record},S.word64(i),S.word64(x)) : {M.run(sets,xs,i,x) == _ : S.Value}
  %Q.limited(n,same,S.Good{record},S.word64(i),S.word64(x)) : {M.run(sets,xs,i,x) == Q.model_call(_,S.Good{record},S.word64(i),S.word64(x)) : S.Value}
  {==}

def exact(+sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat) ->
  {M.run(sets,xs,i,x) == L.value(L.result(S.Exact{},sets,xs,i,x)) : S.Value}:
  checked(64n,{==},sets,xs,i,x)
