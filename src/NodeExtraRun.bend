import Base
import ./Enlarge.bend as E
import ./NodeExtraAllowed.bend as A
import ./NodeExtraDirect.bend as D
import ./NodeExtraLoops.bend as L
import ./NodeExtraMachine.bend as N
import ./NodeExtraNegative.bend as V
import ./NodeExtraOuter.bend as O
import ./NodeExtraPath.bend as R
import ./NodeExtraRebuild.bend as Y
import ./NodeExtras.bend as X
import ./NodeExtraResult.bend as Q
import ./NodeExtraSearch.bend as T
import ./NodeExtraSteps.bend as P
import ./ProbeTable.bend as B
import ./Refine.bend as F
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z

# The compiled function gives the result that the law names, for every
# input that the entry condition admits.

# An id that is not negative selects an element of the direct index. The
# index grows first when it does not reach the id.
def given(+b: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  X.answer(B.get(direct,id),S.rows(extras),X.record(nodes,slots,direct,extras,count),
    X.record(nodes,slots,X.put(Bool.pick(List<&2,List<&2,Nat>>,b,direct,X.longer(direct,X.reach(S.rows(nodes),S.rows(direct),id))),id,1n+S.rows(extras)),X.added(extras,id),count))

def indexed(b: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +few: P.Few(S.rows(extras)), +small: P.Few(id), +low: P.Low(S.rows(direct)),
            +same: {Nat.is_lt(id,S.rows(direct)) == b : Bool}, +entry: D.Entry(b,nodes,direct,extras,id)) -> {R.ran(nodes,slots,direct,extras,count,id,p,m) == given(b,nodes,slots,direct,extras,count,id) : S.Value}:
  match b:
    case True{}: R.inner(B.get(direct,id),nodes,slots,direct,extras,count,id,p,m,few,small,low,same,{==},entry)
    case False{}:
      (+some,+short) = entry
      %Equal.sym(Nat,B.get(direct,id),0n,D.outside(direct,id,same)) :
        {R.ran(nodes,slots,direct,extras,count,id,p,m) == X.answer(_,S.rows(extras),X.record(nodes,slots,direct,extras,count),
          X.record(nodes,slots,X.put(X.longer(direct,X.reach(S.rows(nodes),S.rows(direct),id)),id,1n+S.rows(extras)),X.added(extras,id),count)) : S.Value}
      %L.swapped() : {O.ran(_,nodes,slots,direct,extras,count,id,p,m) == S.apply(~S.pair,S.word(S.rows(extras)),
          X.record(nodes,slots,X.put(X.longer(direct,X.reach(S.rows(nodes),S.rows(direct),id)),id,1n+S.rows(extras)),X.added(extras,id),count)) : S.Value}
      O.outside(nodes,slots,direct,extras,count,id,p,m,few,small,some,short,same)

def natural(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +few: P.Few(S.rows(extras)), facts: A.Direct(nodes,direct,extras,id)) ->
  {R.ran(nodes,slots,direct,extras,count,id,p,m) == X.answer(B.get(direct,id),S.rows(extras),X.record(nodes,slots,direct,extras,count),X.indexed(nodes,slots,direct,extras,count,id)) : S.Value}:
  (+small,(+low,+entry)) = facts
  indexed(Nat.is_lt(id,S.rows(direct)),nodes,slots,direct,extras,count,id,p,m,few,small,low,{==},entry)

def chosen(neg: Bool, +w: Nat, +depth: Y.Depth(w), +h: X.Hash, +hash: T.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +same: {Z.high(63n,id) == neg : Bool},
           +cells: {S.single_rows(slots) == True{} : Bool}, +few: P.Few(S.rows(extras)), facts: A.Chosen(neg,nodes,slots,direct,extras,count,id)) ->
  {R.ran(nodes,slots,direct,extras,count,id,p,m) == Q.outcome(neg,h,nodes,slots,direct,extras,count,id) : S.Value}:
  match neg:
    case True{}: V.ran(w,depth,h,hash,nodes,slots,direct,extras,count,id,p,m,same,cells,facts)
    case False{}: natural(nodes,slots,direct,extras,count,id,p,m,few,facts)

def halves(+neg: Bool, +w: Nat, +depth: Y.Depth(w), +h: X.Hash, +hash: T.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +same: {Z.high(63n,id) == neg : Bool},
           +cells: {S.single_rows(slots) == True{} : Bool}, facts: A.Facts(neg,nodes,slots,direct,extras,count,id)) ->
  {R.ran(nodes,slots,direct,extras,count,id,p,m) == Q.outcome(neg,h,nodes,slots,direct,extras,count,id) : S.Value}:
  (+few,rest) = facts
  chosen(neg,w,depth,h,hash,nodes,slots,direct,extras,count,id,p,m,same,cells,few,rest)

def ran(+w: Nat, +depth: Y.Depth(w), +h: X.Hash, +hash: T.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +ok: {A.allowed(nodes,slots,direct,extras,count,id) == S.bit(True{}) : S.Value}) ->
  {R.ran(nodes,slots,direct,extras,count,id,p,m) == X.result(h,nodes,slots,direct,extras,count,id) : S.Value}:
  halves(Z.high(63n,id),w,depth,h,hash,nodes,slots,direct,extras,count,id,p,m,{==},A.single(nodes,slots,direct,extras,count,id,ok),A.facts(Z.high(63n,id),nodes,slots,direct,extras,count,id,{==},ok))

# The result is never a fault, so wrapping arithmetic gives it too.
def sound(v: S.Value) -> Bool:
  match v:
    case S.Fault{}: False{}
    case S.Good{x}: True{}

def answers(found: Nat, neg: Bool, +h: X.Hash, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) ->
  {sound(X.answer(found,S.rows(extras),X.record(nodes,slots,direct,extras,count),S.choose(S.bit(neg),X.hashed(h,nodes,slots,direct,extras,count,id),X.indexed(nodes,slots,direct,extras,count,id)))) == True{} : Bool}:
  match found neg:
    case 1n+k _: {==}
    case 0n True{}: {==}
    case 0n False{}: {==}

def wrapped(v: S.Value, +e: G.Expr, +env: G.Env, +m: Nat, +exact: {G.eval(e,env,S.Exact{}) == v : S.Value}, +good: {sound(v) == True{} : Bool}) -> {G.eval(e,env,S.Modulo{m}) == v : S.Value}:
  match v:
    case S.Fault{}: Empty.absurd({G.eval(e,env,S.Modulo{m}) == S.Fault{} : S.Value},E.conflict(good))
    case S.Good{x}: F.returned(e,env,m,x,exact)

# The hash stays a name here, or the checker multiplies its bits.
def executes(+w: Nat, +depth: Y.Depth(w), +h: X.Hash, +hash: T.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +e: G.Expr, +env: G.Env, +ok: {A.allowed(nodes,slots,direct,extras,count,id) == S.bit(True{}) : S.Value},
        +exact: {G.eval(e,env,S.Exact{}) == X.result(h,nodes,slots,direct,extras,count,id) : S.Value}) ->
  {R.ran(nodes,slots,direct,extras,count,id,p,m) == G.eval(e,env,S.Modulo{m}) : S.Value}:
  %Equal.sym(S.Value,G.eval(e,env,S.Modulo{m}),X.result(h,nodes,slots,direct,extras,count,id),
    wrapped(X.result(h,nodes,slots,direct,extras,count,id),e,env,m,exact,answers(X.entry(h,slots,direct,extras,id),Z.high(63n,id),h,nodes,slots,direct,extras,count,id))) :
    {R.ran(nodes,slots,direct,extras,count,id,p,m) == _ : S.Value}
  ran(w,depth,h,hash,nodes,slots,direct,extras,count,id,p,m,ok)
