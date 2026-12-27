import Base
import ./FlatScanRawKind.bend as Y
import ./FlatScanRule.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

def pick(r: G.Route,end: W.Flow,keep: W.Flow,stop: W.Flow,active: W.Flow) -> W.Flow:
  match r:
    case G.Invalid{}: W.Trap{}
    case G.EndScan{}: end
    case G.Skip{}: keep
    case G.Stop{}: stop
    case G.Reference{}: active

def scalar(+a: Bool,+b: Bool,+end: W.Flow,+keep: W.Flow,+stop: W.Flow,+active: W.Flow) ->
  {Bool.pick(W.Flow,a,keep,Bool.pick(W.Flow,b,keep,stop)) ==
   pick(Bool.pick(G.Route,Bool.or(a,b),G.Skip{},G.Stop{}),end,keep,stop,active) : W.Flow}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

# The bytecode jumps away on the first failed conjunct. Length and
# pool are signed, so zero is a valid value for both fields.
def reference(+k: Cmp,+l: Cmp,+pool: Cmp,+other: G.Route,+end: W.Flow,+keep: W.Flow,+stop: W.Flow,+active: W.Flow) ->
  {Bool.pick(W.Flow,Bool.not(Cmp.is_eq(k)),pick(other,end,keep,stop,active),
    Bool.pick(W.Flow,Cmp.is_lt(l),pick(other,end,keep,stop,active),
    Bool.pick(W.Flow,Cmp.is_lt(pool),pick(other,end,keep,stop,active),active))) ==
   pick(Bool.pick(G.Route,Bool.and(Cmp.is_eq(k),Bool.and(Cmp.is_ge(l),Cmp.is_ge(pool))),
     G.Reference{},other),end,keep,stop,active) : W.Flow}:
  match k l pool:
    case LT{} _ _: {==}
    case GT{} _ _: {==}
    case EQ{} LT{} _: {==}
    case EQ{} EQ{} LT{}: {==}
    case EQ{} EQ{} EQ{}: {==}
    case EQ{} EQ{} GT{}: {==}
    case EQ{} GT{} LT{}: {==}
    case EQ{} GT{} EQ{}: {==}
    case EQ{} GT{} GT{}: {==}

def choose(+t: List<&2,Nat>,+end: W.Flow,+keep: W.Flow,+stop: W.Flow,+active: W.Flow) ->
  {Y.choose(t,keep,stop,active) == pick(G.kind(t),end,keep,stop,active) : W.Flow}:
  +k = S.cell(t,0n)
  +a = Nat.is_eq(k,3n)
  +b = Nat.is_eq(k,2n)
  +l = Z.compare(S.cell(t,11n),0n)
  +pool = Z.compare(S.cell(t,13n),0n)
  +other = Bool.pick(G.Route,Bool.or(a,b),G.Skip{},G.Stop{})
  %Equal.sym(W.Flow,Bool.pick(W.Flow,a,keep,Bool.pick(W.Flow,b,keep,stop)),
    pick(other,end,keep,stop,active),scalar(a,b,end,keep,stop,active)) :
    {Bool.pick(W.Flow,Nat.is_ne(k,7n),_,Bool.pick(W.Flow,Cmp.is_lt(l),_,
      Bool.pick(W.Flow,Cmp.is_lt(pool),_,active))) == pick(G.kind(t),end,keep,stop,active) : W.Flow}
  reference(Nat.cmp(k,7n),l,pool,other,end,keep,stop,active)

# Both padding and a scalar repeat the loop. The paths return distinct
# local stacks and the same next link.
def select(+inside: Bool,+on: Bool,+valid: Bool,+kind: G.Route,+end: W.Flow,+keep: W.Flow,
           +pad: W.Flow,+stop: W.Flow,+active: W.Flow) ->
  {Bool.pick(W.Flow,inside,Bool.pick(W.Flow,on,
     Bool.pick(W.Flow,valid,pick(kind,end,keep,stop,active),W.Trap{}),pad),W.Trap{}) ==
   pick(Bool.pick(G.Route,inside,Bool.pick(G.Route,on,
     Bool.pick(G.Route,valid,kind,G.Invalid{}),G.Skip{}),G.Invalid{}),
     end,Bool.pick(W.Flow,on,keep,pad),stop,active) : W.Flow}:
  match inside on valid:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}
