import Base
import ./ScanPatch.bend as P
import ./ListLinks.bend as L
import ./Semantics.bend as S

# Optimized code jumps over the overflow block on inequality.
# Wasm checks the packed length and the abstract address separately.
def run(full: Bool,+order: Cmp,+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,b: Bool,+tail: S.Atom,
        v: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(full)),
    S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
      S.choose(S.bit(Cmp.is_lt(order)),
        S.Good{P.state(S.replaced(xs,at,0n,v),cap,S.sum(64n,at,1n),b,tail)},S.Fault{})),
    S.Good{P.state(xs,cap,at,True{},tail)})

def machine(+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,b: Bool,tail: S.Atom,tag: Nat,index: Nat) -> S.Value:
  run(Nat.is_eq(at,cap),Nat.cmp(at,S.rows(xs)),xs,cap,at,b,tail,P.packed(tag,index))

def branches(+full: Bool,+order: Cmp,+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,
             +tail: S.Atom,+v: Nat) ->
  {run(full,order,xs,cap,at,b,tail,v) ==
    P.write(full,xs,cap,at,b,tail,S.within(Cmp.is_lt(order),S.table(S.replaced(xs,at,0n,v))),
      S.word(S.sum(64n,at,1n))) : S.Value}:
  match full order:
    case True{} _: {==}
    case False{} LT{}: {==}
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

def same(+xs: List<&2,List<&2,Nat>>,+cap: Nat,+at: Nat,+b: Bool,+tail: S.Atom,+tag: Nat,+index: Nat,m: Nat) ->
  {machine(xs,cap,at,b,tail,tag,index) == P.source(xs,cap,at,b,tail,tag,index,S.Modulo{m}) : S.Value}:
  +full = Nat.is_eq(at,cap)
  +v = P.packed(tag,index)
  %Equal.sym(S.Value,S.set_row(xs,at,0n,v),S.within(Nat.is_lt(at,S.rows(xs)),S.table(S.replaced(xs,at,0n,v))),
    L.edit(xs,at,0n,v)) : {machine(xs,cap,at,b,tail,tag,index) ==
      P.write(full,xs,cap,at,b,tail,_,S.word(S.sum(64n,at,1n))) : S.Value}
  branches(full,Nat.cmp(at,S.rows(xs)),xs,cap,at,b,tail,v)
