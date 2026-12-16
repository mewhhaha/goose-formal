import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./LAWS.bend as L
import ./PROOF.bend as P
import ./Target.bend as Target

# The Wasm bounds check and the independent row load must both admit
# the symbol before either node can be published.
def read(+xs: List<&2,List<&2,Nat>>, +syms: List<&2,List<&2,Nat>>, +tok: Nat, +sym: Nat, +field: Nat,
         +t: Nat, +order: Cmp, +m: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(order)),S.Good{L.answer(xs,t,sym,field)},S.Fault{})) ==
   P.body(xs,syms,tok,sym,field,S.Modulo{m},False{},S.within(Cmp.is_lt(order),S.word(t))) : S.Value}:
  match order:
    case LT{}:
      +source = P.frame(xs,P.more(syms),S.Modulo{m},False{},t,sym,field)
      Equal.sym(S.Value,source,S.Good{L.answer(xs,t,sym,field)},
        P.built(xs,P.more(syms),S.Modulo{m},False{},t,sym,field,{==},{==},{==},{==},{==},{==},{==}))
    case EQ{}: {==}
    case GT{}: {==}

def Target.execution(xs,syms,tok,sym,field,r,d,h,b,k,m):
  +sym = sym
  +syms = syms
  read(xs,syms,tok,sym,field,L.name(syms,sym),Nat.cmp(sym,S.rows(syms)),m)
