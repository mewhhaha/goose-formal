import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./NodeWrites.bend as N
import ./LAWS.bend as L
import ./PROOF.bend as P
import ./Target.bend as Target

# Wasm branches on right >= 0. The source branches on right < 0.
def emit(+xs: List<&2,List<&2,Nat>>, sign: Cmp, a: Nat, +l: Nat, r: Nat, +t: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),N.result(xs,N.binary(t,a,l,N.low(r))),N.result(xs,L.unary(t,l,22n)))

def write(+xs: List<&2,List<&2,Nat>>, +extra: S.Atom, +sign: Cmp, +a: Nat, +l: Nat, +r: Nat, +t: Nat, +m: Nat) ->
  {emit(xs,sign,a,l,r,t) == P.branch(xs,extra,S.Modulo{m},False{},Cmp.is_lt(sign),a,l,r,t) : S.Value}:
  match sign:
    case LT{}:
      Equal.sym(S.Value,P.branch(xs,extra,S.Modulo{m},False{},True{},a,l,r,t),N.result(xs,L.unary(t,l,22n)),
        P.unary(xs,extra,S.Modulo{m},False{},l,t,{==},{==},{==}))
    case EQ{}:
      Equal.sym(S.Value,P.branch(xs,extra,S.Modulo{m},False{},False{},a,l,r,t),N.result(xs,N.binary(t,a,l,N.low(r))),
        P.binary(xs,extra,S.Modulo{m},False{},a,l,r,t,{==},{==},{==},{==},{==}))
    case GT{}:
      Equal.sym(S.Value,P.branch(xs,extra,S.Modulo{m},False{},False{},a,l,r,t),N.result(xs,N.binary(t,a,l,N.low(r))),
        P.binary(xs,extra,S.Modulo{m},False{},a,l,r,t,{==},{==},{==},{==},{==}))

def chosen(+xs: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +op: Nat, +l: Nat, +r: Nat,
           +field: Nat, +t: Nat, +ref: Bool, +m: Nat) ->
  {S.choose(S.bit(Bool.not(ref)),emit(xs,Z.compare(r,0n),op,l,r,t),emit(xs,Z.compare(r,0n),19n,l,r,t)) ==
   P.body(xs,types,op,l,r,field,t,S.Modulo{m},False{},S.choose(S.bit(ref),S.word(19n),S.word(op))) : S.Value}:
  match ref:
    case True{}: write(xs,P.more(types),Z.compare(r,0n),19n,l,r,t,m)
    case False{}: write(xs,P.more(types),Z.compare(r,0n),op,l,r,t,m)

# Both the explicit bounds check and the row load fail on a bad type
# index. For op != T_EQ the source and backend skip the load entirely.
def read(+xs: List<&2,List<&2,Nat>>, +types: List<&2,List<&2,Nat>>, +op: Nat, +l: Nat, +r: Nat,
         +field: Nat, +t: Nat, +eq: Bool, +order: Cmp, +k: Nat, +m: Nat) ->
  {S.choose(S.bit(eq),S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
     S.choose(S.bit(Cmp.is_lt(order)),S.choose(S.bit(Bool.not(Nat.is_eq(k,7n))),
       emit(xs,Z.compare(r,0n),op,l,r,t),emit(xs,Z.compare(r,0n),19n,l,r,t)),S.Fault{})),
     emit(xs,Z.compare(r,0n),op,l,r,t)) ==
   P.body(xs,types,op,l,r,field,t,S.Modulo{m},False{},P.select(eq,Cmp.is_lt(order),k,op)) : S.Value}:
  match eq order:
    case True{} LT{}: chosen(xs,types,op,l,r,field,t,Nat.is_eq(k,7n),m)
    case True{} EQ{}: {==}
    case True{} GT{}: {==}
    case False{} _: write(xs,P.more(types),Z.compare(r,0n),op,l,r,t,m)

def Target.execution(xs,types,op,l,r,field,t,p,d,h,b,q,m):
  +op = op
  +field = field
  +types = types
  read(xs,types,op,l,r,field,t,Nat.is_eq(op,37n),Nat.cmp(field,S.rows(types)),L.kind(types,field),m)
