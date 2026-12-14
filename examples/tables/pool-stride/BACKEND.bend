import Base
import ./Bits.bend as B
import ./Lookup.bend as D
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Tables.bend as T
import ./Target.bend as Target
import ./TypeQuery.bend as K

def branch(slices: Bool, pool: Bool, wide: Bool) -> S.Value:
  S.choose(S.bit(Nat.is_eq(B.place(18n,slices),0n)),
    S.choose(S.bit(Nat.is_eq(B.place(17n,pool),0n)),S.word(0n),
      S.choose(S.bit(Bool.not(wide)),S.word(4n),S.word(8n))),S.word(512n))

def bits(+slices: Bool, +pool: Bool, +wide: Bool) ->
  {branch(slices,pool,wide) ==
   S.choose(S.bit(Nat.is_ne(B.place(18n,slices),0n)),S.word(512n),
    S.choose(S.bit(Nat.is_ne(B.place(17n,pool),0n)),P.width(wide),S.word(0n))) : S.Value}:
  match slices pool wide:
    case True{} _ _:
      {==}
    case False{} False{} _:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}

def second(+order: Cmp, +v: Nat, +wide: Bool, +p: S.Policy) ->
  {Q.load(1n,order,branch(B.test(18n,v),B.test(17n,v),wide)) ==
   P.inspect(S.within(Cmp.is_lt(order),S.word(v)),wide,p) : S.Value}:
  match order:
    case LT{}:
      bits(B.test(18n,v),B.test(17n,v),wide)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def next(+sign: Cmp, +order: Cmp, +v: Nat, +wide: Bool, +p: S.Policy) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,branch(B.test(18n,v),B.test(17n,v),wide)),S.word(0n)) ==
   S.choose(S.bit(Cmp.is_lt(sign)),S.word(0n),P.inspect(S.within(Cmp.is_lt(order),S.word(v)),wide,p)) : S.Value}:
  match sign:
    case LT{}:
      {==}
    case EQ{}:
      second(order,v,wide,p)
    case GT{}:
      second(order,v,wide,p)

def linked(+node: Nat, +nodes: List<&2,List<&2,Nat>>, wide: Bool) -> S.Value:
  +flags = D.field(nodes,node,1n)
  S.choose(S.bit(Cmp.is_ge(Z.compare(node,0n))),
    Q.load(1n,Nat.cmp(node,S.rows(nodes)),branch(B.test(18n,flags),B.test(17n,flags),wide)),S.word(0n))

def found(+hit: Bool, +node: Nat, +nodes: List<&2,List<&2,Nat>>, +wide: Bool, +p: S.Policy) ->
  {S.within(hit,linked(node,nodes,wide)) == P.reached(hit,node,nodes,wide,p) : S.Value}:
  match hit:
    case True{}:
      next(Z.compare(node,0n),Nat.cmp(node,S.rows(nodes)),D.field(nodes,node,1n),wide,p)
    case False{}:
      {==}

def first(+checks: Nat, +order: Cmp, +node: Nat, +nodes: List<&2,List<&2,Nat>>, +wide: Bool, +p: S.Policy) ->
  {Q.load(checks,order,linked(node,nodes,wide)) == P.reached(Cmp.is_lt(order),node,nodes,wide,p) : S.Value}:
  +path = linked(node,nodes,wide)
  +hit = Cmp.is_lt(order)
  Equal.trans(S.Value,Q.load(checks,order,path),S.within(hit,path),P.reached(hit,node,nodes,wide,p),
    D.checked(checks,order,path),found(hit,node,nodes,wide,p))

def guard(+off: Bool, +neg: Bool, +past: Bool, +yes: S.Value, +p: S.Policy) ->
  {S.choose(S.bit(off),S.word(0n),K.branches(neg,past,S.word(0n),yes)) ==
   S.choose(P.disabled(off,neg,past,p),S.word(0n),yes) : S.Value}:
  match off neg past:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def Target.execution(nodes,symbols,pool,id,wide,program,module,ns,nh,ss,sh,m):
  +nodes = nodes
  +symbols = symbols
  +wide = wide
  +id = id
  +p : S.Policy = S.Modulo{m}
  +neg = Cmp.is_lt(Z.compare(id,0n))
  +past = Cmp.is_ge(Z.compare(id,S.rows(symbols)))
  +off = Cmp.is_lt(Z.compare(pool,0n))
  +order = Nat.cmp(id,S.rows(symbols))
  +node = D.field(symbols,id,2n)
  +checks = Nat.sub(T.checks(Target.code()),1n)
  +yes = Q.load(checks,order,linked(node,nodes,wide))
  %first(checks,order,node,nodes,wide,p) :
    {S.choose(S.bit(off),S.word(0n),K.branches(neg,past,S.word(0n),yes)) ==
      S.choose(P.disabled(off,neg,past,p),S.word(0n),_) : S.Value}
  guard(off,neg,past,yes,p)
