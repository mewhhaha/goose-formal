import Base
import ./Semantics.bend as S
import ./Query.bend as Q
import ./IndexKeyChoice.bend as H
import ./ArrayPath.bend as A

# The caller's decisions on symbolic table cells. Q.load counts the
# explicit bounds checks that the optimizer kept before each read.
def name(+sym: Cmp, fixed: Bool, sign: Cmp, +ty: Cmp, slice: Bool, below: Bool, fact: Cmp, stable: Bool, +s: Nat) -> S.Value:
  +no = A.whole(s,False{})
  known = S.choose(S.bit(below),Q.load(0n,fact,A.whole(s,stable)),no)
  kind = S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,ty,S.choose(S.bit(slice),known,no)),no)
  Q.load(1n,sym,Q.load(0n,sym,S.choose(S.bit(fixed),kind,no)))

def typed(+sym: Cmp, +fixed: Bool, +sign: Cmp, +ty: Cmp, +slice: Bool, +below: Bool, +fact: Cmp, +stable: Bool, +s: Nat) ->
  {name(sym,fixed,sign,ty,slice,below,fact,stable,s) ==
   S.within(Cmp.is_lt(sym),A.typed(fixed,Cmp.is_lt(sign),Cmp.is_lt(ty),slice,below,Cmp.is_lt(fact),stable,s)) : S.Value}:
  match sym fixed sign ty slice below fact:
    case EQ{} _ _ _ _ _ _: {==}
    case GT{} _ _ _ _ _ _: {==}
    case LT{} False{} _ _ _ _ _: {==}
    case LT{} True{} LT{} _ _ _ _: {==}
    case LT{} True{} EQ{} EQ{} _ _ _: {==}
    case LT{} True{} EQ{} GT{} _ _ _: {==}
    case LT{} True{} EQ{} LT{} False{} _ _: {==}
    case LT{} True{} EQ{} LT{} True{} False{} _: {==}
    case LT{} True{} EQ{} LT{} True{} True{} LT{}: {==}
    case LT{} True{} EQ{} LT{} True{} True{} EQ{}: {==}
    case LT{} True{} EQ{} LT{} True{} True{} GT{}: {==}
    case LT{} True{} GT{} EQ{} _ _ _: {==}
    case LT{} True{} GT{} GT{} _ _ _: {==}
    case LT{} True{} GT{} LT{} False{} _ _: {==}
    case LT{} True{} GT{} LT{} True{} False{} _: {==}
    case LT{} True{} GT{} LT{} True{} True{} LT{}: {==}
    case LT{} True{} GT{} LT{} True{} True{} EQ{}: {==}
    case LT{} True{} GT{} LT{} True{} True{} GT{}: {==}

def owner(below: Bool, +fact: Cmp, stable: Bool, +sym: Cmp, local: Bool, sign: Cmp, yes: S.Value, +no: S.Value) -> S.Value:
  last = Q.load(1n,sym,S.choose(S.bit(local),Q.load(1n,sym,S.choose(S.bit(Bool.not(Cmp.is_ge(sign))),no,yes)),no))
  S.choose(S.bit(below),Q.load(1n,fact,S.choose(S.bit(stable),last,no)),no)

def owned(+below: Bool, +fact: Cmp, +stable: Bool, +sym: Cmp, +local: Bool, +sign: Cmp, +s: Nat, +f: Nat, +b: Nat, +c: Bool) ->
  {owner(below,fact,stable,sym,local,sign,A.hit(s,S.word(f),False{}),A.miss(b,c)) ==
   A.owner(below,Cmp.is_lt(fact),stable,Cmp.is_lt(sym),local,Cmp.is_lt(sign),s,f,b,c) : S.Value}:
  match below fact stable sym local sign:
    case False{} _ _ _ _ _: {==}
    case True{} EQ{} _ _ _ _: {==}
    case True{} GT{} _ _ _ _: {==}
    case True{} LT{} False{} _ _ _: {==}
    case True{} LT{} True{} EQ{} _ _: {==}
    case True{} LT{} True{} GT{} _ _: {==}
    case True{} LT{} True{} LT{} False{} _: {==}
    case True{} LT{} True{} LT{} True{} LT{}: {==}
    case True{} LT{} True{} LT{} True{} EQ{}: {==}
    case True{} LT{} True{} LT{} True{} GT{}: {==}

def rooted(+sign: Cmp, +order: Cmp, +kind: Bool, +sym: Cmp, +go: S.Value, +no: S.Value) ->
  {H.root(sign,order,kind,sym,go,no) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),no,S.within(Cmp.is_lt(order),Bool.pick(S.Value,A.named(kind,sym),go,no))) : S.Value}:
  match sign order kind sym:
    case LT{} _ _ _: {==}
    case EQ{} EQ{} _ _: {==}
    case EQ{} GT{} _ _: {==}
    case EQ{} LT{} False{} _: {==}
    case EQ{} LT{} True{} LT{}: {==}
    case EQ{} LT{} True{} EQ{}: {==}
    case EQ{} LT{} True{} GT{}: {==}
    case GT{} EQ{} _ _: {==}
    case GT{} GT{} _ _: {==}
    case GT{} LT{} False{} _: {==}
    case GT{} LT{} True{} LT{}: {==}
    case GT{} LT{} True{} EQ{}: {==}
    case GT{} LT{} True{} GT{}: {==}

# Neither read of the left link has an explicit check.
def base(+order: Cmp, k: Bool, sym: Cmp, left: Cmp, go: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(k),S.choose(S.bit(Cmp.is_ge(sym)),Q.load(0n,order,
    S.choose(S.bit(Bool.not(Cmp.is_ge(left))),no,Q.load(0n,order,go))),no),no)

def member(+k: Bool, +sym: Cmp, +left: Cmp, +go: S.Value, +no: S.Value) ->
  {base(LT{},k,sym,left,go,no) == Bool.pick(S.Value,Bool.and(A.named(k,sym),Bool.not(Cmp.is_lt(left))),go,no) : S.Value}:
  match k sym left:
    case False{} _ _: {==}
    case True{} LT{} _: {==}
    case True{} EQ{} LT{}: {==}
    case True{} EQ{} EQ{}: {==}
    case True{} EQ{} GT{}: {==}
    case True{} GT{} LT{}: {==}
    case True{} GT{} EQ{}: {==}
    case True{} GT{} GT{}: {==}

def selected(+sign: Cmp, +order: Cmp, +kind: Bool, +sym: Cmp, +k: Bool, +left: Cmp, +found: S.Value, +go: S.Value, +no: S.Value) ->
  {H.node(sign,order,kind,sym,found,base(order,k,sym,left,go,no),no) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),no,S.within(Cmp.is_lt(order),
     Bool.pick(S.Value,A.named(kind,sym),found,Bool.pick(S.Value,Bool.and(A.named(k,sym),Bool.not(Cmp.is_lt(left))),go,no)))) : S.Value}:
  match sign order kind sym:
    case LT{} _ _ _: {==}
    case EQ{} EQ{} _ _: {==}
    case EQ{} GT{} _ _: {==}
    case EQ{} LT{} False{} +s: member(k,s,left,go,no)
    case EQ{} LT{} True{} LT{}: member(k,LT{},left,go,no)
    case EQ{} LT{} True{} EQ{}: {==}
    case EQ{} LT{} True{} GT{}: {==}
    case GT{} EQ{} _ _: {==}
    case GT{} GT{} _ _: {==}
    case GT{} LT{} False{} +s: member(k,s,left,go,no)
    case GT{} LT{} True{} LT{}: member(k,LT{},left,go,no)
    case GT{} LT{} True{} EQ{}: {==}
    case GT{} LT{} True{} GT{}: {==}
