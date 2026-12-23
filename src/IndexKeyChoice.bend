import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as Bit
import ./Cursor32.bend as D
import ./Guard.bend as G
import ./Query.bend as Q
import ./WideCast.bend as L
import ./IndexKey.bend as K

# The decisions of the caller on symbolic table cells. The upper bound
# in accepted implies that both later reads are inside their tables.
def stable(neg: Bool, past: Bool, sym: Cmp, local: Bool, below: Bool, fact: Cmp, direct: Bool, +yes: S.Value, +no: S.Value) -> S.Value:
  clear = Q.load(0n,fact,S.choose(S.bit(Bool.not(direct)),no,yes))
  good = Q.load(0n,sym,S.choose(S.bit(Bool.not(Bool.not(local))),S.choose(S.bit(below),clear,no),no))
  S.choose(S.bit(neg),no,S.choose(S.bit(Bool.not(past)),good,no))

def symbol(+lo: Cmp, +hi: Cmp, +sym: Cmp, +local: Bool, +last: Cmp, +fact: Cmp, +fixed: Bool, +yes: S.Value, +no: S.Value,
           a: G.Covered(Cmp.is_lt(sym),lo,hi), b: G.Covered(Cmp.is_lt(fact),lo,last)) ->
  {stable(Cmp.is_lt(lo),Cmp.is_ge(hi),sym,local,Cmp.is_lt(last),fact,fixed,yes,no) ==
   Bool.pick(S.Value,K.accepted(Cmp.is_lt(lo),Cmp.is_ge(hi),local,Cmp.is_lt(last),fixed),yes,no) : S.Value}:
  match lo hi sym local last fact fixed:
    case LT{} _ _ _ _ _ _: {==}
    case EQ{} EQ{} _ _ _ _ _: {==}
    case EQ{} GT{} _ _ _ _ _: {==}
    case EQ{} LT{} EQ{} _ _ _ _: match a:
    case EQ{} LT{} GT{} _ _ _ _: match a:
    case EQ{} LT{} LT{} False{} _ _ _: {==}
    case EQ{} LT{} LT{} True{} EQ{} _ _: {==}
    case EQ{} LT{} LT{} True{} GT{} _ _: {==}
    case EQ{} LT{} LT{} True{} LT{} EQ{} _: match b:
    case EQ{} LT{} LT{} True{} LT{} GT{} _: match b:
    case EQ{} LT{} LT{} True{} LT{} LT{} False{}: {==}
    case EQ{} LT{} LT{} True{} LT{} LT{} True{}: {==}
    case GT{} EQ{} _ _ _ _ _: {==}
    case GT{} GT{} _ _ _ _ _: {==}
    case GT{} LT{} EQ{} _ _ _ _: match a:
    case GT{} LT{} GT{} _ _ _ _: match a:
    case GT{} LT{} LT{} False{} _ _ _: {==}
    case GT{} LT{} LT{} True{} EQ{} _ _: {==}
    case GT{} LT{} LT{} True{} GT{} _ _: {==}
    case GT{} LT{} LT{} True{} LT{} EQ{} _: match b:
    case GT{} LT{} LT{} True{} LT{} GT{} _: match b:
    case GT{} LT{} LT{} True{} LT{} LT{} False{}: {==}
    case GT{} LT{} LT{} True{} LT{} LT{} True{}: {==}

# A successful query licenses the direct-write and type reads.
def direct(fact: Cmp, sym: Cmp, fixed: Bool, go: S.Value, +no: S.Value) -> S.Value:
  Q.load(1n,fact,S.choose(S.bit(Bool.not(fixed)),no,Q.load(1n,sym,go)))

def owner(+lo: Cmp, +hi: Cmp, +sym: Cmp, +local: Bool, +last: Cmp, +fact: Cmp, +fixed: Bool, +own: Bool, +yes: S.Value, +no: S.Value,
           a: G.Covered(Cmp.is_lt(sym),lo,hi), b: G.Covered(Cmp.is_lt(fact),lo,last)) ->
  {stable(Cmp.is_lt(lo),Cmp.is_ge(hi),sym,local,Cmp.is_lt(last),fact,fixed,direct(fact,sym,own,yes,no),no) ==
   Bool.pick(S.Value,Bool.and(K.accepted(Cmp.is_lt(lo),Cmp.is_ge(hi),local,Cmp.is_lt(last),fixed),own),yes,no) : S.Value}:
  match lo hi sym local last fact fixed own:
    case LT{} _ _ _ _ _ _ _: {==}
    case EQ{} EQ{} _ _ _ _ _ _: {==}
    case EQ{} GT{} _ _ _ _ _ _: {==}
    case EQ{} LT{} EQ{} _ _ _ _ _: match a:
    case EQ{} LT{} GT{} _ _ _ _ _: match a:
    case EQ{} LT{} LT{} False{} _ _ _ _: {==}
    case EQ{} LT{} LT{} True{} EQ{} _ _ _: {==}
    case EQ{} LT{} LT{} True{} GT{} _ _ _: {==}
    case EQ{} LT{} LT{} True{} LT{} EQ{} _ _: match b:
    case EQ{} LT{} LT{} True{} LT{} GT{} _ _: match b:
    case EQ{} LT{} LT{} True{} LT{} LT{} False{} _: {==}
    case EQ{} LT{} LT{} True{} LT{} LT{} True{} False{}: {==}
    case EQ{} LT{} LT{} True{} LT{} LT{} True{} True{}: {==}
    case GT{} EQ{} _ _ _ _ _ _: {==}
    case GT{} GT{} _ _ _ _ _ _: {==}
    case GT{} LT{} EQ{} _ _ _ _ _: match a:
    case GT{} LT{} GT{} _ _ _ _ _: match a:
    case GT{} LT{} LT{} False{} _ _ _ _: {==}
    case GT{} LT{} LT{} True{} EQ{} _ _ _: {==}
    case GT{} LT{} LT{} True{} GT{} _ _ _: {==}
    case GT{} LT{} LT{} True{} LT{} EQ{} _ _: match b:
    case GT{} LT{} LT{} True{} LT{} GT{} _ _: match b:
    case GT{} LT{} LT{} True{} LT{} LT{} False{} _: {==}
    case GT{} LT{} LT{} True{} LT{} LT{} True{} False{}: {==}
    case GT{} LT{} LT{} True{} LT{} LT{} True{} True{}: {==}

def member(+order: Cmp, k: Bool, sym: Cmp, left: Cmp, go: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(k),S.choose(S.bit(Cmp.is_ge(sym)),Q.load(1n,order,
    S.choose(S.bit(Bool.not(Cmp.is_ge(left))),no,Q.load(1n,order,go))),no),no)

def node(sign: Cmp, +order: Cmp, name: Bool, sym: Cmp, local: S.Value, +other: S.Value, no: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,Q.load(0n,order,
    S.choose(S.bit(Bool.not(name)),other,S.choose(S.bit(Cmp.is_lt(sym)),other,local)))),no)

def selected(+sign: Cmp, +order: Cmp, +name: Bool, +sym: Cmp, +ok: Bool, +k: Bool, +left: Cmp, +found: S.Value, +go: S.Value, +no: S.Value) ->
  {node(sign,order,name,sym,Bool.pick(S.Value,ok,found,member(order,k,sym,left,go,no)),member(order,k,sym,left,go,no),no) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),no,S.within(Cmp.is_lt(order),
     Bool.pick(S.Value,Bool.and(name,Bool.and(Bool.not(Cmp.is_lt(sym)),ok)),found,
       Bool.pick(S.Value,Bool.and(k,Bool.and(Bool.not(Cmp.is_lt(sym)),Bool.not(Cmp.is_lt(left)))),go,no)))) : S.Value}:
  match sign order name sym ok k left:
    case LT{} _ _ _ _ _ _: {==}
    case EQ{} LT{} True{} LT{} _ True{} _: {==}
    case EQ{} LT{} True{} LT{} _ False{} _: {==}
    case EQ{} LT{} True{} EQ{} True{} _ _: {==}
    case EQ{} LT{} True{} EQ{} False{} True{} LT{}: {==}
    case EQ{} LT{} True{} EQ{} False{} True{} EQ{}: {==}
    case EQ{} LT{} True{} EQ{} False{} True{} GT{}: {==}
    case EQ{} LT{} True{} EQ{} False{} False{} _: {==}
    case EQ{} LT{} True{} GT{} True{} _ _: {==}
    case EQ{} LT{} True{} GT{} False{} True{} LT{}: {==}
    case EQ{} LT{} True{} GT{} False{} True{} EQ{}: {==}
    case EQ{} LT{} True{} GT{} False{} True{} GT{}: {==}
    case EQ{} LT{} True{} GT{} False{} False{} _: {==}
    case EQ{} LT{} False{} LT{} _ True{} _: {==}
    case EQ{} LT{} False{} LT{} _ False{} _: {==}
    case EQ{} LT{} False{} EQ{} _ True{} LT{}: {==}
    case EQ{} LT{} False{} EQ{} _ True{} EQ{}: {==}
    case EQ{} LT{} False{} EQ{} _ True{} GT{}: {==}
    case EQ{} LT{} False{} EQ{} _ False{} _: {==}
    case EQ{} LT{} False{} GT{} _ True{} LT{}: {==}
    case EQ{} LT{} False{} GT{} _ True{} EQ{}: {==}
    case EQ{} LT{} False{} GT{} _ True{} GT{}: {==}
    case EQ{} LT{} False{} GT{} _ False{} _: {==}
    case EQ{} EQ{} _ _ _ _ _: {==}
    case EQ{} GT{} _ _ _ _ _: {==}
    case GT{} LT{} True{} LT{} _ True{} _: {==}
    case GT{} LT{} True{} LT{} _ False{} _: {==}
    case GT{} LT{} True{} EQ{} True{} _ _: {==}
    case GT{} LT{} True{} EQ{} False{} True{} LT{}: {==}
    case GT{} LT{} True{} EQ{} False{} True{} EQ{}: {==}
    case GT{} LT{} True{} EQ{} False{} True{} GT{}: {==}
    case GT{} LT{} True{} EQ{} False{} False{} _: {==}
    case GT{} LT{} True{} GT{} True{} _ _: {==}
    case GT{} LT{} True{} GT{} False{} True{} LT{}: {==}
    case GT{} LT{} True{} GT{} False{} True{} EQ{}: {==}
    case GT{} LT{} True{} GT{} False{} True{} GT{}: {==}
    case GT{} LT{} True{} GT{} False{} False{} _: {==}
    case GT{} LT{} False{} LT{} _ True{} _: {==}
    case GT{} LT{} False{} LT{} _ False{} _: {==}
    case GT{} LT{} False{} EQ{} _ True{} LT{}: {==}
    case GT{} LT{} False{} EQ{} _ True{} EQ{}: {==}
    case GT{} LT{} False{} EQ{} _ True{} GT{}: {==}
    case GT{} LT{} False{} EQ{} _ False{} _: {==}
    case GT{} LT{} False{} GT{} _ True{} LT{}: {==}
    case GT{} LT{} False{} GT{} _ True{} EQ{}: {==}
    case GT{} LT{} False{} GT{} _ True{} GT{}: {==}
    case GT{} LT{} False{} GT{} _ False{} _: {==}
    case GT{} EQ{} _ _ _ _ _: {==}
    case GT{} GT{} _ _ _ _ _: {==}

def root(sign: Cmp, +order: Cmp, name: Bool, sym: Cmp, go: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,S.choose(S.bit(name),Q.load(1n,order,
      S.choose(S.bit(Bool.not(Cmp.is_ge(sym))),no,Q.load(1n,order,go))),no)),no)

def rooted(+sign: Cmp, +order: Cmp, +name: Bool, +sym: Cmp, +ok: Bool, +go: S.Value, +no: S.Value) ->
  {root(sign,order,name,sym,Bool.pick(S.Value,ok,go,no),no) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),no,S.within(Cmp.is_lt(order),
     Bool.pick(S.Value,Bool.and(Bool.and(name,Bool.not(Cmp.is_lt(sym))),ok),go,no))) : S.Value}:
  match sign order name sym ok:
    case LT{} _ _ _ _: {==}
    case EQ{} LT{} True{} LT{} _: {==}
    case EQ{} LT{} True{} EQ{} True{}: {==}
    case EQ{} LT{} True{} EQ{} False{}: {==}
    case EQ{} LT{} True{} GT{} True{}: {==}
    case EQ{} LT{} True{} GT{} False{}: {==}
    case EQ{} LT{} False{} _ _: {==}
    case EQ{} EQ{} _ _ _: {==}
    case EQ{} GT{} _ _ _: {==}
    case GT{} LT{} True{} LT{} _: {==}
    case GT{} LT{} True{} EQ{} True{}: {==}
    case GT{} LT{} True{} EQ{} False{}: {==}
    case GT{} LT{} True{} GT{} True{}: {==}
    case GT{} LT{} True{} GT{} False{}: {==}
    case GT{} LT{} False{} _ _: {==}
    case GT{} EQ{} _ _ _: {==}
    case GT{} GT{} _ _ _: {==}

def kind(sign: Cmp, +order: Cmp, +ref: Bool, +key: Nat, +field: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,K.hit(key,S.word(field),S.bit(ref))),
    K.hit(key,S.word(field),S.bit(False{})))

def typed(+sign: Cmp, +order: Cmp, +ref: Bool, +key: Nat, +field: Nat) ->
  {kind(sign,order,ref,key,field) == K.reference(Cmp.is_lt(sign),Cmp.is_lt(order),ref,key,field) : S.Value}:
  match sign order:
    case LT{} _: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

# One dereference, before the caller continues with its result.
def loaded(+order: Cmp, a: Bool, b: Bool, +stop: S.Value, again: S.Value) -> S.Value:
  Q.load(1n,order,S.choose(S.bit(a),Q.load(1n,order,
    S.choose(S.bit(Bool.not(b)),stop,Q.load(1n,order,again))),stop))

def visit(sign: Cmp, +order: Cmp, a: Bool, b: Bool, +stop: S.Value, again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),loaded(order,a,b,stop,again),stop)

def moved(f: @+i:Nat -> S.Value, +sign: Cmp, +order: Cmp, +a: Bool, +b: Bool, +i: Nat, +v: S.Value, +w: S.Value, ok: {v == K.then(w,f) : S.Value}) ->
  {visit(sign,order,a,b,f(i),v) ==
   K.then(Bool.pick(S.Value,Cmp.is_lt(sign),S.word(i),S.within(Cmp.is_lt(order),Bool.pick(S.Value,Bool.and(a,b),w,S.word(i)))),f) : S.Value}:
  match sign order a b:
    case LT{} _ _ _: {==}
    case EQ{} LT{} True{} True{}: ok
    case EQ{} LT{} True{} False{}: {==}
    case EQ{} LT{} False{} _: {==}
    case EQ{} EQ{} _ _: {==}
    case EQ{} GT{} _ _: {==}
    case GT{} LT{} True{} True{}: ok
    case GT{} LT{} True{} False{}: {==}
    case GT{} LT{} False{} _: {==}
    case GT{} EQ{} _ _: {==}
    case GT{} GT{} _ _: {==}
