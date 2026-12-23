import Base
import ./ByteCursor.bend as B
import ./ByteWord.bend as N
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# The emitted four-byte read. Every load repeats an unsigned bounds
# check at its own wrapping sum, and the store follows the last load.
def loads(+v: Nat, +one: Nat, +two: Nat, +three: Nat, +four: Nat,
          +a: Cmp, +b: Cmp, +c: Cmp, +d: Cmp) -> S.Value:
  Q.load(1n,a,Q.load(1n,b,Q.load(1n,c,Q.load(1n,d,N.out(B.four(one,two,three,four),True{},S.sum(64n,v,4n))))))

def machine(+xs: List<&2, Nat>, +v: Nat, +end: Cmp) -> S.Value:
  +n = S.count(xs)
  +i = S.sum(64n,v,1n)
  +j = S.sum(64n,v,2n)
  +k = S.sum(64n,v,3n)
  S.choose(S.bit(Cmp.is_le(end)),
    loads(v,W.byte(xs,v),W.byte(xs,i),W.byte(xs,j),W.byte(xs,k),
      Nat.cmp(v,n),Nat.cmp(i,n),Nat.cmp(j,n),Nat.cmp(k,n)),N.out(0n,False{},v))

def access(order: Cmp, x: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(order)),S.word(x),S.Fault{})

def source(+v: Nat, +end: Cmp, +m: Nat, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_gt(end)),N.out(0n,False{},v),
    S.bind(B.merged(S.Modulo{m},a,b,c,d),+x =>
      S.apply(~S.pair,S.apply(~S.pair,x,S.bit(True{})),S.word(S.sum(64n,v,4n)))))

def reads(+v: Nat, +m: Nat, +p: Nat, +q: Nat, +r: Nat, +s: Nat, +a: Cmp, +b: Cmp, +c: Cmp, +d: Cmp) ->
  {loads(v,p,q,r,s,a,b,c,d) ==
    source(v,LT{},m,access(a,p),access(b,q),access(c,r),access(d,s)) : S.Value}:
  match a b c d:
    case LT{} LT{} LT{} LT{}: {==}
    case LT{} LT{} LT{} EQ{}: {==}
    case LT{} LT{} LT{} GT{}: {==}
    case LT{} LT{} EQ{} _: {==}
    case LT{} LT{} GT{} _: {==}
    case LT{} EQ{} _ _: {==}
    case LT{} GT{} _ _: {==}
    case EQ{} _ _ _: {==}
    case GT{} _ _ _: {==}

def agree(+v: Nat, +m: Nat, +end: Cmp, +p: Nat, +q: Nat, +r: Nat, +s: Nat, +a: Cmp, +b: Cmp, +c: Cmp, +d: Cmp) ->
  {S.choose(S.bit(Cmp.is_le(end)),loads(v,p,q,r,s,a,b,c,d),N.out(0n,False{},v)) ==
    source(v,end,m,access(a,p),access(b,q),access(c,r),access(d,s)) : S.Value}:
  match end:
    case LT{}: reads(v,m,p,q,r,s,a,b,c,d)
    case EQ{}: reads(v,m,p,q,r,s,a,b,c,d)
    case GT{}: {==}

def execution(+xs: List<&2, Nat>, +v: Nat, +m: Nat) ->
  {machine(xs,v,Z.compare(S.sum(64n,v,4n),S.count(xs))) ==
    source(v,Z.compare(S.sum(64n,v,4n),S.count(xs)),m,B.loaded(xs,v),B.loaded(xs,S.sum(64n,v,1n)),
      B.loaded(xs,S.sum(64n,v,2n)),B.loaded(xs,S.sum(64n,v,3n))) : S.Value}:
  +n = S.count(xs)
  +end = Z.compare(S.sum(64n,v,4n),n)
  +i = S.sum(64n,v,1n)
  +j = S.sum(64n,v,2n)
  +k = S.sum(64n,v,3n)
  +a = W.byte(xs,v)
  +x = W.byte(xs,i)
  +y = W.byte(xs,j)
  +z = W.byte(xs,k)
  +out = machine(xs,v,end)
  %Equal.sym(S.Value,B.loaded(xs,v),access(Nat.cmp(v,n),a),B.fetched(xs,v)) :
    {out == source(v,end,m,_,B.loaded(xs,i),B.loaded(xs,j),B.loaded(xs,k)) : S.Value}
  %Equal.sym(S.Value,B.loaded(xs,i),access(Nat.cmp(i,n),x),B.fetched(xs,i)) :
    {out == source(v,end,m,access(Nat.cmp(v,n),a),_,B.loaded(xs,j),B.loaded(xs,k)) : S.Value}
  %Equal.sym(S.Value,B.loaded(xs,j),access(Nat.cmp(j,n),y),B.fetched(xs,j)) :
    {out == source(v,end,m,access(Nat.cmp(v,n),a),access(Nat.cmp(i,n),x),_,B.loaded(xs,k)) : S.Value}
  %Equal.sym(S.Value,B.loaded(xs,k),access(Nat.cmp(k,n),z),B.fetched(xs,k)) :
    {out == source(v,end,m,access(Nat.cmp(v,n),a),access(Nat.cmp(i,n),x),access(Nat.cmp(j,n),y),_) : S.Value}
  agree(v,m,end,a,x,y,z,Nat.cmp(v,n),Nat.cmp(i,n),Nat.cmp(j,n),Nat.cmp(k,n))

def modeled(+xs: List<&2, Nat>, +v: Nat, +m: Nat) -> S.Value:
  source(v,Z.compare(S.sum(64n,v,4n),S.count(xs)),m,B.loaded(xs,v),B.loaded(xs,S.sum(64n,v,1n)),
    B.loaded(xs,S.sum(64n,v,2n)),B.loaded(xs,S.sum(64n,v,3n)))

# An inlined read continues with the four-byte value or with the miss.
def continued(+a: Cmp, +b: Cmp, +c: Cmp, +d: Cmp, value: S.Value) -> S.Value:
  Q.load(1n,a,Q.load(1n,b,Q.load(1n,c,Q.load(1n,d,value))))

def inlined(+xs: List<&2, Nat>, +v: Nat, hit: Nat -> S.Value, miss: S.Value) -> S.Value:
  +n = S.count(xs)
  +i = S.sum(64n,v,1n)
  +j = S.sum(64n,v,2n)
  +k = S.sum(64n,v,3n)
  S.choose(S.bit(Cmp.is_le(Z.compare(S.sum(64n,v,4n),n))),
    continued(Nat.cmp(v,n),Nat.cmp(i,n),Nat.cmp(j,n),Nat.cmp(k,n),
      hit(B.four(W.byte(xs,v),W.byte(xs,i),W.byte(xs,j),W.byte(xs,k)))),miss)

def passed(-k: S.Value -> S.Value, +v: Nat, +x: Nat, -hit: S.Value, +a: Cmp, +b: Cmp, +c: Cmp, +d: Cmp,
           stop: {S.Fault{} == k(S.Fault{}) : S.Value},
           good: {hit == k(N.out(x,True{},S.sum(64n,v,4n))) : S.Value}) ->
  {continued(a,b,c,d,hit) == k(continued(a,b,c,d,N.out(x,True{},S.sum(64n,v,4n)))) : S.Value}:
  match a b c d:
    case LT{} LT{} LT{} LT{}: good
    case LT{} LT{} LT{} EQ{}: stop
    case LT{} LT{} LT{} GT{}: stop
    case LT{} LT{} EQ{} _: stop
    case LT{} LT{} GT{} _: stop
    case LT{} EQ{} _ _: stop
    case LT{} GT{} _ _: stop
    case EQ{} _ _ _: stop
    case GT{} _ _ _: stop

def chosen(-k: S.Value -> S.Value, +end: Cmp, -yes: S.Value, -no: S.Value, -hit: S.Value, -miss: S.Value,
           good: {hit == k(yes) : S.Value}, bad: {miss == k(no) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_le(end)),hit,miss) == k(S.choose(S.bit(Cmp.is_le(end)),yes,no)) : S.Value}:
  match end:
    case LT{}: good
    case EQ{}: good
    case GT{}: bad

# Any strict continuation of the source read runs after the emitted read.
def follow(-k: S.Value -> S.Value, -hit: Nat -> S.Value, -miss: S.Value, +xs: List<&2, Nat>, +v: Nat, +m: Nat,
           stop: {S.Fault{} == k(S.Fault{}) : S.Value},
           good: @+x: Nat -> {hit(x) == k(N.out(x,True{},S.sum(64n,v,4n))) : S.Value},
           bad: {miss == k(N.out(0n,False{},v)) : S.Value}) ->
  {inlined(xs,v,hit,miss) == k(modeled(xs,v,m)) : S.Value}:
  +n = S.count(xs)
  +i = S.sum(64n,v,1n)
  +j = S.sum(64n,v,2n)
  +l = S.sum(64n,v,3n)
  +end = Z.compare(S.sum(64n,v,4n),n)
  +x = B.four(W.byte(xs,v),W.byte(xs,i),W.byte(xs,j),W.byte(xs,l))
  %execution(xs,v,m) : {inlined(xs,v,hit,miss) == k(_) : S.Value}
  chosen(k,end,continued(Nat.cmp(v,n),Nat.cmp(i,n),Nat.cmp(j,n),Nat.cmp(l,n),N.out(x,True{},S.sum(64n,v,4n))),
    N.out(0n,False{},v),continued(Nat.cmp(v,n),Nat.cmp(i,n),Nat.cmp(j,n),Nat.cmp(l,n),hit(x)),miss,
    passed(k,v,x,hit(x),Nat.cmp(v,n),Nat.cmp(i,n),Nat.cmp(j,n),Nat.cmp(l,n),stop,good(x)),bad)
