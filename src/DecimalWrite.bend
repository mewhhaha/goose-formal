import Base
import ./Bits.bend as B
import ./Binding.bend as I
import ./Bounds.bend as A
import ./Complement.bend as C
import ./ConstantWrap.bend as W
import ./Decimal.bend as N
import ./DecimalCapacity.bend as K
import ./DecimalLoop.bend as D
import ./Division.bend as V
import ./Grid.bend as G
import ./LebWrite.bend as E
import ./Positive.bend as P
import ./ProbeTable.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z

def nothing(k: Nat,+zs: List<&2,Nat>) -> {S.decimal(k,0n,zs) == zs : List<&2,Nat>}:
  match k:
    case 0n: {==}
    case 1n+j: {==}

# Every u64 fits in twenty digits.
def text(x: Nat) -> List<&2,Nat>:
  S.digits_of(20n,x)

# One continuing turn of the source loop, in its evaluation order.
def fill(+data: S.Value,+i: S.Value,+rest: S.Value) -> S.Value:
  S.bind(S.apply(~S.store_byte,data,S.apply(~S.pair,i,
      S.apply(~S.checked_narrow,S.word(8n),S.binary(S.WrapAdd{64n},S.Exact{},S.word(48n),
        S.binary(S.UnsignedDiv{True{}},S.Exact{},rest,S.word(10n)))))),
    +next => S.bind(S.binary(S.UnsignedDiv{False{}},S.Exact{},rest,S.word(10n)),
    +q => S.apply(~S.pair,next,S.apply(~S.pair,i,q))))

def turn(+data: S.Value,+at: S.Value,+rest: S.Value) -> S.Value:
  S.bind(W.minus(at,S.Exact{}),+i => fill(data,i,rest))

def step(+out: S.Value,+data: S.Value,+state: S.Value) -> S.Value:
  S.bind(S.first(state),+at => S.bind(S.second(state),+rest =>
    S.choose(S.binary(S.Gt{},S.Exact{},rest,S.word(0n)),turn(data,at,rest),
      S.apply(~S.splice,out,S.apply(~S.suffix,data,at)))))

def run(n: Nat,+out: S.Value,+data: S.Value,+state: S.Value) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+i: S.resume(step(out,data,state),+a => +b => run(i,out,a,b))

def rest(k: Nat,+zs: List<&2,Nat>) ->
  {S.drop_bytes(k,D.pad(k,zs)) == zs : List<&2,Nat>}:
  match k:
    case 0n: {==}
    case 1n+i: rest(i,zs)

def inside(k: Nat,+zs: List<&2,Nat>) ->
  {Nat.is_le(k,S.count(D.pad(k,zs))) == True{} : Bool}:
  match k zs:
    case 0n Nil{}: {==}
    case 0n b <> t: {==}
    case 1n+i _: inside(i,zs)

def finish(+k: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+zs: List<&2,Nat>) ->
  {S.apply(~S.splice,S.Good{S.Buffer{xs,ys}},S.apply(~S.suffix,S.buffer(D.pad(k,zs)),S.word(k))) ==
   S.Good{S.Buffer{xs,S.concat(ys,zs)}} : S.Value}:
  +out : S.Value = S.Good{S.Buffer{xs,ys}}
  %Equal.sym(Bool,Nat.is_le(k,S.count(D.pad(k,zs))),True{},inside(k,zs)) :
    {S.apply(~S.splice,out,S.within(_,S.Good{S.Buffer{[],S.drop_bytes(k,D.pad(k,zs))}})) ==
     S.Good{S.Buffer{xs,S.concat(ys,zs)}} : S.Value}
  %Equal.sym(List<&2,Nat>,S.drop_bytes(k,D.pad(k,zs)),zs,rest(k,zs)) :
    {S.apply(~S.splice,out,S.Good{S.Buffer{[],_}}) == S.Good{S.Buffer{xs,S.concat(ys,zs)}} : S.Value}
  {==}

# Keep the width a sum. Its power would otherwise expand in unary.
def clear(+extra: Nat,+k: Nat,+x: Nat,small: Z.Below(x,Z.weight(k))) ->
  {Z.high(Nat.add(extra,k),x) == False{} : Bool}:
  T.sign(Nat.add(extra,k),x,P.widen(extra,k,x,small))

# Leave the position abstract in every statement below. Otherwise even
# comparing two types can run its 64-bit range test.
def down(+at: Nat,+j: Nat,small: Z.Below(1n+j,Z.weight(6n)),eq: {1n+j == at : Nat}) ->
  {W.minus(S.word(at),S.Exact{}) == S.word(j) : S.Value}:
  %eq : {W.minus(S.word(_),S.Exact{}) == S.word(j) : S.Value}
  W.down(j,clear(57n,6n,1n+j,small))

# Rewrite an abstract position. A concrete one would run the 64-bit test.
def moved(+data: S.Value,+at: S.Value,+rest: S.Value,+i: S.Atom,
          eq: {W.minus(at,S.Exact{}) == S.Good{i} : S.Value}) ->
  {turn(data,at,rest) == fill(data,S.Good{i},rest) : S.Value}:
  %Equal.sym(S.Value,W.minus(at,S.Exact{}),S.Good{i},eq) :
    {S.bind(_,+v => fill(data,v,rest)) == fill(data,S.Good{i},rest) : S.Value}
  {==}

def store(j: Nat,data: S.Value,+q: Nat) -> S.Value:
  S.bind(data,+next => S.apply(~S.pair,next,S.pair(S.Word{j},S.Word{q})))

def after(+j: Nat,+y: Nat,+zs: List<&2,Nat>) -> S.Value:
  S.Good{S.Pair{S.Buffer{D.pad(j,Nat.add(48n,Nat.mod(1n+y,10n)) <> zs),[]},S.Pair{S.Word{j},S.Word{Nat.div(1n+y,10n)}}}}

def stored(+j: Nat,+y: Nat,+zs: List<&2,Nat>,digit: Z.Below(Nat.mod(1n+y,10n),10n)) ->
  {fill(S.buffer(D.pad(1n+j,zs)),S.Good{S.Word{j}},S.word(1n+y)) == after(j,y,zs) : S.Value}:
  +data = S.buffer(D.pad(1n+j,zs))
  +r = Nat.mod(1n+y,10n)
  %Equal.sym(S.Value,D.write(data,j,D.digit(False{},r)),S.buffer(D.pad(j,Nat.add(48n,r) <> zs)),
      D.store(j,zs,r,False{},digit)) : {store(j,_,Nat.div(1n+y,10n)) == after(j,y,zs) : S.Value}
  {==}

def opened(+n: Nat,+out: S.Value,+data: S.Value,+at: S.Atom,+y: Nat,+v: S.Value,
           eq: {turn(data,S.Good{at},S.word(1n+y)) == v : S.Value}) ->
  {run(1n+n,out,data,S.Good{S.Pair{at,S.Word{1n+y}}}) == S.resume(v,+a => +b => run(n,out,a,b)) : S.Value}:
  %eq : {run(1n+n,out,data,S.Good{S.Pair{at,S.Word{1n+y}}}) == S.resume(_,+a => +b => run(n,out,a,b)) : S.Value}
  {==}

# Compose while the position is abstract.
def turned(+n: Nat,+out: S.Value,+data: S.Value,+at: S.Atom,+i: S.Atom,+y: Nat,+next: S.Atom,+carried: S.Atom,
           +answer: S.Value,
           down: {W.minus(S.Good{at},S.Exact{}) == S.Good{i} : S.Value},
           put: {fill(data,S.Good{i},S.word(1n+y)) == S.Good{S.Pair{next,carried}} : S.Value},
           rest: {run(n,out,S.Good{next},S.Good{carried}) == answer : S.Value}) ->
  {run(1n+n,out,data,S.Good{S.Pair{at,S.Word{1n+y}}}) == answer : S.Value}:
  +here = run(1n+n,out,data,S.Good{S.Pair{at,S.Word{1n+y}}})
  Equal.trans(S.Value,here,run(n,out,S.Good{next},S.Good{carried}),answer,
    opened(n,out,data,at,y,S.Good{S.Pair{next,carried}},
      Equal.trans(S.Value,turn(data,S.Good{at},S.word(1n+y)),fill(data,S.Good{i},S.word(1n+y)),S.Good{S.Pair{next,carried}},
        moved(data,S.Good{at},S.word(1n+y),i,down),put)),rest)

def goal(+k: Nat,+at: Nat,+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+zs: List<&2,Nat>) -> Type:
  {run(1n+k,S.Good{S.Buffer{xs,ys}},S.Good{S.Buffer{D.pad(k,zs),[]}},S.Good{S.Pair{S.Word{at},S.Word{x}}}) ==
   S.Good{S.Buffer{xs,S.concat(ys,S.decimal(k,x,zs))}} : S.Value}

def again(+j: Nat,+at: Nat,+y: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+zs: List<&2,Nat>,
          eq: {1n+j == at : Nat},small: Z.Below(1n+j,Z.weight(6n)),
          fits: Z.Below(Nat.div(1n+y,10n),K.power(j,10n)) & Z.Below(Nat.mod(1n+y,10n),10n),
          ih: Z.Below(Nat.div(1n+y,10n),K.power(j,10n)) ->
            goal(j,j,Nat.div(1n+y,10n),xs,ys,Nat.add(48n,Nat.mod(1n+y,10n)) <> zs)) ->
  goal(1n+j,at,1n+y,xs,ys,zs):
  (bound,digit) = fits
  turned(1n+j,S.Good{S.Buffer{xs,ys}},S.Good{S.Buffer{D.pad(1n+j,zs),[]}},S.Word{at},S.Word{j},y,
    S.Buffer{D.pad(j,Nat.add(48n,Nat.mod(1n+y,10n)) <> zs),[]},S.Pair{S.Word{j},S.Word{Nat.div(1n+y,10n)}},
    S.Good{S.Buffer{xs,S.concat(ys,S.decimal(j,Nat.div(1n+y,10n),Nat.add(48n,Nat.mod(1n+y,10n)) <> zs))}},
    down(at,j,small,eq),stored(j,y,zs,digit),ih(bound))

def ended(+k: Nat,+at: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+zs: List<&2,Nat>,eq: {k == at : Nat}) ->
  goal(k,at,0n,xs,ys,zs):
  +out : S.Value = S.Good{S.Buffer{xs,ys}}
  %eq : goal(k,_,0n,xs,ys,zs)
  %Equal.sym(List<&2,Nat>,S.decimal(k,0n,zs),zs,nothing(k,zs)) :
    {run(1n+k,out,S.Good{S.Buffer{D.pad(k,zs),[]}},S.Good{S.Pair{S.Word{k},S.Word{0n}}}) ==
     S.Good{S.Buffer{xs,S.concat(ys,_)}} : S.Value}
  %Equal.sym(S.Value,S.apply(~S.splice,out,S.apply(~S.suffix,S.buffer(D.pad(k,zs)),S.word(k))),
      S.Good{S.Buffer{xs,S.concat(ys,zs)}},finish(k,xs,ys,zs)) :
    {S.resume(_,+a => +b => run(k,out,a,b)) == S.Good{S.Buffer{xs,S.concat(ys,zs)}} : S.Value}
  {==}

law loop:
  for +k: Nat
  for +at: Nat
  for +x: Nat
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +zs: List<&2,Nat>
  for eq: {k == at : Nat}
  for small: Z.Below(k,Z.weight(6n)) & Z.Below(k,Z.weight(6n))
  for bound: Z.Below(x,K.power(k,10n))
  goal(k,at,x,xs,ys,zs)

def loop(k,at,x,xs,ys,zs,eq,small,bound):
  match k x:
    case +i 0n: ended(i,at,xs,ys,zs,eq)
    case 0n 1n++y: G.absurd(goal(0n,at,1n+y,xs,ys,zs),G.never(y,bound))
    case 1n++j 1n++y:
      (here,later) = small
      again(j,at,y,xs,ys,zs,eq,here,
        N.places(9n,K.power(j,10n),1n+y,Nat.div(1n+y,10n),Nat.mod(1n+y,10n),bound,V.magnitude(1n+y,9n)),
        p => loop(j,j,Nat.div(1n+y,10n),xs,ys,Nat.add(48n,Nat.mod(1n+y,10n)) <> zs,{==},C.twice(j,Z.weight(6n),A.weaken(j,63n,later)),p))

# The scratch array starts zeroed and the position starts at its length.
def suffix(+out: S.Value,+value: S.Value) -> S.Value:
  S.bind(S.buffer(S.zero_rows(20n)),+data => S.bind(S.length(data),+at => S.bind(value,
    +rest => S.bind(S.apply(~S.pair,at,rest),+carried => run(21n,out,data,carried)))))

def one(out: S.Value,value: S.Value) -> S.Value:
  S.apply(~S.push,out,S.apply(~S.checked_narrow,S.word(8n),
    S.binary(S.WrapAdd{64n},S.Exact{},S.word(48n),value)))

def number(+out: S.Value,+value: S.Value) -> S.Value:
  S.seq(out,S.seq(value,S.choose(S.binary(S.Lt{},S.Exact{},value,S.word(10n)),
    one(out,value),suffix(out,value))))

def long(+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,fit: Z.Below(x,Z.weight(64n))) ->
  {suffix(S.Good{S.Buffer{xs,ys}},S.word(x)) == S.Good{S.Buffer{xs,S.concat(ys,S.decimal(20n,x,[]))}} : S.Value}:
  loop(20n,20n,x,xs,ys,[],{==},(Unit{},Unit{}),K.capacity(x,fit))

def single(+b: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>) ->
  {S.Good{S.Buffer{xs,S.append(ys,b)}} == S.Good{S.Buffer{xs,S.concat(ys,[b])}} : S.Value}:
  %E.last(ys,b) : {S.Good{S.Buffer{xs,S.append(ys,b)}} == S.Good{S.Buffer{xs,_}} : S.Value}
  {==}

def nonnegative(r: Nat) -> {Nat.is_lt(r,0n) == False{} : Bool}:
  match r:
    case 0n: {==}
    case 1n+_: {==}

def small(+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,eq: {Nat.is_lt(x,10n) == True{} : Bool}) ->
  {one(S.Good{S.Buffer{xs,ys}},S.word(x)) == S.Good{S.Buffer{xs,S.concat(ys,text(x))}} : S.Value}:
  match x:
    case 0n: single(48n,xs,ys)
    case 1n: single(49n,xs,ys)
    case 2n: single(50n,xs,ys)
    case 3n: single(51n,xs,ys)
    case 4n: single(52n,xs,ys)
    case 5n: single(53n,xs,ys)
    case 6n: single(54n,xs,ys)
    case 7n: single(55n,xs,ys)
    case 8n: single(56n,xs,ys)
    case 9n: single(57n,xs,ys)
    case 10n++r:
      I.impossible({one(S.Good{S.Buffer{xs,ys}},S.word(10n+r)) == S.Good{S.Buffer{xs,S.concat(ys,text(10n+r))}} : S.Value},
        Equal.trans(Bool,True{},Nat.is_lt(r,0n),False{},Equal.sym(Bool,Nat.is_lt(r,0n),True{},eq),nonnegative(r)))

# Rendering agrees with the text of every word except zero.
def same(+x: Nat,eq: {Nat.is_lt(x,10n) == False{} : Bool}) -> {S.decimal(20n,x,[]) == text(x) : List<&2,Nat>}:
  match x:
    case 0n: I.impossible({S.decimal(20n,0n,[]) == text(0n) : List<&2,Nat>},eq)
    case 1n+y: {==}

def arms(+b: Bool,+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,eq: {Nat.is_lt(x,10n) == b : Bool},
         rest: {suffix(S.Good{S.Buffer{xs,ys}},S.word(x)) == S.Good{S.Buffer{xs,S.concat(ys,S.decimal(20n,x,[]))}} : S.Value}) ->
  {S.choose(S.bit(b),one(S.Good{S.Buffer{xs,ys}},S.word(x)),suffix(S.Good{S.Buffer{xs,ys}},S.word(x))) ==
   S.Good{S.Buffer{xs,S.concat(ys,text(x))}} : S.Value}:
  match b:
    case True{}: small(x,xs,ys,eq)
    case False{}:
      %same(x,eq) : {suffix(S.Good{S.Buffer{xs,ys}},S.word(x)) == S.Good{S.Buffer{xs,S.concat(ys,_)}} : S.Value}
      rest

# Rewrite the comparison while the word is abstract. Splitting the word
# instead would unroll the loop and expand its 64-bit bound.
def cases(+b: Bool,+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,eq: {Nat.is_lt(x,10n) == b : Bool} & {Nat.is_lt(x,10n) == b : Bool},
          rest: {suffix(S.Good{S.Buffer{xs,ys}},S.word(x)) == S.Good{S.Buffer{xs,S.concat(ys,S.decimal(20n,x,[]))}} : S.Value}) ->
  {number(S.Good{S.Buffer{xs,ys}},S.word(x)) == S.Good{S.Buffer{xs,S.concat(ys,text(x))}} : S.Value}:
  (p,q) = eq
  +out : S.Value = S.Good{S.Buffer{xs,ys}}
  +answer : S.Value = S.Good{S.Buffer{xs,S.concat(ys,text(x))}}
  %Equal.sym(Bool,Nat.is_lt(x,10n),b,p) :
    {S.choose(S.bit(_),one(out,S.word(x)),suffix(out,S.word(x))) == answer : S.Value}
  arms(b,x,xs,ys,q,rest)

law integer:
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +x: Nat
  for fit: Z.Below(x,Z.weight(64n))
  {number(S.Good{S.Buffer{xs,ys}},S.word(x)) == S.Good{S.Buffer{xs,S.concat(ys,text(x))}} : S.Value}

def integer(xs,ys,x,fit):
  cases(Nat.is_lt(x,10n),x,xs,ys,({==},{==}),long(x,xs,ys,fit))

# Reading the output in base ten gives the word. Zero is a single digit,
# and any other output starts with a nonzero one. There is just one such text.
def Leading(x: Nat,bytes: List<&2,Nat>) -> Type:
  match x:
    case 0n: {bytes == [48n] : List<&2,Nat>}
    case 1n+y: D.Lead(0n,bytes)

def Canonical(+n: Nat,+x: Nat,+total: Nat,+bytes: List<&2,Nat>) -> Type:
  G.Le(S.count(bytes),n) & Leading(x,bytes) & D.Reads(0n,bytes,total)

def reflexive(n: Nat) -> G.Le(n,n):
  match n:
    case 0n: Unit{}
    case 1n+i: reflexive(i)

def after_prefix(k: Nat,+c: Nat) -> G.Le(c,Nat.add(k,c)):
  match k:
    case 0n: reflexive(c)
    case 1n++i: A.weaken(c,1n+Nat.add(i,c),after_prefix(i,c))

def size(+k: Nat,+c: Nat,+n: Nat,eq: {Nat.add(k,c) == n : Nat}) -> G.Le(c,n):
  %eq : G.Le(c,_)
  after_prefix(k,c)

def closed(+k: Nat,+zs: List<&2,Nat>,+n: Nat,+y: Nat,+total: Nat,inv: D.Invariant(k,0n,zs,n,total)) ->
  Canonical(n,1n+y,total,zs):
  (length,read) = inv
  (size(k,S.count(zs),n,length),read)

def descend(+j: Nat,+z: Nat,+zs: List<&2,Nat>,+n: Nat,+y: Nat,+total: Nat,
            fits: Z.Below(Nat.div(1n+z,10n),K.power(j,10n)) & Z.Below(Nat.mod(1n+z,10n),10n),
            inv: D.Invariant(1n+j,1n+z,zs,n,total),
            ih: Z.Below(Nat.div(1n+z,10n),K.power(j,10n)) ->
              D.Invariant(j,Nat.div(1n+z,10n),Nat.add(48n,Nat.mod(1n+z,10n)) <> zs,n,total) ->
              Canonical(n,1n+y,total,S.decimal(j,Nat.div(1n+z,10n),Nat.add(48n,Nat.mod(1n+z,10n)) <> zs))) ->
  Canonical(n,1n+y,total,S.decimal(1n+j,1n+z,zs)):
  (bound,digit) = fits
  ih(bound,D.rotate(j,z,Nat.div(1n+z,10n),Nat.mod(1n+z,10n),zs,n,total,inv,V.magnitude(1n+z,9n)))

def canonical(+k: Nat,+x: Nat,+zs: List<&2,Nat>,+n: Nat,+y: Nat,+total: Nat,
              bound: Z.Below(x,K.power(k,10n)),inv: D.Invariant(k,x,zs,n,total)) ->
  Canonical(n,1n+y,total,S.decimal(k,x,zs)):
  match k x:
    case +i 0n:
      %Equal.sym(List<&2,Nat>,S.decimal(i,0n,zs),zs,nothing(i,zs)) : Canonical(n,1n+y,total,_)
      closed(i,zs,n,y,total,inv)
    case 0n 1n++z: G.absurd(Canonical(n,1n+y,total,zs),G.never(z,bound))
    case 1n++j 1n++z:
      descend(j,z,zs,n,y,total,
        N.places(9n,K.power(j,10n),1n+z,Nat.div(1n+z,10n),Nat.mod(1n+z,10n),bound,V.magnitude(1n+z,9n)),inv,
        p => q => canonical(j,Nat.div(1n+z,10n),Nat.add(48n,Nat.mod(1n+z,10n)) <> zs,n,y,total,p,q))

def zero_suffix(n: Nat) -> {Nat.add(n,0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n++i:
      %zero_suffix(i) : {1n+Nat.add(i,0n) == 1n+_ : Nat}
      {==}

# Match the word while its budget is abstract, as for the loop.
def spelled(+i: Nat,+x: Nat,bound: Z.Below(x,K.power(1n+i,10n))) ->
  Canonical(1n+i,x,x,S.digits_of(1n+i,x)):
  match x:
    case 0n: (Unit{},({==},(Unit{},(Unit{},{==}))))
    case 1n++y: canonical(1n+i,1n+y,[],1n+i,y,1n+y,bound,(zero_suffix(1n+i),(Unit{},{==})))

law canon:
  for +x: Nat
  for fit: Z.Below(x,Z.weight(64n))
  Canonical(20n,x,x,text(x))

def canon(x,fit):
  spelled(19n,x,K.capacity(x,fit))

# Each remaining division can contribute at most one byte.
def count(k: Nat,x: Nat,+zs: List<&2,Nat>) ->
  G.Le(S.count(S.decimal(k,x,zs)),Nat.add(k,S.count(zs))):
  match k x:
    case +n 0n:
      %Equal.sym(List<&2,Nat>,S.decimal(n,0n,zs),zs,nothing(n,zs)) :
        G.Le(S.count(_),Nat.add(n,S.count(zs)))
      after_prefix(n,S.count(zs))
    case 0n 1n+y: reflexive(S.count(zs))
    case 1n++n 1n++y:
      %A.right_succ(n,S.count(zs)) :
        G.Le(S.count(S.decimal(n,Nat.div(1n+y,10n),Nat.add(48n,Nat.mod(1n+y,10n)) <> zs)),_)
      count(n,Nat.div(1n+y,10n),Nat.add(48n,Nat.mod(1n+y,10n)) <> zs)

# Even zero takes one byte. For a nonzero input this is the first
# digit produced by the loop, wherever the other divisions stop.
def retained(k: Nat,x: Nat,+b: Nat,+zs: List<&2,Nat>) ->
  G.Le(1n,S.count(S.decimal(k,x,b <> zs))):
  match k x:
    case 0n 0n: Unit{}
    case 1n+_ 0n: Unit{}
    case 0n 1n+_: Unit{}
    case 1n+j 1n++y:
      retained(j,Nat.div(1n+y,10n),Nat.add(48n,Nat.mod(1n+y,10n)),b <> zs)

def positive(+x: Nat) -> G.Le(1n,S.count(text(x))):
  match x:
    case 0n: Unit{}
    case 1n++y: retained(19n,Nat.div(1n+y,10n),Nat.add(48n,Nat.mod(1n+y,10n)),[])

def below(+x: Nat,+cap: Nat,fit: G.Le(S.count(text(x)),cap)) ->
  G.Le(S.count(S.decimal(20n,x,[])),cap):
  match x:
    case 0n: Unit{}
    case 1n+y: fit

def bound(+x: Nat) -> G.Le(S.count(text(x)),20n):
  match x:
    case 0n: Unit{}
    case 1n++y: count(20n,1n+y,[])

# A known magnitude limit may be tighter than the loop fuel.
def quotient(+j: Nat,+z: Nat,both: Z.Below(Nat.div(1n+z,10n),K.power(j,10n)) & Z.Below(Nat.mod(1n+z,10n),10n)) ->
  Z.Below(Nat.div(1n+z,10n),K.power(j,10n)):
  (fits,_) = both
  fits

def limited(+k: Nat,+x: Nat,+zs: List<&2,Nat>,fit: Z.Below(x,K.power(k,10n))) ->
  G.Le(S.count(S.decimal(1n+k,x,zs)),Nat.add(k,S.count(zs))):
  match k x:
    case +j 0n: after_prefix(j,S.count(zs))
    case 0n 1n++z: G.absurd(G.Le(S.count(S.decimal(1n,1n+z,zs)),S.count(zs)),G.never(z,fit))
    case 1n++j 1n++z:
      %A.right_succ(j,S.count(zs)) :
        G.Le(S.count(S.decimal(1n+j,Nat.div(1n+z,10n),Nat.add(48n,Nat.mod(1n+z,10n)) <> zs)),_)
      limited(j,Nat.div(1n+z,10n),Nat.add(48n,Nat.mod(1n+z,10n)) <> zs,
        quotient(j,z,N.places(9n,K.power(j,10n),1n+z,Nat.div(1n+z,10n),Nat.mod(1n+z,10n),fit,V.magnitude(1n+z,9n))))
