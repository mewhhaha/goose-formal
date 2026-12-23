import Base
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Decimal.bend as D
import ./DecimalCapacity.bend as K
import ./Division.bend as V
import ./Goose.bend as L
import ./Residue.bend as R
import ./Grid.bend as G
import ./Product.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z

# The output of the scratch loop is (start, entire byte array). The
# as-yet unwritten prefix has length start and is still zero.
def pad(k: Nat,zs: List<&2,Nat>) -> List<&2,Nat>:
  match k:
    case 0n: zs
    case 1n+i: 0n <> pad(i,zs)

def drop(k: Nat,xs: List<&2,Nat>) -> List<&2,Nat>:
  match k xs:
    case 0n ys: ys
    case 1n+i b <> ys: drop(i,ys)
    case 1n+i Nil{}: Nil{}

def read(+k: Nat,+zs: List<&2,Nat>) ->
  {drop(k,pad(k,zs)) == zs : List<&2,Nat>}:
  match k:
    case 0n: {==}
    case 1n+j: read(j,zs)

def initial(k: Nat) -> {S.zero_rows(k) == pad(k,[]) : List<&2,Nat>}:
  match k:
    case 0n: {==}
    case 1n++j:
      %initial(j) : {S.zero_rows(1n+j) == 0n <> _ : List<&2,Nat>}
      {==}

def room(+j: Nat,+zs: List<&2,Nat>) ->
  {Nat.is_lt(j,S.count(pad(1n+j,zs))) == True{} : Bool}:
  match j:
    case 0n: {==}
    case 1n+i: room(i,zs)

def replace(+j: Nat,+zs: List<&2,Nat>,+b: Nat) ->
  {S.replace_byte(pad(1n+j,zs),j,b) == pad(j,b <> zs) : List<&2,Nat>}:
  match j:
    case 0n: {==}
    case 1n++i:
      %replace(i,zs,b) : {S.replace_byte(pad(2n+i,zs),1n+i,b) == 0n <> _ : List<&2,Nat>}
      {==}

def write(data: S.Value,j: Nat,byte: S.Value) -> S.Value:
  S.apply(~S.store_byte,data,S.apply(~S.pair,S.word(j),byte))

def update(+j: Nat,+zs: List<&2,Nat>,+b: Nat) ->
  {write(S.buffer(pad(1n+j,zs)),j,S.word(b)) == S.buffer(pad(j,b <> zs)) : S.Value}:
  %replace(j,zs,b) : {write(S.buffer(pad(1n+j,zs)),j,S.word(b)) == S.buffer(_) : S.Value}
  %room(j,zs) :
    {write(S.buffer(pad(1n+j,zs)),j,S.word(b)) ==
     S.within(_,S.buffer(S.replace_byte(pad(1n+j,zs),j,b))) : S.Value}
  {==}

# The same digit law accounts for unsigned addition and checked conversion,
# or wrapping addition followed by the two target truncations.
def digit(target: Bool,r: Nat) -> S.Value:
  match target:
    case False{}: D.cast(True{},S.binary(S.WrapAdd{64n},S.Exact{},S.word(48n),S.word(r)))
    case True{}: D.store(True{},S.sum(64n,48n,r))

def side(+target: Bool,+r: Nat,
         both: D.Joint(digit(False{},r),digit(True{},r),Nat.add(48n,r))) ->
  {digit(target,r) == S.word(Nat.add(48n,r)) : S.Value}:
  match target:
    case False{}:
      (a,b) = both
      a
    case True{}:
      (a,b) = both
      b

def ascii(+target: Bool,+r: Nat,fit: Z.Below(r,10n)) ->
  {digit(target,r) == S.word(Nat.add(48n,r)) : S.Value}:
  side(target,r,D.digits(S.Modulo{Z.weight(64n)},True{},True{},48n,r,C.twice(Nat.add(48n,r),58n,D.ascii(r,fit))))

# Independent specification. Read left to right in base ten, starting
# with the still unprinted magnitude. Each byte must be an ASCII digit.
def Reads(acc: Nat,bytes: List<&2,Nat>,total: Nat) -> Type:
  match bytes:
    case Nil{}: {acc == total : Nat}
    case +b <> tail:
      G.Le(48n,b) & Z.Below(b,58n) &
      Reads(Nat.add(Nat.sub(b,48n),Nat.mul(acc,10n)),tail,total)

# At termination the suffix is nonempty and has no leading zero.
def Lead(x: Nat,bytes: List<&2,Nat>) -> Type:
  match x bytes:
    case 0n Nil{}: Empty
    case 0n b <> tail: Z.Below(48n,b)
    case 1n+y _: Unit

def Invariant(+k: Nat,+x: Nat,+zs: List<&2,Nat>,+n: Nat,+total: Nat) -> Type:
  {Nat.add(k,S.count(zs)) == n : Nat} & Lead(x,zs) & Reads(x,zs,total)

def Post(+n: Nat,+total: Nat,state: S.Value) -> Type:
  match state:
    case S.Good{S.Pair{S.Word{+k},S.Buffer{+xs,Nil{}}}}:
      {xs == pad(k,drop(k,xs)) : List<&2,Nat>} & Invariant(k,0n,drop(k,xs),n,total)
    case _: Empty

def done(+k: Nat,+zs: List<&2,Nat>,+n: Nat,+total: Nat,inv: Invariant(k,0n,zs,n,total)) ->
  Post(n,total,S.pair(S.Word{k},S.Buffer{pad(k,zs),Nil{}})):
  %Equal.sym(List<&2,Nat>,drop(k,pad(k,zs)),zs,read(k,zs)) :
    {pad(k,zs) == pad(k,_) : List<&2,Nat>} & Invariant(k,0n,_,n,total)
  ({==},inv)

def lead(+q: Nat,+r: Nat,+zs: List<&2,Nat>,+y: Nat,eq: {1n+y == V.total(9n,q,r) : Nat}) ->
  Lead(q,Nat.add(48n,r) <> zs):
  match q r:
    case 0n 0n:
      %eq : Z.Below(0n,_)
      Unit{}
    case 0n 1n+i: Unit{}
    case 1n+i _: Unit{}

def rotate(+j: Nat,+y: Nat,+q: Nat,+r: Nat,+zs: List<&2,Nat>,+n: Nat,+total: Nat,
           inv: Invariant(1n+j,1n+y,zs,n,total),
           split: {1n+y == V.total(9n,q,r) : Nat} & Z.Below(r,10n)) ->
  Invariant(j,q,Nat.add(48n,r) <> zs,n,total):
  (length,rest) = inv
  (positive,reads) = rest
  (+eq,digit_fit) = split
  (%Equal.sym(Nat,Nat.add(j,1n+S.count(zs)),1n+Nat.add(j,S.count(zs)),A.right_succ(j,S.count(zs))) :
      {_ == n : Nat}
    length,
   (lead(q,r,zs,y,eq),
    (Unit{},(D.ascii(r,digit_fit),
      %Equal.sym(Nat,Nat.sub(r,0n),r,M.same(r)) : Reads(V.total(9n,q,_),zs,total)
      %eq : Reads(_,zs,total)
      reads))))

# Fuel is the actual remaining scratch prefix. Running out with a
# positive magnitude is an error, not an implicit successful exit.
def loop(k: Nat,x: Nat,data: S.Value,+target: Bool) -> S.Value:
  match k x:
    case i 0n: S.apply(~S.pair,S.word(i),data)
    case 0n 1n+y: S.Fault{}
    case 1n++j 1n++y:
      loop(j,S.unsigned_result(False{},1n+y,10n),
        write(data,j,digit(target,S.unsigned_result(True{},1n+y,10n))),target)

def store(+j: Nat,+zs: List<&2,Nat>,+r: Nat,+target: Bool,fit: Z.Below(r,10n)) ->
  {write(S.buffer(pad(1n+j,zs)),j,digit(target,r)) ==
   S.buffer(pad(j,Nat.add(48n,r) <> zs)) : S.Value}:
  %Equal.sym(S.Value,digit(target,r),S.word(Nat.add(48n,r)),ascii(target,r,fit)) :
    {write(S.buffer(pad(1n+j,zs)),j,_) == S.buffer(pad(j,Nat.add(48n,r) <> zs)) : S.Value}
  update(j,zs,Nat.add(48n,r))

def step(+j: Nat,+q: Nat,+r: Nat,+zs: List<&2,Nat>,+n: Nat,+total: Nat,+target: Bool,
         fit: Z.Below(q,K.power(j,10n)) & Z.Below(r,10n),
         next: Z.Below(q,K.power(j,10n)) ->
           Post(n,total,loop(j,q,S.buffer(pad(j,Nat.add(48n,r) <> zs)),target))) ->
  Post(n,total,loop(j,q,write(S.buffer(pad(1n+j,zs)),j,digit(target,r)),target)):
  (small,ok) = fit
  %Equal.sym(S.Value,write(S.buffer(pad(1n+j,zs)),j,digit(target,r)),
    S.buffer(pad(j,Nat.add(48n,r) <> zs)),store(j,zs,r,target,ok)) :
    Post(n,total,loop(j,q,_,target))
  next(small)

def complete(+k: Nat,+x: Nat,+zs: List<&2,Nat>,+n: Nat,+total: Nat,+target: Bool,
             bound: Z.Below(x,K.power(k,10n)),inv: Invariant(k,x,zs,n,total)) ->
  Post(n,total,loop(k,x,S.buffer(pad(k,zs)),target)):
  match k x:
    case +i 0n: done(i,zs,n,total,inv)
    case 0n 1n++y: G.absurd(Post(n,total,S.Fault{}),G.never(y,bound))
    case 1n++j 1n++y:
      +q = Nat.div(1n+y,10n)
      +r = Nat.mod(1n+y,10n)
      step(j,q,r,zs,n,total,target,
        D.places(9n,K.power(j,10n),1n+y,q,r,bound,V.magnitude(1n+y,9n)),
        small => complete(j,q,Nat.add(48n,r) <> zs,n,total,target,small,
          rotate(j,y,q,r,zs,n,total,inv,V.magnitude(1n+y,9n))))

def unsigned(+y: Nat,+target: Bool,fit: Z.Below(1n+y,Z.weight(64n))) ->
  Post(20n,1n+y,loop(20n,1n+y,S.buffer(S.zero_rows(20n)),target)):
  %Equal.sym(List<&2,Nat>,S.zero_rows(20n),pad(20n,[]),initial(20n)) :
    Post(20n,1n+y,loop(20n,1n+y,S.buffer(_),target))
  complete(20n,1n+y,[],20n,1n+y,target,K.capacity(1n+y,fit),({==},(Unit{},{==})))

# The existing single-push return rule leaves an arbitrary continuation
# unused, including for zero. This term is a local rule, not a capture.
def early(rest: L.Expr) -> L.Expr:
  L.If{L.Binary{S.Lt{},L.Name{1n},L.Integer{10n}},
    L.Block{L.Return{L.Push{L.Name{0n},L.CheckedNarrow{8n,
      L.Binary{S.WrapAdd{64n},L.Integer{48n},L.Name{1n}}}}}},rest}

def small(+x: Nat,+prefix: List<&2,Nat>,+rest: S.Value,fit: Z.Below(x,10n) & Z.Below(x,10n)) ->
  {S.choose(S.bit(Nat.is_lt(x,10n)),S.apply(~S.push,S.buffer(prefix),digit(False{},x)),rest) ==
   S.Good{S.Buffer{prefix,[Nat.add(48n,x)]}} : S.Value}:
  (a,b) = fit
  %Equal.sym(Bool,Nat.is_lt(x,10n),True{},R.smaller(x,10n,a)) :
    {S.choose(S.bit(_),S.apply(~S.push,S.buffer(prefix),digit(False{},x)),rest) ==
     S.Good{S.Buffer{prefix,[Nat.add(48n,x)]}} : S.Value}
  %Equal.sym(S.Value,digit(False{},x),S.word(Nat.add(48n,x)),ascii(False{},x,b)) :
    {S.apply(~S.push,S.buffer(prefix),_) == S.Good{S.Buffer{prefix,[Nat.add(48n,x)]}} : S.Value}
  {==}

def single(+x: Nat,+prefix: List<&2,Nat>,+rest: L.Expr,+p: S.Policy,fit: Z.Below(x,10n)) ->
  {L.execute(early(rest),L.Bind{1n,S.word(x),L.Bind{0n,S.buffer(prefix),L.EmptyEnv{}}},p) ==
   S.Good{S.Buffer{prefix,[Nat.add(48n,x)]}} : S.Value}:
  match p:
    case S.Exact{}:
      small(x,prefix,L.execute(rest,L.Bind{1n,S.word(x),L.Bind{0n,S.buffer(prefix),L.EmptyEnv{}}},S.Exact{}),
            C.twice(x,10n,fit))
    case S.Modulo{+m}:
      small(x,prefix,L.execute(rest,L.Bind{1n,S.word(x),L.Bind{0n,S.buffer(prefix),L.EmptyEnv{}}},S.Modulo{m}),
            C.twice(x,10n,fit))

# Typed arithmetic and checked subscript at an already decremented j.
def division(residue: Bool) -> L.Expr:
  L.Binary{S.UnsignedDiv{residue},L.Name{2n},L.Integer{10n}}

def turn() -> L.Expr:
  L.Pair{L.StoreByte{L.Name{0n},L.Pair{L.Name{1n},L.CheckedNarrow{8n,
    L.Binary{S.WrapAdd{64n},L.Integer{48n},division(True{})}}}},division(False{})}

def source(+j: Nat,+x: Nat,+data: S.Value,+p: S.Policy) ->
  {L.execute(turn(),L.Bind{0n,data,L.Bind{1n,S.word(j),L.Bind{2n,S.word(x),L.EmptyEnv{}}}},p) ==
   S.apply(~S.pair,write(data,j,digit(False{},Nat.mod(x,10n))),S.word(Nat.div(x,10n))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def zero() ->
  {L.execute(early(L.Name{2n}),L.Bind{1n,S.word(0n),L.Bind{0n,S.buffer([33n]),L.EmptyEnv{}}},S.Exact{}) ==
   S.Good{S.Buffer{[33n],[48n]}} : S.Value}:
  {==}

def two() ->
  {loop(2n,10n,S.buffer([0n,0n]),False{}) == S.pair(S.Word{0n},S.Buffer{[49n,48n],[]}) : S.Value}:
  {==}

def exhausted() ->
  {loop(1n,10n,S.buffer([0n]),True{}) == S.Fault{} : S.Value}:
  {==}

def short() ->
  {loop(2n,10n,S.buffer([0n]),False{}) == S.Fault{} : S.Value}:
  {==}
