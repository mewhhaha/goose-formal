import Base
import ./Bounds.bend as A
import ./Bucket.bend as K
import ./Complement.bend as C
import ./Goose.bend as G
import ./Links.bend as L
import ./ProbeExact.bend as E
import ./ProbeSource.bend as U
import ./ProbeStep.bend as V
import ./ProbeTable.bend as T
import ./Probing.bend as J
import ./Refine.bend as R
import ./Residue.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z

# Exactly d positions fail the stop test. The next read succeeds.
def quota(n: Nat, d: Nat, j: Nat) -> S.Value:
  match n d:
    case 0n _:
      S.Fault{}
    case 1n+t 0n:
      S.word(j)
    case 1n+t 1n+u:
      quota(t,u,j)

def enough(n: Nat, d: Nat, +j: Nat, room: Z.Below(d,n)) ->
  {quota(n,d,j) == S.word(j) : S.Value}:
  match n d:
    case 0n 0n:
      match room:
    case 0n 1n+k:
      match room:
    case 1n+t 0n:
      {==}
    case 1n+t 1n+u:
      enough(t,u,j,room)

def advance(+k: Nat, +i: Nat, p: S.Policy, cap: Z.Below(k,63n), inside: Z.Below(i,Z.weight(k))) ->
  {U.step(S.word(Z.mask(k)),S.word(i),p) == S.word(N.tick(Z.mask(k),i)) : S.Value}:
  match p:
    case S.Exact{}:
      V.step(63n,k,i,cap,inside)
    case S.Modulo{m}:
      R.returned(G.Binary{S.BitAnd{64n},G.Compute{S.Plus{},False{},G.Integer{i},G.Integer{1n}},
        G.Integer{Z.mask(k)}},G.EmptyEnv{},m,S.Word{N.tick(Z.mask(k),i)},V.step(63n,k,i,cap,inside))

def Fits(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +k: Nat) -> Type:
  {S.rows(xs) == Z.weight(k) : Nat} & Z.Below(k,63n) & A.Truth(S.references(xs,S.rows(ys)))

def copy(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +k: Nat, fit: Fits(xs,ys,k)) ->
  Fits(xs,ys,k) & Fits(xs,ys,k):
  (size,cap,valid) = fit
  L.join({S.rows(xs) == Z.weight(k) : Nat},Z.Below(k,63n) & A.Truth(S.references(xs,S.rows(ys))),
    R.duplicate(Nat,S.rows(xs),Z.weight(k),size),L.join(Z.Below(k,63n),A.Truth(S.references(xs,S.rows(ys))),
      C.twice(k,63n,cap),L.duplicate(S.references(xs,S.rows(ys)),valid)))

def run(n: Nat, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, id: Nat, m: Nat, i: Nat, p: S.Policy) -> S.Value:
  U.walk(n,U.root(xs,ys),S.word(id),S.word(m),S.word(i),p)

def turn(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +k: Nat, +i: Nat, +p: S.Policy,
         fit: Fits(xs,ys,k), inside: Z.Below(i,Z.weight(k)) & Z.Below(i,Z.weight(k))) ->
  {run(1n+n,xs,ys,id,Z.mask(k),i,p) ==
   S.choose(S.bit(J.stop(J.Index{xs,ys,id},i)),S.word(i),run(n,xs,ys,id,Z.mask(k),N.tick(Z.mask(k),i),p)) : S.Value}:
  (size,cap,valid) = fit
  (a,b) = inside
  +m = Z.mask(k)
  +root = U.root(xs,ys)
  +v = U.step(S.word(m),S.word(i),p)
  %E.guard(xs,ys,id,i,p,valid,C.twice(i,S.rows(xs),
    %Equal.sym(Nat,S.rows(xs),Z.weight(k),size) : Z.Below(i,_)
    a)) : {run(1n+n,xs,ys,id,m,i,p) == S.choose(_,S.word(i),run(n,xs,ys,id,m,N.tick(m,i),p)) : S.Value}
  %Equal.sym(S.Value,v,S.word(N.tick(m,i)),advance(k,i,p,cap,b)) :
    {S.choose(U.guard(root,S.word(id),S.word(i),p),S.word(i),
       S.seq(_,U.walk(n,root,S.word(id),S.word(m),_,p))) ==
     S.choose(U.guard(root,S.word(id),S.word(i),p),S.word(i),run(n,xs,ys,id,m,N.tick(m,i),p)) : S.Value}
  {==}

def follows(n: Nat, d: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +k: Nat,
            +i: Nat, +j: Nat, +p: S.Policy, fit: Fits(xs,ys,k), path: J.First(d,J.Index{xs,ys,id},Z.mask(k),i,j)) ->
  {run(n,xs,ys,id,Z.mask(k),i,p) == quota(n,d,j) : S.Value}:
  match n d:
    case 0n _:
      {==}
    case 1n+ +t 0n:
      (inside,hit,eq) = path
      +m = Z.mask(k)
      +v = run(t,xs,ys,id,m,N.tick(m,i),p)
      %Equal.sym(S.Value,run(1n+t,xs,ys,id,m,i,p),S.choose(S.bit(J.stop(J.Index{xs,ys,id},i)),S.word(i),v),
        turn(t,xs,ys,id,k,i,p,fit,C.twice(i,Z.weight(k),inside))) : {_ == S.word(j) : S.Value}
      %Equal.sym(Bool,J.stop(J.Index{xs,ys,id},i),True{},hit) :
        {S.choose(S.bit(_),S.word(i),v) == S.word(j) : S.Value}
      %eq : {S.word(i) == S.word(_) : S.Value}
      {==}
    case 1n+ +t 1n+ +u:
      (inside,miss,rest) = path
      +m = Z.mask(k)
      +v = run(t,xs,ys,id,m,N.tick(m,i),p)
      L.twice(Fits(xs,ys,k),{run(1n+t,xs,ys,id,m,i,p) == quota(t,u,j) : S.Value},copy(xs,ys,k,fit),a => b =>
        %Equal.sym(S.Value,run(1n+t,xs,ys,id,m,i,p),S.choose(S.bit(J.stop(J.Index{xs,ys,id},i)),S.word(i),v),
          turn(t,xs,ys,id,k,i,p,a,C.twice(i,Z.weight(k),inside))) : {_ == quota(t,u,j) : S.Value}
        %Equal.sym(Bool,J.stop(J.Index{xs,ys,id},i),False{},miss) :
          {S.choose(S.bit(_),S.word(i),v) == quota(t,u,j) : S.Value}
        follows(t,u,xs,ys,id,k,N.tick(m,i),j,p,b,rest))

def initial(+id: Nat, +m: Nat) ->
  {U.bucket(id,S.word(m)) == S.word(K.select(64n,K.single(64n,32n,K.first(),id),m)) : S.Value}:
  %K.unchecked(64n,32n,K.first(),id,m) : {U.bucket(id,S.word(m)) == _ : S.Value}
  {==}

def launch(+n: Nat, +r: S.Value, +id: Nat, +mask: S.Value, +m: Nat, +v: S.Value, +i: Nat, +p: S.Policy,
           size: {mask == S.word(m) : S.Value}, hash: {U.bucket(id,S.word(m)) == S.word(i) : S.Value},
           rest: {U.walk(n,r,S.word(id),S.word(m),S.word(i),p) == v : S.Value}) ->
  {U.start(n,r,id,mask,p) == v : S.Value}:
  %Equal.sym(S.Value,mask,S.word(m),size) : {U.start(n,r,id,_,p) == v : S.Value}
  %Equal.sym(S.Value,U.bucket(id,S.word(m)),S.word(i),hash) :
    {S.seq(_,U.walk(n,r,S.word(id),S.word(m),_,p)) == v : S.Value}
  rest

def start(n: Nat, +xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, id: Nat, +p: S.Policy) -> S.Value:
  U.start(n,U.root(xs,ys),id,U.mask(S.rows(xs),p),p)

def prior(+w: Nat, +n: Nat, +k: Nat, +p: S.Policy, len: {n == Z.weight(k) : Nat}, size: Z.Below(k,2n+w)) ->
  {S.calculate_at(2n+w,S.Minus{},False{},p,S.word(n),S.word(1n)) == S.word(Z.mask(k)) : S.Value}:
  %Equal.sym(Nat,n,Z.weight(k),len) :
    {S.calculate_at(2n+w,S.Minus{},False{},p,S.word(_),S.word(1n)) == S.word(Z.mask(k)) : S.Value}
  E.previous(w,Z.mask(k),p,T.sign(2n+w,1n+Z.mask(k),T.small(k,2n+w,size)))

def mask(+n: Nat, +k: Nat, +p: S.Policy, len: {n == Z.weight(k) : Nat}, size: Z.Below(k,63n)) ->
  {U.mask(n,p) == S.word(Z.mask(k)) : S.Value}:
  prior(61n,n,k,p,len,size)

def begin(+n: Nat, +d: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +k: Nat,
          +i: Nat, +j: Nat, +p: S.Policy, hash: {U.bucket(id,S.word(Z.mask(k))) == S.word(i) : S.Value},
          fit: Fits(xs,ys,k) & Fits(xs,ys,k), path: J.First(d,J.Index{xs,ys,id},Z.mask(k),i,j)) ->
  {start(n,xs,ys,id,p) == quota(n,d,j) : S.Value}:
  ((len,cap,unused),bounds) = fit
  launch(n,U.root(xs,ys),id,U.mask(S.rows(xs),p),Z.mask(k),quota(n,d,j),i,p,
    mask(S.rows(xs),k,p,len,cap),hash,follows(n,d,xs,ys,id,k,i,j,p,bounds,path))

def Every(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +d: Nat, +j: Nat) -> Type:
  @+n:Nat -> @+p:S.Policy -> {start(n,xs,ys,id,p) == quota(n,d,j) : S.Value}

def Witness(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +m: Nat, i: Nat) -> Type:
  &d:Nat -> &j:Nat -> Z.Below(d,1n+m) & Z.Below(j,1n+m) & J.First(d,J.Index{xs,ys,id},m,i,j) & Every(xs,ys,id,d,j) & Every(xs,ys,id,d,j)

# One application gives the result at the source budget. Keep a second
# application for the caller's choice of budget and arithmetic policy.
def twice(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +k: Nat,
          +i: Nat, +j: Nat, +d: Nat, hash: {U.bucket(id,S.word(Z.mask(k))) == S.word(i) : S.Value},
          fit: Fits(xs,ys,k), path: J.First(d,J.Index{xs,ys,id},Z.mask(k),i,j)) ->
  Every(xs,ys,id,d,j) & Every(xs,ys,id,d,j):
  +m = Z.mask(k)
  +t : J.Table = J.Index{xs,ys,id}
  L.twice({U.bucket(id,S.word(m)) == S.word(i) : S.Value},Every(xs,ys,id,d,j) & Every(xs,ys,id,d,j),
    R.duplicate(S.Value,U.bucket(id,S.word(m)),S.word(i),hash),a => b =>
    L.twice(Fits(xs,ys,k),Every(xs,ys,id,d,j) & Every(xs,ys,id,d,j),copy(xs,ys,k,fit),c => e =>
      L.twice(J.First(d,t,m,i,j),Every(xs,ys,id,d,j) & Every(xs,ys,id,d,j),
        J.copy(d,t,m,i,j,path),f => g =>
        (+n => +p => begin(n,d,xs,ys,id,k,i,j,p,a,copy(xs,ys,k,c),f),
         +n => +p => begin(n,d,xs,ys,id,k,i,j,p,b,copy(xs,ys,k,e),g)))))

def witness(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +k: Nat, +i: Nat,
            hash: {U.bucket(id,S.word(Z.mask(k))) == S.word(i) : S.Value},
            fit: Fits(xs,ys,k), found: J.Found(Z.mask(k),J.Index{xs,ys,id},Z.mask(k),i)) ->
  Witness(xs,ys,id,Z.mask(k),i):
  (+d,+j,limit,bound,path) = found
  +t : J.Table = J.Index{xs,ys,id}
  +m = Z.mask(k)
  (d,j,limit,bound,R.both(J.First(d,t,m,i,j),Every(xs,ys,id,d,j) & Every(xs,ys,id,d,j),J.copy(d,t,m,i,j,path),
    route => twice(xs,ys,id,k,i,j,d,hash,fit,route)))

def Answer(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat) -> Type:
  &m:Nat -> {S.rows(xs) == 1n+m : Nat} & Witness(xs,ys,id,m,K.select(64n,K.single(64n,32n,K.first(),id),m))

def answer(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, shape: T.Shape(xs,S.rows(ys))) ->
  Answer(xs,ys,id):
  ((+k,len,cap),hole,valid) = shape
  +m = Z.mask(k)
  +i = K.select(64n,K.single(64n,32n,K.first(),id),m)
  (m,R.both({S.rows(xs) == 1n+m : Nat},Witness(xs,ys,id,m,i),R.duplicate(Nat,S.rows(xs),1n+m,len),
    size => L.twice({S.rows(xs) == 1n+m : Nat},Witness(xs,ys,id,m,i),R.duplicate(Nat,S.rows(xs),1n+m,size),a => b =>
      witness(xs,ys,id,k,i,initial(id,m),(a,cap,valid),J.first(xs,ys,id,m,b,hole)))))
