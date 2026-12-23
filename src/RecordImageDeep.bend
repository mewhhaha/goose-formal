import Base
import ./Bits.bend as B
import ./ByteCallCode.bend as C
import ./ByteCallFlow.bend as F
import ./ByteCallTurn.bend as T
import ./ByteClass.bend as D
import ./ByteShape.bend as H
import ./FrameOwner.bend as M
import ./RecordImage.bend as X
import ./RecordImageArray.bend as R
import ./RecordImageCache.bend as L
import ./RecordImageCode.bend as O
import ./RecordImageMachine.bend as V
import ./RecordImageStore.bend as K
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as Q
import ./Wasm.bend as W

def put(xs: List<&2,List<&2,Nat>>,j: Nat,f: Bool,m: Nat,v: S.Value) -> S.Value:
  X.put(V.rule(m),xs,j,f,M.reply(v))

def held(root: Bool,+a: T.Site,q: L.Miss,w: R.Sort,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,zs: List<&2,List<&2,Nat>>,
         +j: Nat,k: Nat,f: Bool,v: Bool) -> W.Flow:
  K.held(R.one(root,a,q,w,xs,ys,j,k,f),T.owner(a,xs),zs,j,v)

# The number of type rows that a reply leaves, as an equation.
def rows(n: Nat,r: H.Reply) -> Nat:
  match r:
    case H.Failed{}: n
    case H.Flagged{b,ys}: S.rows(ys)

def sized(+n: Nat,r: H.Reply,fits: H.Sized(n,r)) -> {rows(n,r) == n : Nat}:
  match r:
    case H.Failed{}: {==}
    case H.Flagged{b,ys}: fits

def restored(+sv: W.Stack,f: W.Flow) -> {G.path(W.restore_paths(sv,f)) == W.restore_paths(sv,G.path(f)) : W.Flow}:
  match f:
    case W.Fork{True{},x,y}: restored(sv,x)
    case W.Fork{False{},x,y}: restored(sv,y)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def rejoining(+p: W.Slot,+j: Nat,+f: W.Flow,+g: W.Flow,+m: Nat,ok: {G.path(f) == G.path(g) : W.Flow}) ->
  {G.path(K.rejoined(p,j,f,m)) == G.path(K.rejoined(p,j,g,m)) : W.Flow}:
  +sv = K.waiting(p,j)
  +x = W.restore_paths(sv,f)
  +y = W.restore_paths(sv,g)
  +same : {G.path(x) == G.path(y) : W.Flow} =
    %Equal.sym(W.Flow,G.path(x),W.restore_paths(sv,G.path(f)),restored(sv,f)) : {_ == G.path(y) : W.Flow}
    %Equal.sym(W.Flow,G.path(y),W.restore_paths(sv,G.path(g)),restored(sv,g)) : {W.restore_paths(sv,G.path(f)) == _ : W.Flow}
    %ok : {W.restore_paths(sv,G.path(f)) == W.restore_paths(sv,_) : W.Flow}
    {==}
  O.left(W.exec(W.End{},x,m),W.exec(W.End{},y,m),O.joined(W.End{},x,y,m,same))

# The answer about the tail type is stored for the record itself.
def settled(+root: Bool,+a: T.Site,+q: L.Miss,+w: R.Sort,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,
            +f: Bool,+m: Nat,r: H.Reply,fits: {rows(S.rows(T.initial(a)),r) == S.rows(T.initial(a)) : Nat}) ->
  {O.done(xs,W.exec(O.saving(O.setter()),K.rejoined(T.owner(a,xs),j,F.shut(r,R.one(root,a,q,w,xs,ys,j,k,f)),m),m),m) ==
   X.put(V.rule(m),xs,j,f,r) : S.Value}:
  match r:
    case H.Failed{}: {==}
    case H.Flagged{+b,+zs}:
      +s = O.setter()
      +ls = R.one(root,a,q,w,xs,ys,j,k,f)
      +x = W.exec(O.saving(s),held(root,a,q,w,xs,ys,zs,j,k,f,b),m)
      +y = K.last(V.write(a,xs,zs,j,f,b,m,ls),m)
      Equal.trans(S.Value,O.done(xs,x,m),O.done(xs,y,m),V.store(xs,zs,j,f,b,m),
        O.finished(xs,x,y,m,K.putting(s,b,root,a,q,w,xs,ys,zs,j,k,f,m)),V.final(a,xs,zs,j,f,b,m,ls,fits))

# Ask the question about the tail type, unless the enum test has
# answered it, then store the answer.
def asked(+root: Bool,+a: T.Site,+q: L.Miss,+w: R.Sort,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,
          +f: Bool,+m: Nat,+c: W.Code,+deep: S.Value,
          +shown: {deep == H.value(xs,M.reply(deep)) : S.Value},
          +size: {rows(S.rows(T.initial(a)),M.reply(deep)) == S.rows(T.initial(a)) : Nat},
          +ok: {C.observe(xs,K.called(c,T.owner(a,xs),ys,M.after(xs,ys,j),f,m)) == deep : S.Value}) ->
  {O.stored(xs,O.setter(),c,held(root,a,q,w,xs,ys,ys,j,k,f,False{}),m) == put(xs,j,f,m,deep) : S.Value}:
  +s = O.setter()
  +n = S.rows(T.initial(a))
  +p = T.owner(a,xs)
  +ls = R.one(root,a,q,w,xs,ys,j,k,f)
  +r = M.reply(deep)
  +flow = K.called(c,p,ys,M.after(xs,ys,j),f,m)
  +back = W.resume(flow,ls)
  +shut = F.shut(r,ls)
  +save = O.saving(s)
  +x = W.exec(O.storing(s,c),held(root,a,q,w,xs,ys,ys,j,k,f,False{}),m)
  +y = W.exec(save,K.rejoined(p,j,back,m),m)
  +z = W.exec(save,K.rejoined(p,j,shut,m),m)
  +same = V.again(back,shut,F.resumed(flow,xs,ls,r,
    Equal.trans(S.Value,C.observe(xs,flow),deep,H.value(xs,r),ok,shown)))
  Equal.trans(S.Value,O.done(xs,x,m),O.done(xs,y,m),put(xs,j,f,m,deep),
    O.finished(xs,x,y,m,K.asking(s,c,root,a,q,w,xs,ys,ys,j,k,f,m)),
    Equal.trans(S.Value,O.done(xs,y,m),O.done(xs,z,m),put(xs,j,f,m,deep),
      O.finished(xs,y,z,m,O.joined(save,K.rejoined(p,j,back,m),K.rejoined(p,j,shut,m),m,rejoining(p,j,back,shut,m,same))),
      settled(root,a,q,w,xs,ys,j,k,f,m,r,size)))

def agreed(+root: Bool,+a: T.Site,+q: L.Miss,+w: R.Sort,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,
           +f: Bool,+m: Nat,+c: W.Code,+v: Bool,+deep: S.Value,length: {S.rows(ys) == S.rows(T.initial(a)) : Nat},
           no: {O.stored(xs,O.setter(),c,held(root,a,q,w,xs,ys,ys,j,k,f,False{}),m) == put(xs,j,f,m,deep) : S.Value}) ->
  {O.stored(xs,O.setter(),c,held(root,a,q,w,xs,ys,ys,j,k,f,v),m) ==
   put(xs,j,f,m,S.choose(S.bit(v),S.Good{D.keep(xs,ys,True{})},deep)) : S.Value}:
  match v:
    case False{}: no
    case True{}:
      +s = O.setter()
      +ls = R.one(root,a,q,w,xs,ys,j,k,f)
      +x = W.exec(O.storing(s,c),held(root,a,q,w,xs,ys,ys,j,k,f,True{}),m)
      +y = K.last(V.write(a,xs,ys,j,f,True{},m,ls),m)
      Equal.trans(S.Value,O.done(xs,x,m),O.done(xs,y,m),V.store(xs,ys,j,f,True{},m),
        O.finished(xs,x,y,m,K.known(s,c,root,a,q,w,xs,ys,ys,j,k,f,m)),V.final(a,xs,ys,j,f,True{},m,ls,length))

# The enum test, one test at a time as the program makes them.
def image(negative: Bool,past: Bool,+inside: Bool,k: Nat,flags: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},Q.lookup(negative,past,inside,k),S.word(9n)),
    S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.within(inside,S.word(flags)),S.power(31n)),S.word(0n)))

def nine(-q: W.Flow -> S.Value,-g: S.Value -> S.Value,+b: Bool,+k: Nat,+flags: Nat,+no: W.Flow,+yes: W.Flow,+keep: S.Value,+deep: S.Value,
         n: {q(no) == g(deep) : S.Value},
         y: {q(yes) == g(S.choose(S.bit(Bool.not(Nat.is_eq(B.single(31n,flags),0n))),keep,deep)) : S.Value}) ->
  {q(Bool.pick(W.Flow,b,yes,no)) ==
   g(S.choose(S.binary(S.And{},S.Exact{},S.bit(b),
     S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.word(flags),S.power(31n)),S.word(0n))),keep,deep)) : S.Value}:
  match b:
    case True{}: y
    case False{}: n

def enums(-q: W.Flow -> S.Value,-g: S.Value -> S.Value,+negative: Bool,+past: Bool,+o: Cmp,+k: Nat,+flags: Nat,+no: W.Flow,+yes: W.Flow,
          +keep: S.Value,+deep: S.Value,trap: {q(W.Trap{}) == g(S.Fault{}) : S.Value},n: {q(no) == g(deep) : S.Value},
          y: {q(yes) == g(S.choose(S.bit(Bool.not(Nat.is_eq(B.single(31n,flags),0n))),keep,deep)) : S.Value}) ->
  {q(K.enums(negative,past,o,Nat.is_eq(k,9n),no,yes)) == g(S.choose(image(negative,past,Cmp.is_lt(o),k,flags),keep,deep)) : S.Value}:
  match negative past o:
    case True{} _ _: n
    case False{} True{} _: n
    case False{} False{} LT{}: nine(q,g,Nat.is_eq(k,9n),k,flags,no,yes,keep,deep,n,y)
    case False{} False{} EQ{}: trap
    case False{} False{} GT{}: trap

def imaged(+root: Bool,+a: T.Site,+q: L.Miss,+w: R.Sort,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,
           +f: Bool,+m: Nat,+c: W.Code,+deep: S.Value,+length: {S.rows(ys) == S.rows(T.initial(a)) : Nat},
           +shown: {deep == H.value(xs,M.reply(deep)) : S.Value},
          +size: {rows(S.rows(T.initial(a)),M.reply(deep)) == S.rows(T.initial(a)) : Nat},
           ok: {C.observe(xs,K.called(c,T.owner(a,xs),ys,M.after(xs,ys,j),f,m)) == deep : S.Value}) ->
  {O.imaged(xs,O.setter(),c,C.start(R.one(root,a,q,w,xs,ys,j,k,f),ys),m) ==
   put(xs,j,f,m,S.choose(X.enum(ys,M.after(xs,ys,j)),S.Good{D.keep(xs,ys,True{})},deep)) : S.Value}:
  +s = O.setter()
  +t = M.after(xs,ys,j)
  +n = S.rows(T.initial(a))
  +keep : S.Value = S.Good{D.keep(xs,ys,True{})}
  +x = W.exec(O.image(),C.start(R.one(root,a,q,w,xs,ys,j,k,f),ys),m)
  +no = held(root,a,q,w,xs,ys,ys,j,k,f,False{})
  +yes = held(root,a,q,w,xs,ys,ys,j,k,f,K.boxed(ys,t))
  +y = K.enums(Cmp.is_lt(Z.compare(t,0n)),Cmp.is_ge(Z.compare(t,n)),Nat.cmp(t,n),Nat.is_eq(D.cell(ys,t,0n),9n),no,yes)
  +last = asked(root,a,q,w,xs,ys,j,k,f,m,c,deep,shown,size,ok)
  %Equal.sym(S.Value,O.stored(xs,s,c,x,m),O.stored(xs,s,c,y,m),
    O.putting(xs,s,c,x,y,m,V.again(x,y,K.imaging(root,a,q,w,xs,ys,j,k,f,m)))) :
    {_ == put(xs,j,f,m,S.choose(X.enum(ys,t),keep,deep)) : S.Value}
  %Equal.sym(Nat,S.rows(ys),n,length) :
    {O.stored(xs,s,c,y,m) ==
     put(xs,j,f,m,S.choose(image(Cmp.is_lt(Z.compare(t,0n)),Cmp.is_ge(Z.compare(t,_)),Nat.is_lt(t,_),D.cell(ys,t,0n),D.cell(ys,t,5n)),keep,deep)) : S.Value}
  enums(e => O.stored(xs,s,c,e,m),e => put(xs,j,f,m,e),Cmp.is_lt(Z.compare(t,0n)),Cmp.is_ge(Z.compare(t,n)),Nat.cmp(t,n),
    D.cell(ys,t,0n),D.cell(ys,t,5n),no,yes,keep,deep,{==},last,
    agreed(root,a,q,w,xs,ys,j,k,f,m,c,K.boxed(ys,t),deep,length,last))
