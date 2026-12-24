import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./CodeSplit.bend as C
import ./DecimalCapacity.bend as K
import ./DecimalSite.bend as H
import ./DecimalWrite.bend as D
import ./Decimal.bend as N
import ./Division.bend as V
import ./Grid.bend as G
import ./LocationAppend.bend as O
import ./LocationCode.bend as L
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# The digit loop stores a digit before it tests the quotient. Both
# numbers use the same instructions.
def ops() -> W.Code: C.block(322n,L.line())

# The first twelve locals, as the back edge refreshes them.
def slots(+ls: W.Locals,+at: W.Slot) -> W.Locals:
  low : W.Locals = W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,W.get(ls,0n),ls}}}}
  mid : W.Locals = W.SetAt{7n,at,W.SetAt{6n,W.get(ls,6n),W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),low}}}}
  W.SetAt{11n,W.get(ls,11n),W.SetAt{10n,W.get(ls,10n),W.SetAt{9n,W.get(ls,9n),W.SetAt{8n,W.get(ls,8n),mid}}}}

def moved(+ls: W.Locals,+i: Nat) -> W.Locals:
  W.SetAt{7n,W.Frame{i},slots(ls,W.Frame{1n+i})}

def next(+ls: W.Locals,+i: Nat,+q: Nat) -> W.Locals:
  W.SetAt{12n,W.Long{q},moved(ls,i)}

# The stored byte keeps the low bits of the sum.
def ascii(r: Nat) -> Nat:
  B.low(8n,B.low(32n,48n+r))

def digit(r: Nat,fit: Z.Below(r,10n)) -> {ascii(r) == Nat.add(48n,r) : Nat}:
  match r:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n++s: G.absurd({ascii(10n+s) == Nat.add(48n,10n+s) : Nat},G.never(s,fit))

def turned(+i: Nat,+q: Nat,more: W.Flow,done: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_le(Nat.add(i,1n),64n),Bool.pick(W.Flow,Bool.not(Nat.is_eq(q,0n)),more,done),W.Trap{})

def Turn(+k: Nat,+ls: W.Locals,+i: Nat,+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+cap: Nat,+mem: W.Locals,+m: Nat) -> Type:
  +q = Nat.div(x,10n)
  +left = O.writing(xs,ys,n,cap,W.SetAt{i,W.Small{ascii(Nat.mod(x,10n))},mem})
  {F.path(W.scheduled(k,ops(),W.prefix(12n,ls),O.writing(xs,ys,n,cap,mem),m)) ==
   turned(i,q,W.Jump{0n,next(ls,i,q),left},O.running(next(ls,i,q),left)) : W.Flow}

# One turn, with every other local left open.
def body(+ls: W.Locals,+i: Nat,+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+cap: Nat,+mem: W.Locals,+m: Nat,
         at: O.Holds(ls,7n,W.Frame{1n+i}),+word: {W.get(ls,12n) == W.Long{x} : W.Slot}) -> Turn(0n,ls,i,x,xs,ys,n,cap,mem,m):
  +q = Nat.div(x,10n)
  +left = O.writing(xs,ys,n,cap,W.SetAt{i,W.Small{ascii(Nat.mod(x,10n))},mem})
  +want = turned(i,q,W.Jump{0n,next(ls,i,q),left},O.running(next(ls,i,q),left))
  %Equal.sym(W.Slot,W.get(ls,7n),W.Frame{1n+i},at) :
    {F.path(W.scheduled(0n,ops(),slots(ls,_),O.writing(xs,ys,n,cap,mem),m)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,12n),W.Long{x},word) :
    {F.path(W.machine(~W.nested,C.after(5n,ops()),W.push(_,moved(ls,i),W.Push{W.Frame{i},W.EmptyStack{}},O.writing(xs,ys,n,cap,mem)),m,0n,0n,0n)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,12n),W.Long{x},word) :
    {Bool.pick(W.Flow,Nat.is_le(Nat.add(i,1n),64n),
       F.path(W.machine(~W.nested,C.after(12n,ops()),W.push(_,moved(ls,i),W.EmptyStack{},left),m,0n,0n,0n)),W.Trap{}) == want : W.Flow}
  {==}

def turn(+k: Nat,+ls: W.Locals,+i: Nat,+x: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+cap: Nat,+mem: W.Locals,+m: Nat,
         at: O.Holds(ls,7n,W.Frame{1n+i}),+word: {W.get(ls,12n) == W.Long{x} : W.Slot}) -> Turn(k,ls,i,x,xs,ys,n,cap,mem,m):
  match k:
    case 0n: body(ls,i,x,xs,ys,n,cap,mem,m,at,word)
    case 1n+j: body(ls,i,x,xs,ys,n,cap,mem,m,at,word)

def again(+k: Nat,+f: W.Flow,+m: Nat) -> W.Flow:
  F.path(W.rounds(k,ops(),f,m))

def through(+k: Nat,+f: W.Flow,+m: Nat) -> {again(k,f,m) == again(k,F.path(f),m) : W.Flow}:
  match k f:
    case 0n W.Fork{True{},+yes,+no}: through(0n,yes,m)
    case 0n W.Fork{False{},+yes,+no}: through(0n,no,m)
    case 1n+ +j W.Fork{True{},+yes,+no}: through(1n+j,yes,m)
    case 1n+ +j W.Fork{False{},+yes,+no}: through(1n+j,no,m)
    case _ W.Run{ls,s,st}: {==}
    case _ W.Jump{b,ls,st}: {==}
    case _ W.Exited{v,st}: {==}
    case _ W.Trap{}: {==}

def stops(k: Nat,+ls: W.Locals,+st: W.State,+m: Nat) -> {again(k,O.running(ls,st),m) == O.running(ls,st) : W.Flow}:
  match k:
    case 0n: {==}
    case 1n+j: {==}

# Twenty digits fit between the base and the end of either half.
def base(second: Bool) -> Nat:
  match second:
    case True{}: 44n
    case False{}: 12n

def kept(+old: W.Locals,+ls: W.Locals,+k: Nat) -> Data:
  {W.get(ls,k) == W.get(old,k) : W.Slot}

# The loop changes only its position and the remaining value.
def Kept(+old: W.Locals,+ls: W.Locals) -> Type:
  kept(old,ls,2n) & kept(old,ls,3n) & kept(old,ls,4n) & kept(old,ls,5n) & kept(old,ls,6n) & kept(old,ls,13n)

type Site is Data:
  Site{old: W.Locals,second: Bool,xs: List<&2,Nat>,ys: List<&2,Nat>,n: Nat,cap: Nat,mem: W.Locals,m: Nat,answer: S.Value}

def origin(p: Site) -> W.Locals:
  match p:
    case Site{old,_,_,_,_,_,_,_,_}: old

def half(p: Site) -> Bool:
  match p:
    case Site{_,second,_,_,_,_,_,_,_}: second

def before(p: Site) -> List<&2,Nat>:
  match p:
    case Site{_,_,xs,_,_,_,_,_,_}: xs

def written(p: Site) -> List<&2,Nat>:
  match p:
    case Site{_,_,_,ys,_,_,_,_,_}: ys

def length(p: Site) -> Nat:
  match p:
    case Site{_,_,_,_,n,_,_,_,_}: n

def room(p: Site) -> Nat:
  match p:
    case Site{_,_,_,_,_,cap,_,_,_}: cap

def frame(p: Site) -> W.Locals:
  match p:
    case Site{_,_,_,_,_,_,mem,_,_}: mem

def modulus(p: Site) -> Nat:
  match p:
    case Site{_,_,_,_,_,_,_,m,_}: m

def answer_of(p: Site) -> S.Value:
  match p:
    case Site{_,_,_,_,_,_,_,_,answer}: answer

def reach(-go: W.Flow -> S.Value,+p: Site,f: W.Flow) -> Type:
  {go(f) == answer_of(p) : S.Value}

def stored(+p: Site,+zs: List<&2,Nat>,+at: Nat) -> W.State:
  O.writing(before(p),written(p),length(p),room(p),H.digits(zs,at,frame(p)))

def bottom(+p: Site) -> Nat:
  base(half(p))

# What follows the loop is proved for any final locals.
def Finish(-go: W.Flow -> S.Value,+p: Site,+ds: List<&2,Nat>) -> Type:
  @+ls:W.Locals -> @+j:Nat -> Kept(origin(p),ls) -> O.Holds(ls,7n,W.Frame{Nat.add(j,bottom(p))}) ->
    {Nat.add(S.count(ds),j) == 20n : Nat} -> reach(go,p,O.running(ls,stored(p,ds,Nat.add(j,bottom(p)))))

def Goal(-go: W.Flow -> S.Value,+p: Site,+j: Nat,+z: Nat,+ls: W.Locals,+x: Nat,+zs: List<&2,Nat>) -> Type:
  reach(go,p,again(Nat.add(j,z),W.scheduled(Nat.add(j,z),ops(),W.prefix(12n,ls),stored(p,zs,1n+Nat.add(j,bottom(p))),modulus(p)),modulus(p)))

def shift(+c: Nat,+i: Nat,+n: Nat,eq: {Nat.add(c,1n+i) == n : Nat}) -> {Nat.add(1n+c,i) == n : Nat}:
  %A.right_succ(c,i) : {_ == n : Nat}
  eq

def under(+c: Nat,+j: Nat,few: {Nat.add(c,1n+j) == 20n : Nat}) -> G.Le(j,19n):
  %few : Z.Below(j,_)
  %Equal.sym(Nat,Nat.add(c,1n+j),1n+Nat.add(c,j),A.right_succ(c,j)) : Z.Below(j,_)
  D.after_prefix(c,j)

def fits(+second: Bool,+j: Nat,low: G.Le(j,19n)) -> G.Le(Nat.add(j,base(second)),63n):
  match second:
    case True{}: G.right(44n,j,19n,low)
    case False{}: G.chain(Nat.add(j,12n),31n,63n,G.right(12n,j,19n,low),Unit{})

def inside(i: Nat,n: Nat,fit: Z.Below(i,1n+n)) -> {Nat.is_le(i,n) == True{} : Bool}:
  match i n:
    case 0n 0n: {==}
    case 1n+j 0n: G.absurd({Nat.is_le(1n+j,0n) == True{} : Bool},G.never(j,fit))
    case 0n 1n+_: {==}
    case 1n+j 1n+k: inside(j,k,fit)

def framed(+second: Bool,+c: Nat,+j: Nat,few: {Nat.add(c,1n+j) == 20n : Nat}) ->
  {Nat.is_le(Nat.add(Nat.add(j,base(second)),1n),64n) == True{} : Bool}:
  +i = Nat.add(j,base(second))
  %Equal.sym(Nat,Nat.add(i,1n),1n+i,A.swap(i,1n)) : {Nat.is_le(_,64n) == True{} : Bool}
  inside(i,63n,fits(second,j,under(c,j,few)))

# The next state is another turn, or the end of the number.
def Left(-go: W.Flow -> S.Value,+p: Site,+j: Nat,+z: Nat,+ls: W.Locals,+q: Nat,+zs: List<&2,Nat>) -> Type:
  +i = Nat.add(j,bottom(p))
  reach(go,p,again(Nat.add(j,z),Bool.pick(W.Flow,Bool.not(Nat.is_eq(q,0n)),W.Jump{0n,next(ls,i,q),stored(p,zs,i)},
    O.running(next(ls,i,q),stored(p,zs,i))),modulus(p)))

def Turns(-go: W.Flow -> S.Value,+p: Site,+j: Nat,+z: Nat) -> Type:
  @+ls:W.Locals -> @+x:Nat -> @+zs:List<&2,Nat> -> Kept(origin(p),ls) -> O.Holds(ls,7n,W.Frame{1n+Nat.add(j,bottom(p))}) ->
    O.Holds(ls,12n,W.Long{x}) -> Z.Below(x,K.power(1n+j,10n)) -> {Nat.add(S.count(zs),1n+j) == 20n : Nat} ->
    Finish(go,p,S.decimal(j,Nat.div(x,10n),Nat.add(48n,Nat.mod(x,10n)) <> zs)) -> Goal(go,p,j,z,ls,x,zs)

def ended(-go: W.Flow -> S.Value,+p: Site,+j: Nat,+z: Nat,+ls: W.Locals,+zs: List<&2,Nat>,same: Kept(origin(p),ls),
          few: {Nat.add(S.count(zs),j) == 20n : Nat},done: Finish(go,p,S.decimal(j,0n,zs))) -> Left(go,p,j,z,ls,0n,zs):
  last : Finish(go,p,zs) = %D.nothing(j,zs) : Finish(go,p,_)
    done
  %Equal.sym(W.Flow,again(Nat.add(j,z),O.running(next(ls,Nat.add(j,bottom(p)),0n),stored(p,zs,Nat.add(j,bottom(p)))),modulus(p)),
      O.running(next(ls,Nat.add(j,bottom(p)),0n),stored(p,zs,Nat.add(j,bottom(p)))),
      stops(Nat.add(j,z),next(ls,Nat.add(j,bottom(p)),0n),stored(p,zs,Nat.add(j,bottom(p))),modulus(p))) : reach(go,p,_)
  last(next(ls,Nat.add(j,bottom(p)),0n),j,same,{==},few)

def last(-go: W.Flow -> S.Value,+p: Site,+z: Nat,+ls: W.Locals,+q: Nat,+zs: List<&2,Nat>,same: Kept(origin(p),ls),
         few: {Nat.add(S.count(zs),0n) == 20n : Nat},small: Z.Below(q,1n),done: Finish(go,p,S.decimal(0n,q,zs))) -> Left(go,p,0n,z,ls,q,zs):
  match q:
    case 0n: ended(go,p,0n,z,ls,zs,same,few,done)
    case 1n++w: G.absurd(Left(go,p,0n,z,ls,1n+w,zs),G.never(w,small))

def longer(-go: W.Flow -> S.Value,+p: Site,+h: Nat,+z: Nat,+ls: W.Locals,+q: Nat,+zs: List<&2,Nat>,same: Kept(origin(p),ls),
           few: {Nat.add(S.count(zs),1n+h) == 20n : Nat},small: Z.Below(q,K.power(1n+h,10n)),done: Finish(go,p,S.decimal(1n+h,q,zs)),
           more: Turns(go,p,h,z)) -> Left(go,p,1n+h,z,ls,q,zs):
  match q:
    case 0n: ended(go,p,1n+h,z,ls,zs,same,few,done)
    case 1n++w: more(next(ls,1n+Nat.add(h,bottom(p)),1n+w),1n+w,zs,same,{==},{==},small,few,done)

# What a turn leaves is all that has to be proved for it.
def taken(-go: W.Flow -> S.Value,+p: Site,+j: Nat,+z: Nat,+ls: W.Locals,+x: Nat,+zs: List<&2,Nat>,at: O.Holds(ls,7n,W.Frame{1n+Nat.add(j,bottom(p))}),
          word: O.Holds(ls,12n,W.Long{x}),few: {Nat.add(S.count(zs),1n+j) == 20n : Nat},small: Z.Below(Nat.mod(x,10n),10n),
          left: Left(go,p,j,z,ls,Nat.div(x,10n),Nat.add(48n,Nat.mod(x,10n)) <> zs)) -> Goal(go,p,j,z,ls,x,zs):
  +i = Nat.add(j,bottom(p))
  +k = Nat.add(j,z)
  +q = Nat.div(x,10n)
  +r = Nat.mod(x,10n)
  +st = stored(p,zs,1n+i)
  +f = W.scheduled(k,ops(),W.prefix(12n,ls),st,modulus(p))
  +here = O.writing(before(p),written(p),length(p),room(p),W.SetAt{i,W.Small{ascii(r)},H.digits(zs,1n+i,frame(p))})
  +after = Bool.pick(W.Flow,Bool.not(Nat.is_eq(q,0n)),W.Jump{0n,next(ls,i,q),here},O.running(next(ls,i,q),here))
  %Equal.sym(W.Flow,again(k,f,modulus(p)),again(k,F.path(f),modulus(p)),through(k,f,modulus(p))) : reach(go,p,_)
  %Equal.sym(W.Flow,F.path(f),turned(i,q,W.Jump{0n,next(ls,i,q),here},O.running(next(ls,i,q),here)),
      turn(k,ls,i,x,before(p),written(p),length(p),room(p),H.digits(zs,1n+i,frame(p)),modulus(p),at,word)) :
    reach(go,p,again(k,_,modulus(p)))
  %Equal.sym(Bool,Nat.is_le(Nat.add(i,1n),64n),True{},framed(half(p),S.count(zs),j,few)) :
    reach(go,p,again(k,Bool.pick(W.Flow,_,after,W.Trap{}),modulus(p)))
  %Equal.sym(Nat,ascii(r),Nat.add(48n,r),digit(r,small)) :
    reach(go,p,again(k,Bool.pick(W.Flow,Bool.not(Nat.is_eq(q,0n)),
      W.Jump{0n,next(ls,i,q),O.writing(before(p),written(p),length(p),room(p),W.SetAt{i,W.Small{_},H.digits(zs,1n+i,frame(p))})},
      O.running(next(ls,i,q),O.writing(before(p),written(p),length(p),room(p),W.SetAt{i,W.Small{_},H.digits(zs,1n+i,frame(p))}))),modulus(p)))
  left

def Parts(+j: Nat,+x: Nat) -> Type:
  Z.Below(Nat.div(x,10n),K.power(j,10n)) & Z.Below(Nat.mod(x,10n),10n)

def parted(+j: Nat,+x: Nat,bound: Z.Below(x,K.power(1n+j,10n))) -> Parts(j,x):
  N.places(9n,K.power(j,10n),x,Nat.div(x,10n),Nat.mod(x,10n),bound,V.magnitude(x,9n))

# From any position the loop writes the remaining digits in order.
law visits:
  for -go: W.Flow -> S.Value
  for +p: Site
  for +j: Nat
  for +z: Nat
  for +ls: W.Locals
  for +x: Nat
  for +zs: List<&2,Nat>
  for same: Kept(origin(p),ls)
  for at: O.Holds(ls,7n,W.Frame{1n+Nat.add(j,bottom(p))})
  for word: O.Holds(ls,12n,W.Long{x})
  for parts: Parts(j,x)
  for +few: {Nat.add(S.count(zs),1n+j) == 20n : Nat}
  for done: Finish(go,p,S.decimal(j,Nat.div(x,10n),Nat.add(48n,Nat.mod(x,10n)) <> zs))
  Goal(go,p,j,z,ls,x,zs)

def visits(go,p,j,z,ls,x,zs,same,at,word,parts,few,done):
  match j:
    case 0n:
      (less,small) = parts
      taken(go,p,0n,z,ls,x,zs,at,word,few,small,
        last(go,p,z,ls,Nat.div(x,10n),Nat.add(48n,Nat.mod(x,10n)) <> zs,same,shift(S.count(zs),0n,20n,few),less,done))
    case 1n++h:
      (less,small) = parts
      taken(go,p,1n+h,z,ls,x,zs,at,word,few,small,
        longer(go,p,h,z,ls,Nat.div(x,10n),Nat.add(48n,Nat.mod(x,10n)) <> zs,same,shift(S.count(zs),1n+h,20n,few),less,done,
          ls2 => x2 => zs2 => same2 => at2 => word2 => small2 => few2 => done2 =>
            visits(go,p,h,z,ls2,x2,zs2,same2,at2,word2,parted(h,x2,small2),few2,done2)))
