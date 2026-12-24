import Base
import ./Bounds.bend as A
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./DecimalCapacity.bend as K
import ./DecimalSite.bend as H
import ./DecimalWrite.bend as D
import ./Fields.bend as Fi
import ./Grid.bend as G
import ./LocationAppend.bend as O
import ./LocationCode.bend as L
import ./LocationDigits.bend as I
import ./LocationSign.bend as N
import ./Parts.bend as P
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

def some(j: Nat,q: Nat,+z: Nat,+zs: List<&2,Nat>) -> {Nat.is_eq(S.count(S.decimal(j,q,z <> zs)),0n) == False{} : Bool}:
  match j q:
    case 0n 0n: {==}
    case 1n+_ 0n: {==}
    case 0n 1n+_: {==}
    case 1n+i 1n++y: some(i,Nat.div(1n+y,10n),Nat.add(48n,Nat.mod(1n+y,10n)),z <> zs)

def upto(+c: Nat,+j: Nat,few: {Nat.add(c,j) == 20n : Nat}) -> G.Le(c,20n):
  %few : G.Le(c,_)
  %Equal.sym(Nat,Nat.add(c,j),Nat.add(j,c),A.swap(c,j)) : G.Le(c,_)
  D.after_prefix(j,c)

def No(+b: Bool) -> Type:
  match b:
    case True{}: Unit
    case False{}: Empty

def few(+c: Nat,ne: {Nat.is_eq(c,0n) == False{} : Bool},le: G.Le(c,21n)) -> O.Few(c):
  match c:
    case 0n: G.absurd(O.Few(0n),%ne : No(_) Unit{})
    case 1n: Unit{}
    case 2n: Unit{}
    case 3n: Unit{}
    case 4n: Unit{}
    case 5n: Unit{}
    case 6n: Unit{}
    case 7n: Unit{}
    case 8n: Unit{}
    case 9n: Unit{}
    case 10n: Unit{}
    case 11n: Unit{}
    case 12n: Unit{}
    case 13n: Unit{}
    case 14n: Unit{}
    case 15n: Unit{}
    case 16n: Unit{}
    case 17n: Unit{}
    case 18n: Unit{}
    case 19n: Unit{}
    case 20n: Unit{}
    case 21n: Unit{}
    case 22n++r: G.absurd(O.Few(22n+r),G.never(r,le))

# Room for a number of at most twenty-one bytes.
def Room(+ys: List<&2,Nat>,+cap: Nat,+k: Nat) -> Type:
  G.Le(Nat.add(S.count(ys),k),cap)

def allowed(+a: Nat,+cap: Nat,le: G.Le(a,cap)) -> {True{} == Nat.is_le(a,cap) : Bool}:
  Fi.limit(a,cap,le)

def alone(+ys: List<&2,Nat>,+cap: Nat,+k: Nat,+c: Nat,room: Room(ys,cap,k),le: G.Le(c,k)) -> {True{} == Nat.is_le(c,cap) : Bool}:
  +n = S.count(ys)
  allowed(c,cap,G.chain(c,Nat.add(n,c),cap,D.after_prefix(n,c),G.chain(Nat.add(n,c),Nat.add(n,k),cap,G.left(n,c,k,le),room)))

def both(+ys: List<&2,Nat>,+cap: Nat,+k: Nat,+c: Nat,room: Room(ys,cap,k),le: G.Le(c,k)) -> {True{} == Nat.is_le(Nat.add(S.count(ys),c),cap) : Bool}:
  +n = S.count(ys)
  allowed(Nat.add(n,c),cap,G.chain(Nat.add(n,c),Nat.add(n,k),cap,G.left(n,c,k,le),room))

def counted(xs: List<&2,Nat>,+ys: List<&2,Nat>) -> {Nat.add(S.count(xs),S.count(ys)) == S.count(S.concat(xs,ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case x <> t:
      %counted(t,ys) : {1n+Nat.add(S.count(t),S.count(ys)) == 1n+_ : Nat}
      {==}

def text(+s: Bool,+w: Nat) -> List<&2,Nat>:
  +ds = S.decimal(19n,Nat.div(w,10n),[Nat.add(48n,Nat.mod(w,10n))])
  Bool.pick(List<&2,Nat>,s,45n <> ds,ds)

# Execution continues with the number appended. Three locals that later
# code reads are unchanged. The frame may hold anything.
def After(+tail: W.Code,+ls: W.Locals,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+cap: Nat,+m: Nat,+limit: Nat,+answer: S.Value) -> Type:
  @+ls2:W.Locals -> @+mem:W.Locals -> I.kept(ls,ls2,2n) & (I.kept(ls,ls2,3n) & I.kept(ls,ls2,13n)) ->
    {L.from(tail,O.running(ls2,O.state(xs,zs,cap,mem)),m,limit) == answer : S.Value}

type Place is Data:
  Place{second: Bool,ls: W.Locals,ptr: Nat,xs: List<&2,Nat>,ys: List<&2,Nat>,cap: Nat,m: Nat,limit: Nat,tail: W.Code,answer: S.Value}

# The digits stand at the end of their half of the frame. What remains
# is the append call.
def pushed(+second: Bool,+zs: List<&2,Nat>,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+tail: W.Code,+answer: S.Value,
           out: O.Holds(ls,4n,O.out(ptr,xs,cap)),end: O.Holds(ls,5n,W.Frame{O.end(second)}),+at: {W.get(ls,7n) == W.Frame{O.place(second,zs)} : W.Slot},
           small: O.Few(S.count(zs)) & O.Few(S.count(zs)),le: G.Le(S.count(zs),21n) & G.Le(S.count(zs),21n),room: Room(ys,cap,21n) & Room(ys,cap,21n),
           done: After(tail,ls,xs,S.concat(ys,zs),cap,m,limit,answer)) ->
  {L.from(N.seq(325n,9n,tail),O.running(ls,O.state(xs,ys,cap,H.digits(zs,O.place(second,zs),mem))),m,limit) == answer : S.Value}:
  (le1,le2) = le
  (r1,r2) = room
  +now : W.Locals = W.SetAt{5n,W.Offset{S.count(zs)},ls}
  +left = H.digits(zs,O.place(second,zs),mem)
  Equal.trans(S.Value,L.from(N.seq(325n,9n,tail),O.running(ls,O.state(xs,ys,cap,left)),m,limit),
    L.from(tail,O.finished(second,zs,now,xs,ys,cap,mem),m,limit),answer,
    N.appending(second,zs,ls,ptr,xs,ys,cap,mem,m,limit,tail,out,end,at,small,alone(ys,cap,21n,S.count(zs),r1,le1),both(ys,cap,21n,S.count(zs),r2,le2)),
    %Equal.sym(Nat,Nat.add(S.count(ys),S.count(zs)),S.count(S.concat(ys,zs)),counted(ys,zs)) :
      {L.from(tail,O.running(now,O.writing(xs,S.concat(ys,zs),_,cap,left)),m,limit) == answer : S.Value}
    done(now,left,({==},({==},{==}))))

# One less than the first position of the twenty digits.
def low(second: Bool) -> Nat:
  match second:
    case True{}: 43n
    case False{}: 11n

def raised(+second: Bool,+j: Nat) -> {Nat.add(j,I.base(second)) == 1n+Nat.add(j,low(second)) : Nat}:
  match second:
    case True{}: A.right_succ(j,43n)
    case False{}: A.right_succ(j,11n)

def closing(+second: Bool,+c: Nat) -> {Nat.sub(1n+Nat.add(20n,low(second)),1n+c) == Nat.sub(O.end(second),1n+c) : Nat}:
  match second:
    case True{}: {==}
    case False{}: {==}

def dashed(+second: Bool,+c: Nat,+j: Nat,few: {Nat.add(c,j) == 20n : Nat}) -> {Nat.add(j,low(second)) == Nat.sub(O.end(second),1n+c) : Nat}:
  +i = Nat.add(j,low(second))
  Equal.trans(Nat,i,Nat.sub(Nat.add(1n+c,i),1n+c),Nat.sub(O.end(second),1n+c),
    Equal.sym(Nat,Nat.sub(Nat.add(1n+c,i),1n+c),i,N.drop(1n+c,i)),
    %G.assoc(c,j,low(second)) : {Nat.sub(1n+_,1n+c) == Nat.sub(O.end(second),1n+c) : Nat}
    %Equal.sym(Nat,Nat.add(c,j),20n,few) : {Nat.sub(1n+Nat.add(_,low(second)),1n+c) == Nat.sub(O.end(second),1n+c) : Nat}
    closing(second,c))

def beneath(+second: Bool,+j: Nat,le: G.Le(j,20n)) -> G.Le(Nat.add(j,low(second)),63n):
  match second:
    case True{}: G.right(43n,j,20n,le)
    case False{}: G.chain(Nat.add(j,11n),31n,63n,G.right(11n,j,20n,le),Unit{})

def lower(+c: Nat,+j: Nat,few: {Nat.add(c,j) == 20n : Nat}) -> G.Le(j,20n):
  %few : G.Le(j,_)
  D.after_prefix(c,j)

def framed(+second: Bool,+j: Nat,le: G.Le(j,20n)) -> {Nat.is_le(Nat.add(Nat.add(j,low(second)),1n),64n) == True{} : Bool}:
  +i = Nat.add(j,low(second))
  %Equal.sym(Nat,Nat.add(i,1n),1n+i,A.swap(i,1n)) : {Nat.is_le(_,64n) == True{} : Bool}
  I.inside(i,63n,beneath(second,j,le))

# The digits with or without a sign, ready to be appended.
def close(+s: Bool,+second: Bool,+ds: List<&2,Nat>,+j: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+tail: W.Code,+answer: S.Value,
          out: O.Holds(ls,4n,O.out(ptr,xs,cap)),end: O.Holds(ls,5n,W.Frame{O.end(second)}),+at: {W.get(ls,7n) == W.Frame{1n+Nat.add(j,low(second))} : W.Slot},
          +spot: {1n+Nat.add(j,low(second)) == O.place(second,ds) : Nat},
          +sum: {Nat.add(S.count(ds),j) == 20n : Nat},+ne: {Nat.is_eq(S.count(ds),0n) == False{} : Bool},room: Room(ys,cap,21n) & Room(ys,cap,21n),
          done: After(tail,ls,xs,S.concat(ys,Bool.pick(List<&2,Nat>,s,45n <> ds,ds)),cap,m,limit,answer)) ->
  {L.from(N.seq(325n,9n,tail),N.signed(s,Nat.add(j,low(second)),ls,xs,ys,S.count(ys),cap,H.digits(ds,1n+Nat.add(j,low(second)),mem)),m,limit) == answer : S.Value}:
  match s:
    case False{}:
      +c = S.count(ds)
      %Equal.sym(Nat,1n+Nat.add(j,low(second)),O.place(second,ds),spot) :
        {L.from(N.seq(325n,9n,tail),O.running(ls,O.state(xs,ys,cap,H.digits(ds,_,mem))),m,limit) == answer : S.Value}
      pushed(second,ds,ls,ptr,xs,ys,cap,mem,m,limit,tail,answer,out,end,%spot : {W.get(ls,7n) == W.Frame{_} : W.Slot} at,
        (few(c,ne,A.weaken(c,21n,upto(c,j,sum))),few(c,ne,A.weaken(c,21n,upto(c,j,sum)))),
        (A.weaken(c,21n,upto(c,j,sum)),A.weaken(c,21n,upto(c,j,sum))),room,done)
    case True{}:
      +i = Nat.add(j,low(second))
      +c = S.count(ds)
      +zs : List<&2,Nat> = 45n <> ds
      +now : W.Locals = W.SetAt{7n,W.Frame{i},ls}
      +eq = dashed(second,c,j,sum)
      %Equal.sym(Bool,Nat.is_le(Nat.add(i,1n),64n),True{},framed(second,j,lower(c,j,sum))) :
        {L.from(N.seq(325n,9n,tail),Bool.pick(W.Flow,_,O.running(now,O.state(xs,ys,cap,H.digits(zs,i,mem))),W.Trap{}),m,limit) == answer : S.Value}
      %Equal.sym(Nat,i,O.place(second,zs),eq) :
        {L.from(N.seq(325n,9n,tail),O.running(W.SetAt{7n,W.Frame{_},ls},O.state(xs,ys,cap,H.digits(zs,_,mem))),m,limit) == answer : S.Value}
      pushed(second,zs,W.SetAt{7n,W.Frame{O.place(second,zs)},ls},ptr,xs,ys,cap,mem,m,limit,tail,answer,out,end,{==},
        (few(1n+c,{==},upto(c,j,sum)),few(1n+c,{==},upto(c,j,sum))),(upto(c,j,sum),upto(c,j,sum)),room,done)

def enter(+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat,+tail: W.Code) ->
  {L.from(N.seq(322n,12n,tail),O.running(ls,st),m,limit) ==
   L.from(N.seq(323n,11n,tail),I.again(Nat.add(limit,11n),W.Jump{0n,ls,st},m),m,limit) : S.Value}:
  +f = W.rounds(Nat.add(limit,11n),I.ops(),W.Jump{0n,ls,st},m)
  L.forward(J.prefix(L.piece(322n,1n)),N.seq(323n,11n,tail),O.running(ls,st),F.path(f),m,limit,
    %Equal.sym(W.Flow,W.limited_in(W.End{},f,m,limit,L.budget()),f,F.end_limit(f,m,L.budget(),limit)) : {F.path(_) == F.path(f) : W.Flow}
    {==})

def top(second: Bool) -> {W.Frame{O.end(second)} == W.Frame{1n+Nat.add(19n,I.base(second))} : W.Slot}:
  match second:
    case True{}: {==}
    case False{}: {==}

def joined(+old: W.Locals,+ls: W.Locals,+ls2: W.Locals,k2: I.kept(old,ls,2n),k3: I.kept(old,ls,3n),k13: I.kept(old,ls,13n),
           same: I.kept(ls,ls2,2n) & (I.kept(ls,ls2,3n) & I.kept(ls,ls2,13n))) -> I.kept(old,ls2,2n) & (I.kept(old,ls2,3n) & I.kept(old,ls2,13n)):
  (a,b,c) = same
  (Equal.trans(W.Slot,W.get(ls2,2n),W.get(ls,2n),W.get(old,2n),a,k2),
   (Equal.trans(W.Slot,W.get(ls2,3n),W.get(ls,3n),W.get(old,3n),b,k3),
    Equal.trans(W.Slot,W.get(ls2,13n),W.get(ls,13n),W.get(old,13n),c,k13)))

def later(+tail: W.Code,+old: W.Locals,+ls: W.Locals,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+cap: Nat,+m: Nat,+limit: Nat,+answer: S.Value,
          +k2: I.kept(old,ls,2n),+k3: I.kept(old,ls,3n),+k13: I.kept(old,ls,13n),done: After(tail,old,xs,zs,cap,m,limit,answer)) ->
  After(tail,ls,xs,zs,cap,m,limit,answer):
  ls2 => mem => same => done(ls2,mem,joined(old,ls,ls2,k2,k3,k13,same))

# From the last digit to the end of the append call.
def finish(+s: Bool,+second: Bool,+w: Nat,+old: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+tail: W.Code,+answer: S.Value,
           +out: O.Holds(old,4n,O.out(ptr,xs,cap)),+end: O.Holds(old,5n,W.Frame{O.end(second)}),+flag: O.Holds(old,6n,W.Flag{s}),
           room: Room(ys,cap,21n) & Room(ys,cap,21n),done: After(tail,old,xs,S.concat(ys,text(s,w)),cap,m,limit,answer),
           +ls: W.Locals,+j: Nat,same: I.Kept(old,ls),+at: O.Holds(ls,7n,W.Frame{Nat.add(j,I.base(second))}),
           +sum: {Nat.add(S.count(S.decimal(19n,Nat.div(w,10n),[Nat.add(48n,Nat.mod(w,10n))])),j) == 20n : Nat}) ->
  {L.from(N.seq(323n,11n,tail),O.running(ls,O.state(xs,ys,cap,H.digits(S.decimal(19n,Nat.div(w,10n),[Nat.add(48n,Nat.mod(w,10n))]),Nat.add(j,I.base(second)),mem))),m,limit) == answer : S.Value}:
  (k2,k3,k4,k5,k6,k13) = same
  +ds = S.decimal(19n,Nat.div(w,10n),[Nat.add(48n,Nat.mod(w,10n))])
  +i = Nat.add(j,low(second))
  +p = Nat.add(j,I.base(second))
  +n = S.count(ys)
  +up = raised(second,j)
  +here : O.Holds(ls,7n,W.Frame{1n+i}) = %up : {W.get(ls,7n) == W.Frame{_} : W.Slot} at
  %Equal.sym(Nat,p,1n+i,up) :
    {L.from(N.seq(323n,11n,tail),O.running(ls,O.state(xs,ys,cap,H.digits(ds,_,mem))),m,limit) == answer : S.Value}
  +st = O.state(xs,ys,cap,H.digits(ds,1n+i,mem))
  Equal.trans(S.Value,L.from(N.seq(323n,11n,tail),O.running(ls,st),m,limit),
    L.from(N.seq(325n,9n,tail),N.signed(s,i,ls,xs,ys,n,cap,H.digits(ds,1n+i,mem)),m,limit),answer,
    L.forward(J.prefix(L.piece(323n,2n)),N.seq(325n,9n,tail),O.running(ls,st),N.signed(s,i,ls,xs,ys,n,cap,H.digits(ds,1n+i,mem)),m,limit,
      N.signs(s,i,ls,xs,ys,n,cap,H.digits(ds,1n+i,mem),m,limit,Equal.trans(W.Slot,W.get(ls,6n),W.get(old,6n),W.Flag{s},k6,flag),here)),
    close(s,second,ds,j,ls,ptr,xs,ys,cap,mem,m,limit,tail,answer,
      Equal.trans(W.Slot,W.get(ls,4n),W.get(old,4n),O.out(ptr,xs,cap),k4,out),
      Equal.trans(W.Slot,W.get(ls,5n),W.get(old,5n),W.Frame{O.end(second)},k5,end),here,
      Equal.trans(Nat,1n+i,p,O.place(second,ds),Equal.sym(Nat,p,1n+i,up),N.placed(second,S.count(ds),j,sum)),
      sum,some(19n,Nat.div(w,10n),Nat.add(48n,Nat.mod(w,10n)),[]),room,later(tail,old,ls,xs,S.concat(ys,text(s,w)),cap,m,limit,answer,k2,k3,k13,done)))

# A complete number, from its first digit to the end of its append call.
def number(+s: Bool,+second: Bool,+w: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+z: Nat,+tail: W.Code,+answer: S.Value,
           rounds: {Nat.add(limit,11n) == Nat.add(20n,z) : Nat},fit: Z.Below(w,Z.weight(64n)),
           +out: O.Holds(ls,4n,O.out(ptr,xs,cap)),+end: O.Holds(ls,5n,W.Frame{O.end(second)}),+flag: O.Holds(ls,6n,W.Flag{s}),
           at: O.Holds(ls,7n,W.Frame{O.end(second)}),word: O.Holds(ls,12n,W.Long{w}),
           room: Room(ys,cap,21n) & Room(ys,cap,21n),done: After(tail,ls,xs,S.concat(ys,text(s,w)),cap,m,limit,answer)) ->
  {L.from(N.seq(322n,12n,tail),O.running(ls,O.state(xs,ys,cap,mem)),m,limit) == answer : S.Value}:
  +st = O.state(xs,ys,cap,mem)
  %Equal.sym(S.Value,L.from(N.seq(322n,12n,tail),O.running(ls,st),m,limit),
      L.from(N.seq(323n,11n,tail),I.again(Nat.add(limit,11n),W.Jump{0n,ls,st},m),m,limit),enter(ls,st,m,limit,tail)) : {_ == answer : S.Value}
  %Equal.sym(Nat,Nat.add(limit,11n),Nat.add(20n,z),rounds) :
    {L.from(N.seq(323n,11n,tail),I.again(_,W.Jump{0n,ls,st},m),m,limit) == answer : S.Value}
  I.visits(f => L.from(N.seq(323n,11n,tail),f,m,limit),I.Site{ls,second,xs,ys,S.count(ys),cap,mem,m,answer},19n,z,ls,w,[],
    ({==},({==},({==},({==},({==},{==}))))),Equal.trans(W.Slot,W.get(ls,7n),W.Frame{O.end(second)},W.Frame{1n+Nat.add(19n,I.base(second))},at,top(second)),word,
    I.parted(19n,w,K.capacity(w,fit)),{==},
    ls2 => j => same => here => sum => finish(s,second,w,ls,ptr,xs,ys,cap,mem,m,limit,tail,answer,out,end,flag,room,done,ls2,j,same,here,sum))
