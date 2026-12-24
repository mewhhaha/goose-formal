import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./Grid.bend as G
import ./DecimalWrite.bend as D
import ./LebWrite.bend as E
import ./LocationAppend.bend as O
import ./LocationCode.bend as L
import ./LocationDigits.bend as I
import ./LocationNumber.bend as M
import ./LocationSign.bend as N
import ./LocationWrite.bend as R
import ./Bounds.bend as A
import ./Parts.bend as P
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Residue.bend as Re
import ./Target.bend as T
import ./Wasm.bend as W

# The text of a number is the source text of its 64-bit pattern.
def spelled(+w: Nat) -> {S.decimal(19n,Nat.div(w,10n),[Nat.add(48n,Nat.mod(w,10n))]) == S.digits_of(20n,w) : List<&2,Nat>}:
  match w:
    case 0n: {==}
    case 1n+y: {==}

def order(+h: Bool,+v: Nat) -> {Cmp.is_lt(Z.order(h,False{},v,0n)) == h : Bool}:
  match h v:
    case True{} _: {==}
    case False{} 0n: {==}
    case False{} 1n+_: {==}

def spelling(+s: Bool,+v: Nat) ->
  {R.words(s,v) == Bool.pick(List<&2,Nat>,s,45n <> S.digits_of(20n,S.difference(64n,0n,v)),S.digits_of(20n,v)) : List<&2,Nat>}:
  match s:
    case True{}:
      %spelled(S.difference(64n,0n,v)) : {R.words(True{},v) == 45n <> _ : List<&2,Nat>}
      {==}
    case False{}: spelled(v)

def numeral(+v: Nat) -> {R.words(R.negative(v),v) == S.signed_digits(v) : List<&2,Nat>}:
  %order(Z.high(63n,v),v) :
    {R.words(R.negative(v),v) == Bool.pick(List<&2,Nat>,_,45n <> S.digits_of(20n,S.difference(64n,0n,v)),S.digits_of(20n,v)) : List<&2,Nat>}
  spelling(R.negative(v),v)

# A colon needs one free byte.
def spare(second: Bool) -> Nat:
  match second:
    case True{}: 12n
    case False{}: 14n

def pushed(+second: Bool,+n: Nat,+ptr: Nat,+xs: List<&2,Nat>,+cap: Nat,+ls: W.Locals) -> W.Locals:
  +low : W.Locals = W.SetAt{spare(second),W.Long{1n},W.SetAt{6n,W.Used{1n+n,cap},W.SetAt{5n,W.Small{58n},W.SetAt{4n,O.out(ptr,xs,cap),ls}}}}
  W.SetAt{9n,W.Frontier{Nat.add(n,1n),cap},W.SetAt{8n,W.Frontier{n,cap},W.SetAt{7n,W.Pool{},low}}}

def checked(+a: Bool,+b: Bool,+same: Bool,x: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,a,Bool.pick(W.Flow,b,Bool.pick(W.Flow,b,Bool.pick(W.Flow,Bool.and(same,a),x,W.Trap{}),W.Trap{}),W.Trap{}),W.Trap{})

def cleared(+a: Bool,+b: Bool,+same: Bool,+x: W.Flow,p: {True{} == a : Bool},q: {True{} == b : Bool},r: {True{} == same : Bool}) ->
  {checked(a,b,same,x) == x : W.Flow}:
  %p : {checked(_,b,same,x) == x : W.Flow}
  %q : {checked(True{},_,same,x) == x : W.Flow}
  %r : {checked(True{},True{},_,x) == x : W.Flow}
  {==}

def start(second: Bool) -> Nat:
  match second:
    case True{}: 334n
    case False{}: 242n

def longer(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals) -> W.State:
  +n = S.count(ys)
  W.Writing{W.Saved{},xs,S.append(ys,58n),1n+n,Nat.add(n,1n),cap,W.Area{64n,mem,W.Apart{}}}

def colon(+second: Bool,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,out: O.Holds(ls,2n,O.out(ptr,xs,cap))) ->
  {F.path(L.part(J.emit(J.prefix(L.piece(start(second),62n)),W.End{}),O.running(ls,O.state(xs,ys,cap,mem)),m,limit)) ==
   checked(Nat.is_lt(S.count(ys),cap),Nat.is_le(Nat.add(S.count(ys),1n),cap),Nat.is_eq(S.count(ys),S.count(ys)),
     O.running(pushed(second,S.count(ys),ptr,xs,cap,ls),longer(xs,ys,cap,mem))) : W.Flow}:
  match second:
    case False{}:
      %Equal.sym(W.Slot,W.get(ls,2n),O.out(ptr,xs,cap),out) :
        {F.path(L.part(L.piece(243n,61n),W.push(_,ls,W.EmptyStack{},O.state(xs,ys,cap,mem)),m,limit)) ==
         checked(Nat.is_lt(S.count(ys),cap),Nat.is_le(Nat.add(S.count(ys),1n),cap),Nat.is_eq(S.count(ys),S.count(ys)),
           O.running(pushed(False{},S.count(ys),ptr,xs,cap,ls),longer(xs,ys,cap,mem))) : W.Flow}
      {==}
    case True{}:
      %Equal.sym(W.Slot,W.get(ls,2n),O.out(ptr,xs,cap),out) :
        {F.path(L.part(L.piece(335n,61n),W.push(_,ls,W.EmptyStack{},O.state(xs,ys,cap,mem)),m,limit)) ==
         checked(Nat.is_lt(S.count(ys),cap),Nat.is_le(Nat.add(S.count(ys),1n),cap),Nat.is_eq(S.count(ys),S.count(ys)),
           O.running(pushed(True{},S.count(ys),ptr,xs,cap,ls),longer(xs,ys,cap,mem))) : W.Flow}
      {==}

# Both counters again equal the number of bytes.
def counts(+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals) -> {longer(xs,ys,cap,mem) == O.state(xs,S.concat(ys,[58n]),cap,mem) : W.State}:
  +n = S.count(ys)
  +area : W.Workspace = W.Area{64n,mem,W.Apart{}}
  %M.counted(ys,[58n]) : {longer(xs,ys,cap,mem) == W.Writing{W.Saved{},xs,S.concat(ys,[58n]),_,_,cap,area} : W.State}
  %E.last(ys,58n) : {longer(xs,ys,cap,mem) == W.Writing{W.Saved{},xs,_,Nat.add(n,1n),Nat.add(n,1n),cap,area} : W.State}
  %Equal.sym(Nat,Nat.add(n,1n),1n+n,A.swap(n,1n)) : {W.Writing{W.Saved{},xs,S.append(ys,58n),1n+n,Nat.add(n,1n),cap,area} ==
    W.Writing{W.Saved{},xs,S.append(ys,58n),_,Nat.add(n,1n),cap,area} : W.State}
  {==}

def below(+a: Nat,+b: Nat,le: G.Le(Nat.add(a,1n),b)) -> {True{} == Nat.is_lt(a,b) : Bool}:
  Equal.sym(Bool,Nat.is_lt(a,b),True{},Re.smaller(a,b,%A.swap(a,1n) : Z.Below(_,1n+b)
    le))

def coloned(+second: Bool,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+tail: W.Code,+answer: S.Value,
            out: O.Holds(ls,2n,O.out(ptr,xs,cap)),room: M.Room(ys,cap,1n) & M.Room(ys,cap,1n),
            done: {L.from(tail,O.running(pushed(second,S.count(ys),ptr,xs,cap,ls),O.state(xs,S.concat(ys,[58n]),cap,mem)),m,limit) == answer : S.Value}) ->
  {L.from(N.seq(start(second),62n,tail),O.running(ls,O.state(xs,ys,cap,mem)),m,limit) == answer : S.Value}:
  (r1,r2) = room
  +n = S.count(ys)
  +good = O.running(pushed(second,n,ptr,xs,cap,ls),longer(xs,ys,cap,mem))
  +f = O.running(ls,O.state(xs,ys,cap,mem))
  +tests = checked(Nat.is_lt(n,cap),Nat.is_le(Nat.add(n,1n),cap),Nat.is_eq(n,n),good)
  Equal.trans(S.Value,L.from(N.seq(start(second),62n,tail),f,m,limit),L.from(tail,good,m,limit),answer,
    L.forward(J.prefix(L.piece(start(second),62n)),tail,f,good,m,limit,
      Equal.trans(W.Flow,F.path(L.part(J.emit(J.prefix(L.piece(start(second),62n)),W.End{}),f,m,limit)),tests,good,colon(second,ls,ptr,xs,ys,cap,mem,m,limit,out),
        cleared(Nat.is_lt(n,cap),Nat.is_le(Nat.add(n,1n),cap),Nat.is_eq(n,n),good,below(n,cap,r1),M.allowed(Nat.add(n,1n),cap,r2),P.valid(n)))),
    %Equal.sym(W.State,longer(xs,ys,cap,mem),O.state(xs,S.concat(ys,[58n]),cap,mem),counts(xs,ys,cap,mem)) :
      {L.from(tail,O.running(pushed(second,n,ptr,xs,cap,ls),_),m,limit) == answer : S.Value}
    done)

def copying(second: Bool) -> J.Prefix:
  match second:
    case True{}: J.prefix(L.piece(400n,8n))
    case False{}: J.prefix(L.piece(308n,4n))

def value(second: Bool) -> Nat:
  match second:
    case True{}: 13n
    case False{}: 12n

def primes(+second: Bool,+v: Nat,+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat,frame: O.Holds(ls,3n,W.Frame{0n}),word: O.Holds(ls,value(second),W.Long{v})) ->
  {F.path(L.part(J.emit(copying(second),W.End{}),O.running(ls,st),m,limit)) == O.running(R.primed(second,v,ls),st) : W.Flow}:
  match second:
    case True{}: R.back(ls,st,v,m,limit,frame,word)
    case False{}: R.front(ls,st,v,m,limit,frame)

def holding(+second: Bool,+v: Nat,+ls: W.Locals,word: O.Holds(ls,value(second),W.Long{v})) -> O.Holds(R.primed(second,v,ls),12n,W.Long{v}):
  match second:
    case True{}: {==}
    case False{}: word

def writes(+second: Bool,+tail: W.Code) -> W.Code:
  N.seq(304n,4n,J.emit(copying(second),N.seq(312n,10n,N.seq(322n,12n,tail))))

def kept_word(+second: Bool,+v: Nat,+ptr: Nat,+xs: List<&2,Nat>,+cap: Nat,+ls: W.Locals,word: O.Holds(ls,value(second),W.Long{v})) ->
  O.Holds(W.SetAt{4n,O.out(ptr,xs,cap),ls},value(second),W.Long{v}):
  match second:
    case True{}: word
    case False{}: word

# One number of the location, from its setup to its append call.
def wrote(+second: Bool,+v: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+z: Nat,+tail: W.Code,+answer: S.Value,
          rounds: {Nat.add(limit,11n) == Nat.add(20n,z) : Nat},fit: Z.Below(v,Z.weight(64n)),out: O.Holds(ls,2n,O.out(ptr,xs,cap)),
          frame: O.Holds(ls,3n,W.Frame{0n}),+word: O.Holds(ls,value(second),W.Long{v}),room: M.Room(ys,cap,21n) & M.Room(ys,cap,21n),
          done: M.After(tail,ls,xs,S.concat(ys,S.signed_digits(v)),cap,m,limit,answer)) ->
  {L.from(writes(second,tail),O.running(ls,O.state(xs,ys,cap,mem)),m,limit) == answer : S.Value}:
  +st = O.state(xs,ys,cap,mem)
  +l4 : W.Locals = W.SetAt{4n,O.out(ptr,xs,cap),ls}
  +s = R.negative(v)
  +c3 = N.seq(312n,10n,N.seq(322n,12n,tail))
  +c2 = J.emit(copying(second),c3)
  +f0 = O.running(ls,st)
  +f1 = O.running(l4,st)
  +f2 = O.running(R.primed(second,v,l4),st)
  +f3 = O.running(R.begun(second,s,v,l4),st)
  Equal.trans(S.Value,L.from(writes(second,tail),f0,m,limit),L.from(c2,f1,m,limit),answer,
    L.forward(J.prefix(L.piece(304n,4n)),c2,f0,f1,m,limit,R.resolved(ls,ptr,xs,ys,cap,mem,m,limit,out)),
    Equal.trans(S.Value,L.from(c2,f1,m,limit),L.from(c3,f2,m,limit),answer,
      L.forward(copying(second),c3,f1,f2,m,limit,primes(second,v,l4,st,m,limit,frame,kept_word(second,v,ptr,xs,cap,ls,word))),
      Equal.trans(S.Value,L.from(c3,f2,m,limit),L.from(N.seq(322n,12n,tail),f3,m,limit),answer,
        L.forward(J.prefix(L.piece(312n,10n)),N.seq(322n,12n,tail),f2,f3,m,limit,
          R.begins(second,v,l4,xs,ys,cap,mem,m,limit,holding(second,v,l4,kept_word(second,v,ptr,xs,cap,ls,word)))),
        R.numbered(second,s,v,l4,ptr,xs,ys,cap,mem,m,limit,z,tail,answer,rounds,fit,{==},holding(second,v,l4,kept_word(second,v,ptr,xs,cap,ls,word)),room,
          %Equal.sym(List<&2,Nat>,R.words(s,v),S.signed_digits(v),numeral(v)) : M.After(tail,l4,xs,S.concat(ys,_),cap,m,limit,answer)
          done))))

# The end of the line leaves the inner blocks and restores the frame.
def ends(+ls: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,frame: O.Holds(ls,3n,W.Frame{0n})) ->
  {L.closed(W.Jump{0n,ls,O.state(xs,ys,cap,mem)},m,limit) == S.Good{S.Buffer{xs,ys}} : S.Value}:
  +n = S.count(ys)
  %Equal.sym(W.Slot,W.get(ls,3n),W.Frame{0n},frame) :
    {W.observe(L.part(C.after(22n,T.code()),W.push(_,ls,W.EmptyStack{},O.state(xs,ys,cap,mem)),m,limit)) == S.Good{S.Buffer{xs,ys}} : S.Value}
  %P.valid(n) : {S.choose(S.bit(Bool.and(_,_)),S.Good{S.Buffer{xs,ys}},S.Fault{}) == S.Good{S.Buffer{xs,ys}} : S.Value}
  {==}

# The complete ending of a known line, with its two numbers.
def tailed(+ys: List<&2,Nat>,+l: Nat,+c: Nat) -> List<&2,Nat>:
  S.concat(S.concat(S.concat(S.concat(ys,[58n]),S.signed_digits(l)),[58n]),S.signed_digits(c))

def size(j: Nat,q: Nat,+zs: List<&2,Nat>) -> G.Le(S.count(S.decimal(j,q,zs)),Nat.add(j,S.count(zs))):
  match j q:
    case 0n 0n: Re.self(S.count(zs))
    case 0n 1n+_: Re.self(S.count(zs))
    case 1n+ +i 0n: D.after_prefix(1n+i,S.count(zs))
    case 1n+ +i 1n++y:
      +d = Nat.add(48n,Nat.mod(1n+y,10n))
      %A.right_succ(i,S.count(zs)) : G.Le(S.count(S.decimal(i,Nat.div(1n+y,10n),d <> zs)),_)
      size(i,Nat.div(1n+y,10n),d <> zs)

def sized(+s: Bool,+v: Nat) -> G.Le(S.count(R.words(s,v)),21n):
  match s:
    case True{}:
      +w = S.difference(64n,0n,v)
      size(19n,Nat.div(w,10n),[Nat.add(48n,Nat.mod(w,10n))])
    case False{}:
      +c = S.count(S.decimal(19n,Nat.div(v,10n),[Nat.add(48n,Nat.mod(v,10n))]))
      A.weaken(c,21n,size(19n,Nat.div(v,10n),[Nat.add(48n,Nat.mod(v,10n))]))

def short(+v: Nat) -> G.Le(S.count(S.signed_digits(v)),21n):
  %numeral(v) : G.Le(S.count(_),21n)
  sized(R.negative(v),v)

# Free space as a test result, which can be used more than once.
def Free(+ys: List<&2,Nat>,+cap: Nat,+k: Nat) -> Data:
  {Nat.is_lt(Nat.add(S.count(ys),k),1n+cap) == True{} : Bool}

def free(+ys: List<&2,Nat>,+cap: Nat,+k: Nat,eq: Free(ys,cap,k)) -> M.Room(ys,cap,k):
  Re.below(Nat.add(S.count(ys),k),1n+cap,
    %Equal.sym(Bool,Nat.is_lt(Nat.add(S.count(ys),k),1n+cap),True{},eq) : A.Truth(_)
    Unit{})

# Less space than there is.
def part(+ys: List<&2,Nat>,+cap: Nat,+a: Nat,+b: Nat,eq: Free(ys,cap,b),le: G.Le(a,b)) -> M.Room(ys,cap,a):
  +n = S.count(ys)
  G.chain(Nat.add(n,a),Nat.add(n,b),cap,G.left(n,a,b,le),free(ys,cap,b,eq))

def used(+ys: List<&2,Nat>,+zs: List<&2,Nat>,+cap: Nat,+a: Nat,+b: Nat,eq: Free(ys,cap,Nat.add(a,b)),le: G.Le(S.count(zs),a)) -> Free(S.concat(ys,zs),cap,b):
  +n = S.count(ys)
  +c = S.count(zs)
  %M.counted(ys,zs) : {Nat.is_lt(Nat.add(_,b),1n+cap) == True{} : Bool}
  %Equal.sym(Nat,Nat.add(Nat.add(n,c),b),Nat.add(n,Nat.add(c,b)),G.assoc(n,c,b)) : {Nat.is_lt(_,1n+cap) == True{} : Bool}
  Re.smaller(Nat.add(n,Nat.add(c,b)),1n+cap,part(ys,cap,Nat.add(c,b),Nat.add(a,b),eq,G.right(b,c,a,le)))

def Ending(+ls: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+bytes: List<&2,Nat>) -> Type:
  {L.from(C.after(334n,L.line()),O.running(ls,O.state(xs,ys,cap,mem)),m,limit) == S.Good{S.Buffer{xs,bytes}} : S.Value}

def third(+old: W.Locals,+ls: W.Locals,same: I.kept(old,ls,2n) & (I.kept(old,ls,3n) & I.kept(old,ls,13n))) -> I.kept(old,ls,3n):
  (_,b,_) = same
  b

def ended(+old: W.Locals,+ls: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,
          frame: O.Holds(old,3n,W.Frame{0n}),same: I.kept(old,ls,2n) & (I.kept(old,ls,3n) & I.kept(old,ls,13n))) ->
  {L.from(C.after(430n,L.line()),O.running(ls,O.state(xs,ys,cap,mem)),m,limit) == S.Good{S.Buffer{xs,ys}} : S.Value}:
  ends(ls,xs,ys,cap,mem,m,limit,Equal.trans(W.Slot,W.get(ls,3n),W.get(old,3n),W.Frame{0n},third(old,ls,same),frame))

# The second colon and the column.
def column(+c: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+z: Nat,
           rounds: {Nat.add(limit,11n) == Nat.add(20n,z) : Nat},fit: Z.Below(c,Z.weight(64n)),+out: O.Holds(ls,2n,O.out(ptr,xs,cap)),
           +frame: O.Holds(ls,3n,W.Frame{0n}),+word: O.Holds(ls,13n,W.Long{c}),+room: Free(ys,cap,22n)) ->
  Ending(ls,xs,ys,cap,mem,m,limit,S.concat(S.concat(ys,[58n]),S.signed_digits(c))):
  +answer : S.Value = S.Good{S.Buffer{xs,S.concat(S.concat(ys,[58n]),S.signed_digits(c))}}
  +more = S.concat(ys,[58n])
  +next = pushed(True{},S.count(ys),ptr,xs,cap,ls)
  +left : Free(more,cap,21n) = used(ys,[58n],cap,1n,21n,room,Unit{})
  coloned(True{},ls,ptr,xs,ys,cap,mem,m,limit,writes(True{},C.after(430n,L.line())),answer,out,
    (part(ys,cap,1n,22n,room,Unit{}),part(ys,cap,1n,22n,room,Unit{})),
    wrote(True{},c,next,ptr,xs,more,cap,mem,m,limit,z,C.after(430n,L.line()),answer,rounds,fit,out,frame,word,
      (free(more,cap,21n,left),free(more,cap,21n,left)),
      ls2 => mem2 => same => ended(next,ls2,xs,S.concat(more,S.signed_digits(c)),cap,mem2,m,limit,frame,same)))

def following(+c: Nat,+old: W.Locals,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+z: Nat,
              rounds: {Nat.add(limit,11n) == Nat.add(20n,z) : Nat},fit: Z.Below(c,Z.weight(64n)),out: O.Holds(old,2n,O.out(ptr,xs,cap)),
              frame: O.Holds(old,3n,W.Frame{0n}),word: O.Holds(old,13n,W.Long{c}),room: Free(ys,cap,22n),
              same: I.kept(old,ls,2n) & (I.kept(old,ls,3n) & I.kept(old,ls,13n))) ->
  Ending(ls,xs,ys,cap,mem,m,limit,S.concat(S.concat(ys,[58n]),S.signed_digits(c))):
  (a,b,d) = same
  column(c,ls,ptr,xs,ys,cap,mem,m,limit,z,rounds,fit,Equal.trans(W.Slot,W.get(ls,2n),W.get(old,2n),O.out(ptr,xs,cap),a,out),
    Equal.trans(W.Slot,W.get(ls,3n),W.get(old,3n),W.Frame{0n},b,frame),Equal.trans(W.Slot,W.get(ls,13n),W.get(old,13n),W.Long{c},d,word),room)

# Both numbers after the loop over the text.
def numbers(+l: Nat,+c: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+z: Nat,
            +rounds: {Nat.add(limit,11n) == Nat.add(20n,z) : Nat},fits: Z.Below(l,Z.weight(64n)) & Z.Below(c,Z.weight(64n)),+out: O.Holds(ls,2n,O.out(ptr,xs,cap)),
            +frame: O.Holds(ls,3n,W.Frame{0n}),+line: O.Holds(ls,12n,W.Long{l}),+word: O.Holds(ls,13n,W.Long{c}),+room: Free(ys,cap,44n)) ->
  {L.from(C.after(242n,L.line()),O.running(ls,O.state(xs,ys,cap,mem)),m,limit) == S.Good{S.Buffer{xs,tailed(ys,l,c)}} : S.Value}:
  (fl,fc) = fits
  +answer : S.Value = S.Good{S.Buffer{xs,tailed(ys,l,c)}}
  +more = S.concat(ys,[58n])
  +both = S.concat(more,S.signed_digits(l))
  +next = pushed(False{},S.count(ys),ptr,xs,cap,ls)
  +left : Free(more,cap,43n) = used(ys,[58n],cap,1n,43n,room,Unit{})
  +last : Free(both,cap,22n) = used(more,S.signed_digits(l),cap,21n,22n,left,short(l))
  coloned(False{},ls,ptr,xs,ys,cap,mem,m,limit,writes(False{},C.after(334n,L.line())),answer,out,
    (part(ys,cap,1n,44n,room,Unit{}),part(ys,cap,1n,44n,room,Unit{})),
    wrote(False{},l,next,ptr,xs,more,cap,mem,m,limit,z,C.after(334n,L.line()),answer,rounds,fl,out,frame,line,
      (part(more,cap,21n,43n,left,Unit{}),part(more,cap,21n,43n,left,Unit{})),
      ls2 => mem2 => same => following(c,ls,ls2,ptr,xs,both,cap,mem2,m,limit,z,rounds,fc,out,frame,word,last,same)))
