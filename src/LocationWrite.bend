import Base
import ./Arithmetic.bend as Ar
import ./Bounds.bend as A
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./Grid.bend as G
import ./LebWrite.bend as E
import ./LocationAppend.bend as O
import ./LocationCode.bend as L
import ./LocationDigits.bend as I
import ./LocationNumber.bend as M
import ./LocationSign.bend as N
import ./Parts.bend as P
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

# Load the output buffer into its working local.
def resolved(+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,out: O.Holds(ls,2n,O.out(ptr,xs,cap))) ->
  {F.path(L.part(L.piece(304n,4n),O.running(ls,O.state(xs,ys,cap,mem)),m,limit)) ==
   O.running(W.SetAt{4n,O.out(ptr,xs,cap),ls},O.state(xs,ys,cap,mem)) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,2n),O.out(ptr,xs,cap),out) :
    {F.path(L.part(L.piece(305n,3n),W.push(_,ls,W.EmptyStack{},O.state(xs,ys,cap,mem)),m,limit)) ==
     O.running(W.SetAt{4n,O.out(ptr,xs,cap),ls},O.state(xs,ys,cap,mem)) : W.Flow}
  {==}

# The first number uses the front half of the frame, and its value is
# already in place. The second number copies its value first.
def primed(+second: Bool,+v: Nat,+ls: W.Locals) -> W.Locals:
  match second:
    case False{}: W.SetAt{6n,W.Flag{False{}},W.SetAt{5n,W.Frame{0n},ls}}
    case True{}: W.SetAt{6n,W.Flag{False{}},W.SetAt{5n,W.Frame{32n},W.SetAt{12n,W.Long{v},ls}}}

def front(+ls: W.Locals,+st: W.State,+v: Nat,+m: Nat,+limit: Nat,frame: O.Holds(ls,3n,W.Frame{0n})) ->
  {F.path(L.part(L.piece(308n,4n),O.running(ls,st),m,limit)) == O.running(primed(False{},v,ls),st) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,3n),W.Frame{0n},frame) :
    {F.path(L.part(L.piece(309n,3n),W.push(_,ls,W.EmptyStack{},st),m,limit)) == O.running(primed(False{},v,ls),st) : W.Flow}
  {==}

def back(+ls: W.Locals,+st: W.State,+v: Nat,+m: Nat,+limit: Nat,frame: O.Holds(ls,3n,W.Frame{0n}),word: O.Holds(ls,13n,W.Long{v})) ->
  {F.path(L.part(L.piece(400n,8n),O.running(ls,st),m,limit)) == O.running(primed(True{},v,ls),st) : W.Flow}:
  +want = O.running(primed(True{},v,ls),st)
  +next : W.Locals = W.SetAt{12n,W.Long{v},ls}
  %Equal.sym(W.Slot,W.get(ls,13n),W.Long{v},word) :
    {F.path(L.part(L.piece(401n,7n),W.push(_,ls,W.EmptyStack{},st),m,limit)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,3n),W.Frame{0n},frame) :
    {F.path(L.part(L.piece(403n,5n),W.push(_,next,W.EmptyStack{},st),m,limit)) == want : W.Flow}
  {==}

def negative(+v: Nat) -> Bool:
  Cmp.is_lt(Z.compare(v,0n))

# A negative value is replaced by its magnitude. Both numbers then end
# at the end of their half.
def begun(+second: Bool,+s: Bool,+v: Nat,+ls: W.Locals) -> W.Locals:
  +flag : W.Locals = W.SetAt{6n,W.Flag{s},primed(second,v,ls)}
  +end : W.Slot = W.Frame{O.end(second)}
  W.SetAt{7n,end,W.SetAt{5n,end,Bool.pick(W.Locals,s,W.SetAt{12n,W.Long{S.difference(64n,0n,v)},flag},flag)}}

def swap() -> W.Code: N.arm(C.after(316n,L.line()))

def tested(+second: Bool,+s: Bool,+v: Nat,+x: W.Slot,+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat) -> W.Flow:
  +flag : W.Locals = W.SetAt{6n,W.Flag{s},primed(second,v,ls)}
  Bool.pick(W.Flow,s,
    F.path(L.part(L.piece(317n,5n),W.leave(L.part(C.after(2n,swap()),W.push(x,flag,W.Push{W.Long{0n},W.EmptyStack{}},st),m,limit)),m,limit)),
    F.path(L.part(L.piece(317n,5n),O.running(flag,st),m,limit)))

def flipped(+second: Bool,+s: Bool,+v: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {tested(second,s,v,W.Long{v},ls,O.state(xs,ys,cap,mem),m,limit) == O.running(begun(second,s,v,ls),O.state(xs,ys,cap,mem)) : W.Flow}:
  match second s:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def begins(+second: Bool,+v: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,
           +word: O.Holds(primed(second,v,ls),12n,W.Long{v})) ->
  {F.path(L.part(L.piece(312n,10n),O.running(primed(second,v,ls),O.state(xs,ys,cap,mem)),m,limit)) ==
   O.running(begun(second,negative(v),v,ls),O.state(xs,ys,cap,mem)) : W.Flow}:
  +st = O.state(xs,ys,cap,mem)
  +want = O.running(begun(second,negative(v),v,ls),st)
  +now = primed(second,v,ls)
  %Equal.sym(W.Slot,W.get(now,12n),W.Long{v},word) :
    {F.path(L.part(L.piece(313n,9n),W.push(_,now,W.EmptyStack{},st),m,limit)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(now,12n),W.Long{v},word) : {tested(second,negative(v),v,_,ls,st,m,limit) == want : W.Flow}
  flipped(second,negative(v),v,ls,xs,ys,cap,mem,m,limit)

def difference_fits(+k: Nat,+v: Nat) -> Z.Below(S.difference(k,0n,v),Z.weight(k)):
  Ar.subtract_fits(k,0n,v,Unit{})

def words(+s: Bool,+v: Nat) -> List<&2,Nat>:
  M.text(s,Bool.pick(Nat,s,S.difference(64n,0n,v),v))

def Numbered(+second: Bool,+s: Bool,+v: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+tail: W.Code,+answer: S.Value) -> Type:
  {L.from(N.seq(322n,12n,tail),O.running(begun(second,s,v,ls),O.state(xs,ys,cap,mem)),m,limit) == answer : S.Value}

def numbered(+second: Bool,+s: Bool,+v: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+z: Nat,+tail: W.Code,+answer: S.Value,
             rounds: {Nat.add(limit,11n) == Nat.add(20n,z) : Nat},fit: Z.Below(v,Z.weight(64n)),out: O.Holds(ls,4n,O.out(ptr,xs,cap)),
             word: O.Holds(primed(second,v,ls),12n,W.Long{v}),room: M.Room(ys,cap,21n) & M.Room(ys,cap,21n),
             done: M.After(tail,ls,xs,S.concat(ys,words(s,v)),cap,m,limit,answer)) ->
  Numbered(second,s,v,ls,xs,ys,cap,mem,m,limit,tail,answer):
  match second s:
    case False{} False{}:
      M.number(False{},False{},v,begun(False{},False{},v,ls),ptr,xs,ys,cap,mem,m,limit,z,tail,answer,rounds,fit,out,{==},{==},{==},word,room,done)
    case False{} True{}:
      M.number(True{},False{},S.difference(64n,0n,v),begun(False{},True{},v,ls),ptr,xs,ys,cap,mem,m,limit,z,tail,answer,rounds,difference_fits(64n,v),
        out,{==},{==},{==},{==},room,done)
    case True{} False{}:
      M.number(False{},True{},v,begun(True{},False{},v,ls),ptr,xs,ys,cap,mem,m,limit,z,tail,answer,rounds,fit,out,{==},{==},{==},word,room,done)
    case True{} True{}:
      M.number(True{},True{},S.difference(64n,0n,v),begun(True{},True{},v,ls),ptr,xs,ys,cap,mem,m,limit,z,tail,answer,rounds,difference_fits(64n,v),
        out,{==},{==},{==},{==},room,done)
