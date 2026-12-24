import Base
import ./Bounds.bend as A
import ./CodeJoin.bend as J
import ./CodeSplit.bend as C
import ./DecimalCapacity.bend as K
import ./DecimalSite.bend as H
import ./DecimalWrite.bend as D
import ./Grid.bend as G
import ./LocationAppend.bend as O
import ./LocationCode.bend as L
import ./LocationDigits.bend as I
import ./Parts.bend as P
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

def seq(+k: Nat,+n: Nat,+tail: W.Code) -> W.Code:
  J.emit(J.prefix(L.piece(k,n)),tail)

# The length is the end of the array minus the first position.
def Gap(+second: Bool,+c: Nat,+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat) -> Type:
  {F.path(L.part(L.piece(327n,2n),W.Run{ls,W.Push{W.Frame{Nat.sub(O.end(second),c)},W.Push{W.Frame{O.end(second)},W.EmptyStack{}}},st},m,limit)) ==
   O.running(W.SetAt{5n,W.Offset{c},ls},st) : W.Flow}

def gap(+second: Bool,+c: Nat,+ls: W.Locals,+st: W.State,+m: Nat,+limit: Nat,few: O.Few(c)) -> Gap(second,c,ls,st,m,limit):
  match second c:
    case b 0n: G.absurd(Gap(b,0n,ls,st,m,limit),few)
    case True{} 1n: {==}
    case True{} 2n: {==}
    case True{} 3n: {==}
    case True{} 4n: {==}
    case True{} 5n: {==}
    case True{} 6n: {==}
    case True{} 7n: {==}
    case True{} 8n: {==}
    case True{} 9n: {==}
    case True{} 10n: {==}
    case True{} 11n: {==}
    case True{} 12n: {==}
    case True{} 13n: {==}
    case True{} 14n: {==}
    case True{} 15n: {==}
    case True{} 16n: {==}
    case True{} 17n: {==}
    case True{} 18n: {==}
    case True{} 19n: {==}
    case True{} 20n: {==}
    case True{} 21n: {==}
    case False{} 1n: {==}
    case False{} 2n: {==}
    case False{} 3n: {==}
    case False{} 4n: {==}
    case False{} 5n: {==}
    case False{} 6n: {==}
    case False{} 7n: {==}
    case False{} 8n: {==}
    case False{} 9n: {==}
    case False{} 10n: {==}
    case False{} 11n: {==}
    case False{} 12n: {==}
    case False{} 13n: {==}
    case False{} 14n: {==}
    case False{} 15n: {==}
    case False{} 16n: {==}
    case False{} 17n: {==}
    case False{} 18n: {==}
    case False{} 19n: {==}
    case False{} 20n: {==}
    case False{} 21n: {==}
    case b 22n+k: G.absurd(Gap(b,22n+k,ls,st,m,limit),few)

def Appends(+second: Bool,+zs: List<&2,Nat>,+ls: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+tail: W.Code) -> Type:
  {L.from(seq(325n,9n,tail),O.running(ls,O.state(xs,ys,cap,H.digits(zs,O.place(second,zs),mem))),m,limit) ==
   L.from(tail,O.finished(second,zs,W.SetAt{5n,W.Offset{S.count(zs)},ls},xs,ys,cap,mem),m,limit) : S.Value}

# Measure the digits and hand them to the append call.
def appending(+second: Bool,+zs: List<&2,Nat>,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,+tail: W.Code,
              out: O.Holds(ls,4n,O.out(ptr,xs,cap)),end: O.Holds(ls,5n,W.Frame{O.end(second)}),+at: {W.get(ls,7n) == W.Frame{O.place(second,zs)} : W.Slot},
              few: O.Few(S.count(zs)) & O.Few(S.count(zs)),
              alone: {True{} == Nat.is_le(S.count(zs),cap) : Bool},fits: {True{} == Nat.is_le(Nat.add(S.count(ys),S.count(zs)),cap) : Bool}) ->
  Appends(second,zs,ls,xs,ys,cap,mem,m,limit,tail):
  (one,two) = few
  +k = S.count(zs)
  +n = S.count(ys)
  +st = O.state(xs,ys,cap,H.digits(zs,O.place(second,zs),mem))
  +now : W.Locals = W.SetAt{5n,W.Offset{k},ls}
  +want = L.from(tail,O.finished(second,zs,now,xs,ys,cap,mem),m,limit)
  +first : W.Flow = W.Run{ls,W.Push{W.Frame{Nat.sub(O.end(second),k)},W.Push{W.Frame{O.end(second)},W.EmptyStack{}}},st}
  +ready : W.Flow = W.Run{now,O.operands(second,zs,ptr,xs,cap),st}
  %Equal.sym(W.Slot,W.get(ls,5n),W.Frame{O.end(second)},end) :
    {L.from(seq(326n,8n,tail),W.push(_,ls,W.EmptyStack{},st),m,limit) == want : S.Value}
  %Equal.sym(W.Slot,W.get(ls,7n),W.Frame{O.place(second,zs)},at) :
    {L.from(seq(327n,7n,tail),W.push(_,ls,W.Push{W.Frame{O.end(second)},W.EmptyStack{}},st),m,limit) == want : S.Value}
  Equal.trans(S.Value,L.from(seq(327n,7n,tail),first,m,limit),L.from(seq(329n,5n,tail),O.running(now,st),m,limit),want,
    L.forward(J.prefix(L.piece(327n,2n)),seq(329n,5n,tail),first,O.running(now,st),m,limit,gap(second,k,ls,st,m,limit,one)),
    %Equal.sym(W.Slot,W.get(ls,4n),O.out(ptr,xs,cap),out) :
      {L.from(seq(330n,4n,tail),W.push(_,now,W.EmptyStack{},st),m,limit) == want : S.Value}
    %Equal.sym(W.Slot,W.get(ls,7n),W.Frame{O.place(second,zs)},at) :
      {L.from(seq(331n,3n,tail),W.push(_,now,W.Push{O.out(ptr,xs,cap),W.EmptyStack{}},st),m,limit) == want : S.Value}
    L.forward(J.prefix(L.piece(333n,1n)),tail,ready,O.finished(second,zs,now,xs,ys,cap,mem),m,limit,
      Equal.trans(W.Flow,F.path(L.part(L.piece(333n,1n),ready,m,limit)),
        O.allowed(Nat.is_le(k,cap),Nat.is_le(Nat.add(n,k),cap),Nat.is_eq(n,n),O.finished(second,zs,now,xs,ys,cap,mem)),
        O.finished(second,zs,now,xs,ys,cap,mem),
        O.call(second,zs,now,ptr,xs,ys,cap,mem,m,limit,two),
        O.granted(Nat.is_le(k,cap),Nat.is_le(Nat.add(n,k),cap),Nat.is_eq(n,n),O.finished(second,zs,now,xs,ys,cap,mem),alone,fits,P.valid(n)))))

# The minus sign goes in front of the digits.
def signed(+s: Bool,+i: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+cap: Nat,+mem: W.Locals) -> W.Flow:
  match s:
    case True{}: Bool.pick(W.Flow,Nat.is_le(Nat.add(i,1n),64n),O.running(W.SetAt{7n,W.Frame{i},ls},O.writing(xs,ys,n,cap,W.SetAt{i,W.Small{45n},mem})),W.Trap{})
    case False{}: O.running(ls,O.writing(xs,ys,n,cap,mem))

def arm(c: W.Code) -> W.Code:
  match c:
    case W.IfVoid{a,_}: a
    case _: W.End{}

def dash() -> W.Code: arm(C.after(324n,L.line()))

def signing(+s: Bool,+i: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,
            at: O.Holds(ls,7n,W.Frame{1n+i})) ->
  {F.path(L.part(L.piece(324n,1n),W.Run{ls,W.Push{W.Flag{s},W.EmptyStack{}},O.writing(xs,ys,n,cap,mem)},m,limit)) == signed(s,i,ls,xs,ys,n,cap,mem) : W.Flow}:
  match s:
    case False{}: {==}
    case True{}:
      %Equal.sym(W.Slot,W.get(ls,7n),W.Frame{1n+i},at) :
        {F.path(W.leave(L.part(C.after(1n,dash()),W.push(_,ls,W.EmptyStack{},O.writing(xs,ys,n,cap,mem)),m,limit))) == signed(True{},i,ls,xs,ys,n,cap,mem) : W.Flow}
      {==}

def signs(+s: Bool,+i: Nat,+ls: W.Locals,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+n: Nat,+cap: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,
          flag: O.Holds(ls,6n,W.Flag{s}),at: O.Holds(ls,7n,W.Frame{1n+i})) ->
  {F.path(L.part(L.piece(323n,2n),O.running(ls,O.writing(xs,ys,n,cap,mem)),m,limit)) == signed(s,i,ls,xs,ys,n,cap,mem) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,6n),W.Flag{s},flag) :
    {F.path(L.part(L.piece(324n,1n),W.push(_,ls,W.EmptyStack{},O.writing(xs,ys,n,cap,mem)),m,limit)) == signed(s,i,ls,xs,ys,n,cap,mem) : W.Flow}
  signing(s,i,ls,xs,ys,n,cap,mem,m,limit,at)

# Positions count from the end of the array.
def drop(c: Nat,+p: Nat) -> {Nat.sub(Nat.add(c,p),c) == p : Nat}:
  match c p:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+k p: drop(k,p)

def spans(+second: Bool,+c: Nat) -> {Nat.sub(Nat.add(20n,I.base(second)),c) == Nat.sub(O.end(second),c) : Nat}:
  match second:
    case True{}: {==}
    case False{}: {==}

def placed(+second: Bool,+c: Nat,+j: Nat,+few: {Nat.add(c,j) == 20n : Nat}) -> {Nat.add(j,I.base(second)) == Nat.sub(O.end(second),c) : Nat}:
  +b = I.base(second)
  Equal.trans(Nat,Nat.add(j,b),Nat.sub(Nat.add(c,Nat.add(j,b)),c),Nat.sub(O.end(second),c),
    Equal.sym(Nat,Nat.sub(Nat.add(c,Nat.add(j,b)),c),Nat.add(j,b),drop(c,Nat.add(j,b))),
    %G.assoc(c,j,b) : {Nat.sub(_,c) == Nat.sub(O.end(second),c) : Nat}
    %Equal.sym(Nat,Nat.add(c,j),20n,few) : {Nat.sub(Nat.add(_,b),c) == Nat.sub(O.end(second),c) : Nat}
    spans(second,c))

