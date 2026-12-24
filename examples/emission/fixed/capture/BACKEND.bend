import Base
import ./Bits.bend as B
import ./Bounds.bend as Bounds
import ./Capture.bend as C
import ./DecimalCaller.bend as Caller
import ./DecimalField.bend as F
import ./DecimalName.bend as N
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Parts.bend as Parts
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Target.bend as T
import ./Wasm.bend as W

# The room is exactly what the call can need: 105 fixed bytes, three
# prefixes and five numbers of at most 64 bytes each.
def slide(a: Nat,+k: Nat,+b: Nat) -> {Nat.add(a,Nat.add(k,b)) == Nat.add(k,Nat.add(a,b)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+ +c:
      %Equal.sym(Nat,Nat.add(k,1n+Nat.add(c,b)),1n+Nat.add(k,Nat.add(c,b)),Bounds.right_succ(k,Nat.add(c,b))) :
        {1n+Nat.add(c,Nat.add(k,b)) == _ : Nat}
      %slide(c,k,b) : {1n+Nat.add(c,Nat.add(k,b)) == 1n+_ : Nat}
      {==}

def joined(a: Nat,+b: Nat,+c: Nat) -> {Nat.add(Nat.add(a,b),c) == Nat.add(a,Nat.add(b,c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+ +x:
      %joined(x,b,c) : {1n+Nat.add(Nat.add(x,b),c) == 1n+_ : Nat}
      {==}

def fits(n: Nat,+a: Nat,+r: Nat,ok: {Nat.is_le(a,r) == True{} : Bool}) -> {Nat.is_le(Nat.add(n,a),Nat.add(n,r)) == True{} : Bool}:
  match n:
    case 0n: ok
    case 1n+k: fits(k,a,r,ok)

def least(n: Nat) -> {Nat.is_le(0n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def first(n: Nat,+k: Nat,+r: Nat) -> {Nat.is_le(n,Nat.add(k,Nat.add(n,r))) == True{} : Bool}:
  match n:
    case 0n: least(Nat.add(k,r))
    case 1n+ +c:
      %Equal.sym(Nat,Nat.add(k,1n+Nat.add(c,r)),1n+Nat.add(k,Nat.add(c,r)),Bounds.right_succ(k,Nat.add(c,r))) :
        {Nat.is_le(1n+c,_) == True{} : Bool}
      first(c,k,r)

# The free bytes before each part.
def f5(+n: Nat) -> Nat: 10n+Nat.add(n,71n)
def f4(+n: Nat) -> Nat: Nat.add(71n,f5(n))
def f3(+n: Nat) -> Nat: 14n+Nat.add(n,Nat.add(64n,f4(n)))
def f2(+n: Nat) -> Nat: Nat.add(131n,f3(n))
def f1(+n: Nat) -> Nat: Nat.add(n,Nat.add(64n,f2(n)))
def room(+n: Nat) -> Nat: 425n+Nat.add(Nat.add(n,n),n)

# Every space test of the call, in order. a1 to a6 are the free bytes
# before each run of literals.
def tests(+n: Nat,+a1: Nat,+a2: Nat,+a3: Nat,+a4: Nat,+a5: Nat,+a6: Nat) -> List<&2,Bool>:
  Nat.is_le(n,Nat.add(15n,a1)) <> Nat.is_le(n,a1) <> Nat.is_le(n,Nat.add(15n,a1)) <> Nat.is_le(n,a1) <> Nat.is_le(n,a1) <> Nat.is_eq(n,n) <> Nat.is_le(n,a1) <> N.called(Nat.is_eq(n,n),Nat.is_le(Nat.add(n,64n),a1)) <> Nat.is_le(64n,a2) <> Nat.is_le(64n,a2) <> Nat.is_le(64n,a2) <> Nat.is_le(64n,a2) <> Nat.is_le(64n,a2) <> Nat.is_le(64n,a2) <> Nat.is_le(3n,a2) <> Nat.is_le(67n,a2) <> Nat.is_le(3n,a2) <> Nat.is_le(67n,a2) <> Nat.is_le(67n,a2) <> Nat.is_le(67n,a2) <> Nat.is_le(131n,a2) <> Nat.is_le(2n,a3) <> Nat.is_le(2n,a3) <> Nat.is_le(2n,a3) <> Nat.is_le(2n,a3) <> Nat.is_le(2n,a3) <> Nat.is_le(2n,a3) <> Nat.is_le(1n,a3) <> Nat.is_le(3n,a3) <> Nat.is_le(1n,a3) <> Nat.is_le(3n,a3) <> Nat.is_le(3n,a3) <> Nat.is_le(3n,a3) <> Nat.is_le(11n,a3) <> Nat.is_le(14n,a3) <> Nat.is_le(11n,a3) <> Nat.is_le(14n,a3) <> Nat.is_le(14n,a3) <> Nat.is_le(14n,a3) <> Nat.is_le(n,a3) <> Nat.is_le(14n+n,a3) <> Nat.is_le(n,a3) <> Nat.is_le(14n+n,a3) <> Nat.is_le(14n+n,a3) <> Nat.is_eq(n,n) <> Nat.is_le(14n+n,a3) <> N.called(Nat.is_eq(n,n),Nat.is_le(14n+Nat.add(n,64n),a3)) <> Nat.is_le(4n,a4) <> Nat.is_le(4n,a4) <> Nat.is_le(4n,a4) <> Nat.is_le(4n,a4) <> Nat.is_le(4n,a4) <> Nat.is_le(4n,a4) <> Nat.is_le(3n,a4) <> Nat.is_le(7n,a4) <> Nat.is_le(3n,a4) <> Nat.is_le(7n,a4) <> Nat.is_le(7n,a4) <> Nat.is_le(7n,a4) <> Nat.is_le(71n,a4) <> Nat.is_le(2n,a5) <> Nat.is_le(2n,a5) <> Nat.is_le(2n,a5) <> Nat.is_le(2n,a5) <> Nat.is_le(2n,a5) <> Nat.is_le(2n,a5) <> Nat.is_le(8n,a5) <> Nat.is_le(10n,a5) <> Nat.is_le(8n,a5) <> Nat.is_le(10n,a5) <> Nat.is_le(10n,a5) <> Nat.is_le(10n,a5) <> Nat.is_le(n,a5) <> Nat.is_le(10n+n,a5) <> Nat.is_le(n,a5) <> Nat.is_le(10n+n,a5) <> Nat.is_le(10n+n,a5) <> Nat.is_eq(n,n) <> Nat.is_le(10n+n,a5) <> N.called(Nat.is_eq(n,n),Nat.is_le(10n+Nat.add(n,64n),a5)) <> Nat.is_le(7n,a6) <> Nat.is_le(7n,a6) <> Nat.is_le(7n,a6) <> Nat.is_le(7n,a6) <> Nat.is_le(7n,a6) <> Nat.is_le(7n,a6) <> Nil{}

def after5(+n: Nat,+a1: Nat,+a2: Nat,+a3: Nat,+a4: Nat,+a5: Nat) -> List<&2,Bool>:
  tests(n,a1,a2,a3,a4,a5,Nat.sub(a5,10n+Nat.add(n,64n)))
def after3(+n: Nat,+a1: Nat,+a2: Nat,+a3: Nat,+a4: Nat) -> List<&2,Bool>:
  after5(n,a1,a2,a3,a4,Nat.sub(a4,71n))
def after2(+n: Nat,+a1: Nat,+a2: Nat,+a3: Nat) -> List<&2,Bool>:
  after3(n,a1,a2,a3,Nat.sub(a3,14n+Nat.add(n,64n)))
def after1(+n: Nat,+a1: Nat,+a2: Nat) -> List<&2,Bool>:
  after2(n,a1,a2,Nat.sub(a2,131n))
def after0(+n: Nat,+a1: Nat) -> List<&2,Bool>:
  after1(n,a1,Nat.sub(a1,Nat.add(n,64n)))

# What is left once the common length is taken away.
def taken(n: Nat,+a: Nat,+b: Nat,+r: Nat,ok: {Nat.sub(b,a) == r : Nat}) -> {Nat.sub(Nat.add(n,b),Nat.add(n,a)) == r : Nat}:
  match n:
    case 0n: ok
    case 1n+ +k: taken(k,a,b,r,ok)

def enough(+n: Nat) -> {f1(n) == room(n) : Nat}:
  %Equal.sym(Nat,Nat.add(n,71n),71n+n,Bounds.swap(n,71n)) :
    {Nat.add(n,Nat.add(209n,Nat.add(n,Nat.add(145n,_)))) == room(n) : Nat}
  %Equal.sym(Nat,Nat.add(n,Nat.add(216n,n)),Nat.add(216n,Nat.add(n,n)),slide(n,216n,n)) :
    {Nat.add(n,Nat.add(209n,_)) == room(n) : Nat}
  %Equal.sym(Nat,Nat.add(n,Nat.add(425n,Nat.add(n,n))),Nat.add(425n,Nat.add(n,Nat.add(n,n))),slide(n,425n,Nat.add(n,n))) :
    {_ == room(n) : Nat}
  %joined(n,n,n) : {Nat.add(425n,_) == room(n) : Nat}
  {==}

def known(+e: Bool,+b0: Bool,+b1: Bool,+b2: Bool,+c0: Bool,+c1: Bool,+c2: Bool,+c3: Bool,+d0: Bool,+d1: Bool,+d2: Bool,+d3: Bool) -> List<&2,Bool>:
  b0 <> b1 <> b0 <> b1 <> b1 <> e <> b1 <> N.called(e,b2) <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> c3 <> True{} <> c3 <> c3 <> c3 <> c0 <> c1 <> c0 <> c1 <> c1 <> e <> c1 <> N.called(e,c2) <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> d3 <> True{} <> d3 <> d3 <> d3 <> d0 <> d1 <> d0 <> d1 <> d1 <> e <> d1 <> N.called(e,d2) <> True{} <> True{} <> True{} <> True{} <> True{} <> True{} <> Nil{}

def Yes(b: Bool) -> Type: {b == True{} : Bool}

def settled(+end: W.Ended,+e: Bool,+b0: Bool,+b1: Bool,+b2: Bool,+c0: Bool,+c1: Bool,+c2: Bool,+c3: Bool,+d0: Bool,+d1: Bool,+d2: Bool,+d3: Bool,
            he: {True{} == e : Bool},hb0: Yes(b0),hb1: Yes(b1),hb2: Yes(b2),hc0: Yes(c0),hc1: Yes(c1),hc2: Yes(c2),hc3: Yes(c3),
            hd0: Yes(d0),hd1: Yes(d1),hd2: Yes(d2),hd3: Yes(d3)) ->
  {F.guarded(known(e,b0,b1,b2,c0,c1,c2,c3,d0,d1,d2,d3),end) == end : W.Ended}:
  %he : {F.guarded(known(_,b0,b1,b2,c0,c1,c2,c3,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,b0,True{},hb0) : {F.guarded(known(True{},_,b1,b2,c0,c1,c2,c3,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,b1,True{},hb1) : {F.guarded(known(True{},True{},_,b2,c0,c1,c2,c3,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,b2,True{},hb2) : {F.guarded(known(True{},True{},True{},_,c0,c1,c2,c3,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,c0,True{},hc0) : {F.guarded(known(True{},True{},True{},True{},_,c1,c2,c3,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,c1,True{},hc1) : {F.guarded(known(True{},True{},True{},True{},True{},_,c2,c3,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,c2,True{},hc2) : {F.guarded(known(True{},True{},True{},True{},True{},True{},_,c3,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,c3,True{},hc3) : {F.guarded(known(True{},True{},True{},True{},True{},True{},True{},_,d0,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,d0,True{},hd0) : {F.guarded(known(True{},True{},True{},True{},True{},True{},True{},True{},_,d1,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,d1,True{},hd1) : {F.guarded(known(True{},True{},True{},True{},True{},True{},True{},True{},True{},_,d2,d3),end) == end : W.Ended}
  %Equal.sym(Bool,d2,True{},hd2) : {F.guarded(known(True{},True{},True{},True{},True{},True{},True{},True{},True{},True{},_,d3),end) == end : W.Ended}
  %Equal.sym(Bool,d3,True{},hd3) : {F.guarded(known(True{},True{},True{},True{},True{},True{},True{},True{},True{},True{},True{},_),end) == end : W.Ended}
  {==}

def fitting(+n: Nat,+end: W.Ended) ->
  {F.guarded(tests(n,f1(n),f2(n),f3(n),f4(n),f5(n),7n),end) == end : W.Ended}:
  +r1 = Nat.add(64n,f2(n))
  +r3 = Nat.add(64n,f4(n))
  settled(end,Nat.is_eq(n,n),Nat.is_le(n,Nat.add(15n,f1(n))),Nat.is_le(n,f1(n)),Nat.is_le(Nat.add(n,64n),f1(n)),
    Nat.is_le(n,f3(n)),Nat.is_le(n,Nat.add(n,r3)),Nat.is_le(Nat.add(n,64n),Nat.add(n,r3)),Nat.is_le(0n,Nat.add(n,r3)),
    Nat.is_le(n,f5(n)),Nat.is_le(n,Nat.add(n,71n)),Nat.is_le(Nat.add(n,64n),Nat.add(n,71n)),Nat.is_le(0n,Nat.add(n,71n)),
    Parts.valid(n),first(n,15n,r1),first(n,0n,r1),fits(n,64n,r1,{==}),
    first(n,14n,r3),first(n,0n,r3),fits(n,64n,r3,{==}),least(Nat.add(n,r3)),
    first(n,10n,71n),first(n,0n,71n),fits(n,64n,71n,{==}),least(Nat.add(n,71n)))

def cleared(+n: Nat,+end: W.Ended) -> {F.guarded(after0(n,room(n)),end) == end : W.Ended}:
  %enough(n) : {F.guarded(after0(n,_),end) == end : W.Ended}
  %Equal.sym(Nat,Nat.sub(f1(n),Nat.add(n,64n)),f2(n),taken(n,64n,Nat.add(64n,f2(n)),f2(n),{==})) :
    {F.guarded(after1(n,f1(n),_),end) == end : W.Ended}
  %Equal.sym(Nat,Nat.sub(Nat.add(n,Nat.add(64n,f4(n))),Nat.add(n,64n)),f4(n),taken(n,64n,Nat.add(64n,f4(n)),f4(n),{==})) :
    {F.guarded(after3(n,f1(n),f2(n),f3(n),_),end) == end : W.Ended}
  %Equal.sym(Nat,Nat.sub(Nat.add(n,71n),Nat.add(n,64n)),7n,taken(n,64n,71n,7n,{==})) :
    {F.guarded(tests(n,f1(n),f2(n),f3(n),f4(n),f5(n),_),end) == end : W.Ended}
  fitting(n,end)

# The five numbers, last one first, each with the bytes in front of it.
def calls(+prefix: List<&2,Nat>,+kind: Nat,+number: Nat,+zero: Bool,+h: Nat) -> F.Calls:
  F.Pending{number,h,L.then(L.close_cast(),L.then(L.pinned(),prefix)),
  F.Pending{kind,h,L.then(L.open_cast(),L.type_name()),
  F.Pending{number,h,L.then(L.comma(),L.then(L.flag(zero),L.then(L.define(),prefix))),
  F.Pending{kind,h,L.then(L.begins(),L.type_name()),
  F.Pending{number,h,L.then(L.declare(),prefix),F.NoneLeft{}}}}}}

def last(+prefix: List<&2,Nat>,+t: Nat,+x: Nat,+zero: Bool,+h: Nat) -> W.Ended:
  N.ending(calls(prefix,B.low(64n,t),B.low(64n,x),zero,h),L.data())

def ran(+xs: List<&2,Nat>,+t: Nat,+prefix: List<&2,Nat>,+x: Nat,+zero: Bool,+h: Nat,+q: Nat,+i0: Nat,+i1: Nat,+i2: Nat,+i3: Nat,+i4: Nat,+i5: Nat,+i6: Nat,+i7: Nat,+i8: Nat,+i9: Nat,+i10: Nat,+m: Nat) ->
  {W.buffer_ended(Target.code(),W.get(Target.inputs(xs,t,prefix,x,zero,h,q,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10),0n),Target.inputs(xs,t,prefix,x,zero,h,q,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10),m) ==
   F.guarded(after0(S.count(prefix),room(S.count(prefix))),last(prefix,t,x,zero,h)) : W.Ended}:
  match zero:
    case True{}: {==}
    case False{}: {==}

def written(+prefix: List<&2,Nat>,+kind: Nat,+number: Nat,zero: Bool,+h: Nat) ->
  {P.text(F.ordered(calls(prefix,kind,number,zero,h),P.ClosingCall{L.data()})) == L.fixed(prefix,B.low(64n,kind),B.low(64n,number),zero) : List<&2,Nat>}:
  match zero:
    case True{}: {==}
    case False{}: {==}

# The words of the calls are already reduced to 64 bits.
def spelled(+prefix: List<&2,Nat>,+kind: Nat,+number: Nat,+zero: Bool,+h: Nat,
            low_kind: {B.low(64n,kind) == kind : Nat},low_number: {B.low(64n,number) == number : Nat}) ->
  {S.concat(F.text(calls(prefix,kind,number,zero,h)),L.data()) == L.fixed(prefix,kind,number,zero) : List<&2,Nat>}:
  %Equal.sym(List<&2,Nat>,S.concat(F.text(calls(prefix,kind,number,zero,h)),L.data()),
    P.text(F.ordered(calls(prefix,kind,number,zero,h),P.ClosingCall{L.data()})),
    F.in_order(calls(prefix,kind,number,zero,h),P.ClosingCall{L.data()})) :
    {_ == L.fixed(prefix,kind,number,zero) : List<&2,Nat>}
  %low_kind : {P.text(F.ordered(calls(prefix,kind,number,zero,h),P.ClosingCall{L.data()})) == L.fixed(prefix,_,number,zero) : List<&2,Nat>}
  %low_number : {P.text(F.ordered(calls(prefix,kind,number,zero,h),P.ClosingCall{L.data()})) == L.fixed(prefix,B.low(64n,kind),_,zero) : List<&2,Nat>}
  written(prefix,kind,number,zero,h)

# These hold for any run, so checking them runs no code.
def finish(+end: W.Ended,+xs: List<&2,Nat>,+prefix: List<&2,Nat>,+t: Nat,+x: Nat,+zero: Bool,+h: Nat,+m: Nat,
           run: {end == F.guarded(after0(S.count(prefix),room(S.count(prefix))),last(prefix,t,x,zero,h)) : W.Ended}) ->
  {W.field_result_of(end,xs,m) == P.result(xs,L.fixed(prefix,B.low(64n,t),B.low(64n,x),zero)) : S.Value}:
  +kind = B.low(64n,t)
  +number = B.low(64n,x)
  %spelled(prefix,kind,number,zero,h,P.masked(64n,t),P.masked(64n,x)) : {W.field_result_of(end,xs,m) == P.result(xs,_) : S.Value}
  F.finished(end,calls(prefix,kind,number,zero,h),T.writer0(),L.data(),xs,m,
    Equal.trans(W.Ended,end,F.guarded(after0(S.count(prefix),room(S.count(prefix))),last(prefix,t,x,zero,h)),last(prefix,t,x,zero,h),
      run,cleared(S.count(prefix),last(prefix,t,x,zero,h))),
    Caller.written(calls(prefix,kind,number,zero,h),m))

def told(+code: W.Code,+args: W.Locals,+m: Nat,+xs: List<&2,Nat>,+answer: S.Value,
         start: {xs == W.buffer_prefix(W.get(args,0n)) : List<&2,Nat>},
         done: {W.field_result_of(W.buffer_ended(code,W.get(args,0n),args,m),xs,m) == answer : S.Value}) ->
  {W.buffer_writer(code,args,m) == answer : S.Value}:
  %start : {W.field_result_of(W.buffer_ended(code,W.get(args,0n),args,m),_,m) == answer : S.Value}
  done

# The source under any limit gives the proved answer.
def sourced(+xs: List<&2,Nat>,+t: Nat,+prefix: List<&2,Nat>,+x: Nat,+zero: Bool,+m: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,t,prefix,x,zero),S.Modulo{m}) ==
   S.Good{S.Buffer{xs,L.fixed(prefix,B.low(64n,t),B.low(64n,x),zero)}} : S.Value}:
  R.returned(C.tree(),C.inputs(xs,t,prefix,x,zero),m,S.Buffer{xs,L.fixed(prefix,B.low(64n,t),B.low(64n,x),zero)},
    %User.translation(xs,t,prefix,x,zero) : {_ == S.Good{S.Buffer{xs,L.fixed(prefix,B.low(64n,t),B.low(64n,x),zero)}} : S.Value}
    L.emit(xs,t,prefix,x,zero))

def Target.execution(xs,t,prefix,x,zero,h,q,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,m):
  +xs = xs
  +t = t
  +prefix = prefix
  +x = x
  +zero = zero
  +h = h
  +q = q
  +i0 = i0
  +i1 = i1
  +i2 = i2
  +i3 = i3
  +i4 = i4
  +i5 = i5
  +i6 = i6
  +i7 = i7
  +i8 = i8
  +i9 = i9
  +i10 = i10
  +m = m
  +answer : S.Atom = S.Buffer{xs,L.fixed(prefix,B.low(64n,t),B.low(64n,x),zero)}
  +source = G.eval(C.tree(),C.inputs(xs,t,prefix,x,zero),S.Modulo{m})
  %Equal.sym(S.Value,source,S.Good{answer},sourced(xs,t,prefix,x,zero,m)) :
    {W.buffer_writer(Target.code(),Target.inputs(xs,t,prefix,x,zero,h,q,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10),m) == _ : S.Value}
  told(Target.code(),Target.inputs(xs,t,prefix,x,zero,h,q,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10),m,xs,S.Good{answer},{==},
    finish(W.buffer_ended(Target.code(),W.get(Target.inputs(xs,t,prefix,x,zero,h,q,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10),0n),Target.inputs(xs,t,prefix,x,zero,h,q,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10),m),xs,prefix,t,x,zero,h,m,ran(xs,t,prefix,x,zero,h,q,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,m)))
