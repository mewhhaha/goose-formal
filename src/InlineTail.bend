import Base
import ./Bounds.bend as A
import ./DecimalSite.bend as D
import ./DecimalWrite.bend as Text
import ./Grid.bend as G
import ./InlineDigits.bend as I
import ./InlineRun.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# Twenty digits leave at least one byte for the minus sign. This is
# about the scratch frame, independent of capacity in the output.
def count(k: Nat,x: Nat,+zs: List<&2,Nat>) ->
  G.Le(S.count(S.decimal(k,x,zs)),Nat.add(k,S.count(zs))):
  match k x:
    case +n 0n:
      %Equal.sym(List<&2,Nat>,S.decimal(n,0n,zs),zs,Text.nothing(n,zs)) :
        G.Le(S.count(_),Nat.add(n,S.count(zs)))
      Text.after_prefix(n,S.count(zs))
    case 0n 1n+y: Text.reflexive(S.count(zs))
    case 1n++n 1n++y:
      %A.right_succ(n,S.count(zs)) :
        G.Le(S.count(S.decimal(n,Nat.div(1n+y,10n),Nat.add(48n,Nat.mod(1n+y,10n)) <> zs)),_)
      count(n,Nat.div(1n+y,10n),Nat.add(48n,Nat.mod(1n+y,10n)) <> zs)

def limit(+x: Nat) -> G.Le(S.count(S.digits_of(20n,x)),20n):
  %Equal.sym(List<&2,Nat>,S.digits_of(20n,x),S.decimal(19n,Nat.div(x,10n),[Nat.add(48n,Nat.mod(x,10n))]),I.first(x)) :
    G.Le(S.count(_),20n)
  count(19n,Nat.div(x,10n),[Nat.add(48n,Nat.mod(x,10n))])

def full(+n: Nat,+extra: Nat,short: G.Le(n,20n),span: {Nat.add(n,0n) == Nat.add(21n,extra) : Nat}) -> Empty:
  +eq = Equal.trans(Nat,n,Nat.add(n,0n),Nat.add(21n,extra),Equal.sym(Nat,Nat.add(n,0n),n,A.right_zero(n)),span)
  G.never(extra,%eq : G.Le(_,20n) short)

def mark(+i: Nat) -> W.Code:
  W.Step{W.True32{},W.Step{W.Sub32{},W.Step{W.Tee{i},
    W.Step{W.Small32{45n},W.Step{W.StoreByte{},W.End{}}}}}}

def minus(+i: Nat) -> W.Code:
  W.Step{W.Get{i},mark(i)}

def test(+i: Nat,s: Nat,tail: W.Code) -> W.Code:
  W.Step{W.Get{s},W.IfVoid{minus(i),tail}}

def run(ls: W.Locals,st: W.State) -> W.Flow:
  W.Run{ls,W.EmptyStack{},st}

def put(p: D.Site,+i: Nat,ls: W.Locals,st: W.State,w: W.Slot,m: Nat) -> W.Flow:
  D.proceed(p,mark(i),W.push(w,ls,W.EmptyStack{},st),m,10n)

def checked(+ls: W.Locals,+out: W.State,+at: Nat,+top: Nat) -> W.Flow:
  W.Fork{Nat.is_le(Nat.add(at,1n),top),run(ls,out),W.Trap{}}

def stored(+p: D.Site,+i: Nat,+ls: W.Locals,buf: I.Buffer,+top: Nat,+mem: W.Locals,+at: Nat,+m: Nat) ->
  {put(p,i,ls,I.state(buf,top,mem),W.Frame{1n+at},m) ==
   checked(W.SetAt{i,W.Frame{at},ls},I.state(buf,top,W.SetAt{at,W.Small{45n},mem}),at,top) : W.Flow}:
  match buf:
    case I.Output{sp,xs,ys,n,pos,free}: {==}

def sign(+p: D.Site,+i: Nat,+ls: W.Locals,+buf: I.Buffer,+top: Nat,+mem: W.Locals,+at: Nat,+m: Nat,
         pos: {W.get(ls,i) == W.Frame{1n+at} : W.Slot},room: G.Le(1n+at,top)) ->
  {I.path(W.leave(D.proceed(p,minus(i),run(ls,I.state(buf,top,mem)),m,10n))) ==
   run(W.SetAt{i,W.Frame{at},ls},I.state(buf,top,W.SetAt{at,W.Small{45n},mem})) : W.Flow}:
  +st = I.state(buf,top,mem)
  +out = I.state(buf,top,W.SetAt{at,W.Small{45n},mem})
  +ns : W.Locals = W.SetAt{i,W.Frame{at},ls}
  %Equal.sym(W.Slot,W.get(ls,i),W.Frame{1n+at},pos) :
    {I.path(W.leave(put(p,i,ls,st,_,m))) == run(ns,out) : W.Flow}
  %Equal.sym(W.Flow,put(p,i,ls,st,W.Frame{1n+at},m),checked(ns,out,at,top),stored(p,i,ls,buf,top,mem,at,m)) :
    {I.path(W.leave(_)) == run(ns,out) : W.Flow}
  %Equal.sym(Bool,Nat.is_le(Nat.add(at,1n),top),True{},I.safe(at,top,room)) :
    {I.path(W.leave(W.Fork{_,run(ns,out),W.Trap{}})) == run(ns,out) : W.Flow}
  {==}

def branch(+p: D.Site,+i: Nat,flag: Bool,+ls: W.Locals,+st: W.State,m: Nat) -> W.Flow:
  W.Fork{flag,W.leave(D.proceed(p,minus(i),run(ls,st),m,10n)),run(ls,st)}

def read(+p: D.Site,+r: D.Rest,+i: Nat,+tail: W.Code,+ls: W.Locals,+st: W.State,w: W.Slot,+m: Nat) -> S.Value:
  D.settle(p,r,D.proceed(p,W.IfVoid{minus(i),tail},W.push(w,ls,W.EmptyStack{},st),m,10n),m,10n)

def choose(+p: D.Site,+r: D.Rest,+i: Nat,+s: Nat,+b: Bool,+tail: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,
           flag: {W.get(ls,s) == W.Flag{b} : W.Slot}) ->
  {R.after(p,r,test(i,s,tail),run(ls,st),m) ==
   R.after(p,r,tail,I.path(branch(p,i,b,ls,st,m)),m) : S.Value}:
  %Equal.sym(W.Slot,W.get(ls,s),W.Flag{b},flag) :
    {read(p,r,i,tail,ls,st,_,m) == R.after(p,r,tail,I.path(branch(p,i,b,ls,st,m)),m) : S.Value}
  R.selected(p,r,tail,branch(p,i,b,ls,st,m),m)

def text(b: Bool,+zs: List<&2,Nat>) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,b,45n <> zs,zs)

def Spelled(+wide: Bool,+p: D.Site,+r: D.Rest,+i: Nat,+j: Nat,+base: W.Locals,+tail: W.Code,
            +buf: I.Buffer,+top: Nat,+end: Nat,+mem: W.Locals,+bytes: List<&2,Nat>,+m: Nat,v: S.Value) -> Type:
  (&at:Nat -> (&ls:W.Locals ->
    {v == R.after(p,r,tail,run(ls,I.state(buf,top,D.digits(bytes,at,mem))),m) : S.Value} &
    {Nat.add(S.count(bytes),at) == end : Nat} &
    {W.get(ls,i) == W.Frame{at} : W.Slot} & {W.get(ls,j) == I.slot(wide,0n) : W.Slot} &
    I.tracked(wide,i,j,base,ls)))

def prefix(+wide: Bool,+p: D.Site,+r: D.Rest,+i: Nat,+j: Nat,+base: W.Locals,+tail: W.Code,
           +buf: I.Buffer,+top: Nat,+extra: Nat,+mem: W.Locals,+zs: List<&2,Nat>,+m: Nat,
           +ls: W.Locals,b: Bool,at: Nat,apart: {Nat.is_eq(j,i) == False{} : Bool},
           +span: {Nat.add(S.count(zs),at) == Nat.add(21n,extra) : Nat},
           pos: {W.get(ls,i) == W.Frame{at} : W.Slot},num: {W.get(ls,j) == I.slot(wide,0n) : W.Slot},
           prior: I.tracked(wide,i,j,base,ls),room: G.Le(Nat.add(21n,extra),top),short: G.Le(S.count(zs),20n)) ->
  Spelled(wide,p,r,i,j,base,tail,buf,top,Nat.add(21n,extra),mem,text(b,zs),m,
    R.after(p,r,tail,I.path(branch(p,i,b,ls,I.state(buf,top,D.digits(zs,at,mem)),m)),m)):
  match b at:
    case False{} a: (a,ls,{==},span,pos,num,prior)
    case True{} 0n:
      G.absurd(Spelled(wide,p,r,i,j,base,tail,buf,top,Nat.add(21n,extra),mem,45n <> zs,m,
        R.after(p,r,tail,I.path(branch(p,i,True{},ls,I.state(buf,top,D.digits(zs,0n,mem)),m)),m)),
        full(S.count(zs),extra,short,span))
    case True{} 1n++a:
      +ns : W.Locals = W.SetAt{i,W.Frame{a},ls}
      +old = D.digits(zs,1n+a,mem)
      +out = I.state(buf,top,W.SetAt{a,W.Small{45n},old})
      +end = Nat.add(21n,extra)
      ok = G.chain(1n+a,end,top,Text.size(S.count(zs),1n+a,end,span),room)
      (a,ns,
       %Equal.sym(W.Flow,I.path(W.leave(D.proceed(p,minus(i),run(ls,I.state(buf,top,old)),m,10n))),run(ns,out),
         sign(p,i,ls,buf,top,old,a,m,pos,ok)) :
         {R.after(p,r,tail,_,m) == R.after(p,r,tail,run(ns,out),m) : S.Value}
       {==},
       %A.right_succ(S.count(zs),a) : {_ == end : Nat} span,
       I.same(i,W.Frame{a},ls),
       Equal.trans(W.Slot,W.get(ns,j),W.get(ls,j),I.slot(wide,0n),I.skip(i,j,ls,W.Frame{a},apart),num),
       I.prefixed(wide,i,j,base,ls,a,prior))

def other(+i: Nat,+j: Nat,+k: Nat,+base: W.Locals,+ls: W.Locals,prior: I.kept(i,j,base,ls),
          left: {Nat.is_eq(k,i) == False{} : Bool},right: {Nat.is_eq(k,j) == False{} : Bool}) ->
  {W.get(ls,k) == W.get(base,k) : W.Slot}:
  (_,others) = prior
  others(k,left,right)

# Carry the callee-independent continuation through all the forks of
# the actual bounded interpreter. The sign flag survives every turn.
def finish(+wide: Bool,+p: D.Site,+r: D.Rest,+i: Nat,+j: Nat,+s: Nat,+b: Bool,+base: W.Locals,+tail: W.Code,
           +buf: I.Buffer,+top: Nat,+extra: Nat,+mem: W.Locals,+zs: List<&2,Nat>,+m: Nat,+f: W.Flow,
           apart: {Nat.is_eq(j,i) == False{} : Bool},left: {Nat.is_eq(s,i) == False{} : Bool},
           right: {Nat.is_eq(s,j) == False{} : Bool},flag: {W.get(base,s) == W.Flag{b} : W.Slot},
           room: G.Le(Nat.add(21n,extra),top),short: G.Le(S.count(zs),20n),
           ok: I.Written(wide,i,j,base,buf,top,Nat.add(21n,extra),mem,zs,f)) ->
  Spelled(wide,p,r,i,j,base,tail,buf,top,Nat.add(21n,extra),mem,text(b,zs),m,R.after(p,r,test(i,s,tail),f,m)):
  (+at,+ls,exit,+span,pos,num,prior) = ok
  +saved : I.tracked(wide,i,j,base,ls) = prior
  +eq = Equal.trans(W.Slot,W.get(ls,s),W.get(base,s),W.Flag{b},other(i,j,s,base,ls,I.visible(wide,i,j,base,ls,saved),left,right),flag)
  +end = Nat.add(21n,extra)
  +st = I.state(buf,top,D.digits(zs,at,mem))
  %Equal.sym(W.Flow,f,run(ls,st),exit) :
    Spelled(wide,p,r,i,j,base,tail,buf,top,end,mem,text(b,zs),m,R.after(p,r,test(i,s,tail),_,m))
  %Equal.sym(S.Value,R.after(p,r,test(i,s,tail),run(ls,st),m),R.after(p,r,tail,I.path(branch(p,i,b,ls,st,m)),m),
    choose(p,r,i,s,b,tail,ls,st,m,eq)) :
    Spelled(wide,p,r,i,j,base,tail,buf,top,end,mem,text(b,zs),m,_)
  prefix(wide,p,r,i,j,base,tail,buf,top,extra,mem,zs,m,ls,b,at,apart,span,pos,num,saved,room,short)

def apply(+wide: Bool,+p: D.Site,+r: D.Rest,+i: Nat,+j: Nat,+s: Nat,+b: Bool,+code: W.Code,+tail: W.Code,
          +base: W.Locals,+buf: I.Buffer,+top: Nat,+extra: Nat,+mem: W.Locals,+x: Nat,+m: Nat,
          site: R.Site(i,j,code),+apart: {Nat.is_eq(j,i) == False{} : Bool},
          left: {Nat.is_eq(s,i) == False{} : Bool},right: {Nat.is_eq(s,j) == False{} : Bool},
          flag: {W.get(base,s) == W.Flag{b} : W.Slot},fit: Z.Below(x,Z.weight(64n)),
          pos: {W.get(base,i) == W.Frame{Nat.add(21n,extra)} : W.Slot},
          num: {W.get(base,j) == I.slot(wide,x) : W.Slot},
          rooms: G.Le(Nat.add(21n,extra),top) & G.Le(Nat.add(21n,extra),top)) ->
  Spelled(wide,p,r,i,j,base,tail,buf,top,Nat.add(21n,extra),mem,text(b,S.digits_of(20n,x)),m,
    R.after(p,r,W.Loop{code,test(i,s,tail)},run(base,I.state(buf,top,mem)),m)):
  (room,again) = rooms
  +st = I.state(buf,top,mem)
  +flow = I.loop(19n,i,j,base,st,m)
  +end = Nat.add(21n,extra)
  +zs = S.digits_of(20n,x)
  eq = R.execute(p,r,i,j,code,test(i,s,tail),base,st,m,site)
  ok = I.written(wide,x,i,j,base,buf,top,1n+extra,mem,m,apart,fit,pos,num,room)
  %Equal.sym(S.Value,R.after(p,r,W.Loop{code,test(i,s,tail)},run(base,st),m),R.after(p,r,test(i,s,tail),flow,m),eq) :
    Spelled(wide,p,r,i,j,base,tail,buf,top,end,mem,text(b,zs),m,_)
  finish(wide,p,r,i,j,s,b,base,tail,buf,top,extra,mem,zs,m,flow,apart,left,right,flag,again,limit(x),ok)
