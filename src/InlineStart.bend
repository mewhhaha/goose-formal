import Base
import ./Bounds.bend as A
import ./Complement.bend as C
import ./ConstantWrap.bend as Wrap
import ./DecimalSigned.bend as Signed
import ./DecimalSite.bend as D
import ./Enlarge.bend as L
import ./Grid.bend as G
import ./InlineDigits.bend as I
import ./InlineRun.bend as R
import ./InlineTail.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Threshold.bend as H
import ./Wasm.bend as W

# The optimizer tests the sign, negates in i64 (including the minimum),
# then points both the end local and the moving cursor at frame + 32.
def negate(+j: Nat) -> W.Code:
  W.Step{W.Const64{0n},W.Step{W.Get{j},W.Step{W.Sub64{},W.Step{W.Set{j},W.End{}}}}}

def save(+i: Nat,+u: Nat,next: W.Code) -> W.Code:
  W.Step{W.Small32{32n},W.Step{W.Add32{},W.Step{W.Tee{u},W.Step{W.Set{i},next}}}}

def setup(+i: Nat,+u: Nat,next: W.Code) -> W.Code:
  W.Step{W.Get{u},save(i,u,next)}

def compare(+j: Nat,+s: Nat,next: W.Code) -> W.Code:
  W.Step{W.Const64{0n},W.Step{W.LtS64{},W.Step{W.Tee{s},W.IfVoid{negate(j),next}}}}

def start(+i: Nat,+j: Nat,+s: Nat,+u: Nat,next: W.Code) -> W.Code:
  W.Step{W.Get{j},compare(j,s,setup(i,u,next))}

def negative(b: Bool,x: Nat) -> {Cmp.is_lt(Z.order(b,False{},x,0n)) == b : Bool}:
  match b x:
    case True{} _: {==}
    case False{} 0n: {==}
    case False{} 1n+y: {==}

def absolute(+k: Nat,b: Bool,+x: Nat) -> Nat:
  Bool.pick(Nat,b,S.difference(k,0n,x),x)

def small(+k: Nat,x: Nat) -> Z.Below(S.difference(k,0n,x),Z.weight(k)):
  match x:
    case 0n: %Equal.sym(Nat,Z.weight(k),1n+Z.mask(k),Wrap.successor(k)) : Z.Below(0n,_) Unit{}
    case 1n+y: Signed.strict(k,y)

# The interpreter accepts Nat inputs. A clear sign bounds the original
# input. Otherwise subtracting it from the modulus bounds the magnitude.
def magnitude(+k: Nat,b: Bool,+x: Nat,sign: {Z.high(k,x) == b : Bool}) ->
  Z.Below(absolute(1n+k,b,x),Z.weight(1n+k)):
  match b:
    case True{}: small(1n+k,x)
    case False{}: L.below(1n+k,x,L.next(k,x,sign))

def signed(+k: Nat,b: Bool,+x: Nat) ->
  {T.text(b,S.digits_of(20n,absolute(k,b,x))) ==
   Bool.pick(List<&2,Nat>,b,45n <> S.digits_of(20n,S.difference(k,0n,x)),S.digits_of(20n,x)) : List<&2,Nat>}:
  match b:
    case True{}: {==}
    case False{}: {==}

def marked(+s: Nat,b: Bool,ls: W.Locals) -> W.Locals:
  W.SetAt{s,W.Flag{b},ls}

def converted(+wide: Bool,+j: Nat,+s: Nat,+b: Bool,+ls: W.Locals,x: Nat) -> W.Locals:
  +ns = marked(s,b,ls)
  Bool.pick(W.Locals,b,W.SetAt{j,I.slot(wide,S.difference(64n,0n,x)),ns},ns)

def pushed(+p: D.Site,+j: Nat,ls: W.Locals,st: W.State,w: W.Slot,m: Nat) -> W.Flow:
  D.proceed(p,W.Step{W.Sub64{},W.Step{W.Set{j},W.End{}}},
    W.push(w,ls,W.Push{W.Long{0n},W.EmptyStack{}},st),m,10n)

def branch_sign(+p: D.Site,+j: Nat,flag: Bool,+ls: W.Locals,+st: W.State,m: Nat) -> W.Flow:
  W.Fork{flag,W.leave(D.proceed(p,negate(j),T.run(ls,st),m,10n)),T.run(ls,st)}

def negated(wide: Bool,+p: D.Site,+j: Nat,+ls: W.Locals,+st: W.State,+x: Nat,+m: Nat) ->
  {I.path(W.leave(pushed(p,j,ls,st,I.slot(wide,x),m))) ==
   T.run(W.SetAt{j,I.slot(wide,S.difference(64n,0n,x)),ls},st) : W.Flow}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def converted_path(+wide: Bool,+p: D.Site,+j: Nat,+s: Nat,b: Bool,+ls: W.Locals,+st: W.State,+x: Nat,+m: Nat,
                   sep: {Nat.is_eq(j,s) == False{} : Bool},num: {W.get(ls,j) == I.slot(wide,x) : W.Slot}) ->
  {I.path(branch_sign(p,j,b,marked(s,b,ls),st,m)) == T.run(converted(wide,j,s,b,ls,x),st) : W.Flow}:
  match b:
    case False{}: {==}
    case True{}:
      +ns = marked(s,True{},ls)
      +eq = Equal.trans(W.Slot,W.get(ns,j),W.get(ls,j),I.slot(wide,x),I.skip(s,j,ls,W.Flag{True{}},sep),num)
      %Equal.sym(W.Slot,W.get(ns,j),I.slot(wide,x),eq) :
        {I.path(W.leave(pushed(p,j,ns,st,_,m))) == T.run(converted(wide,j,s,True{},ls,x),st) : W.Flow}
      negated(wide,p,j,ns,st,x,m)

def inspect(+p: D.Site,+r: D.Rest,+j: Nat,+s: Nat,next: W.Code,ls: W.Locals,st: W.State,w: W.Slot,+m: Nat) -> S.Value:
  D.settle(p,r,D.proceed(p,compare(j,s,next),W.push(w,ls,W.EmptyStack{},st),m,10n),m,10n)

def tested(+p: D.Site,+r: D.Rest,+j: Nat,+s: Nat,+next: W.Code,+ls: W.Locals,+st: W.State,+b: Bool,+m: Nat) -> S.Value:
  R.after(p,r,next,branch_sign(p,j,b,marked(s,b,ls),st,m),m)

def compared(wide: Bool,+p: D.Site,+r: D.Rest,+j: Nat,+s: Nat,+next: W.Code,+ls: W.Locals,+st: W.State,+x: Nat,+m: Nat) ->
  {inspect(p,r,j,s,next,ls,st,I.slot(wide,x),m) == tested(p,r,j,s,next,ls,st,Cmp.is_lt(Z.compare(x,0n)),m) : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def converted_step(+wide: Bool,+p: D.Site,+r: D.Rest,+j: Nat,+s: Nat,+next: W.Code,+ls: W.Locals,+st: W.State,+x: Nat,+m: Nat,
                   sep: {Nat.is_eq(j,s) == False{} : Bool},+num: {W.get(ls,j) == I.slot(wide,x) : W.Slot}) ->
  {R.after(p,r,W.Step{W.Get{j},compare(j,s,next)},T.run(ls,st),m) ==
   R.after(p,r,next,T.run(converted(wide,j,s,Z.high(63n,x),ls,x),st),m) : S.Value}:
  +b = Z.high(63n,x)
  +out = T.run(converted(wide,j,s,b,ls,x),st)
  +f = branch_sign(p,j,b,marked(s,b,ls),st,m)
  %Equal.sym(W.Slot,W.get(ls,j),I.slot(wide,x),num) :
    {inspect(p,r,j,s,next,ls,st,_,m) == R.after(p,r,next,out,m) : S.Value}
  %Equal.sym(S.Value,inspect(p,r,j,s,next,ls,st,I.slot(wide,x),m),tested(p,r,j,s,next,ls,st,Cmp.is_lt(Z.compare(x,0n)),m),
    compared(wide,p,r,j,s,next,ls,st,x,m)) :
    {_ == R.after(p,r,next,out,m) : S.Value}
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(x,0n)),b,negative(b,x)) :
    {tested(p,r,j,s,next,ls,st,_,m) == R.after(p,r,next,out,m) : S.Value}
  %converted_path(wide,p,j,s,b,ls,st,x,m,sep,num) :
    {R.after(p,r,next,f,m) == R.after(p,r,next,_,m) : S.Value}
  R.selected(p,r,next,f,m)

def saved(+i: Nat,+u: Nat,+end: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{i,W.Frame{end},W.SetAt{u,W.Frame{end},ls}}

def addressed(+p: D.Site,+r: D.Rest,+i: Nat,+u: Nat,next: W.Code,ls: W.Locals,st: W.State,w: W.Slot,+m: Nat) -> S.Value:
  D.settle(p,r,D.proceed(p,save(i,u,next),W.push(w,ls,W.EmptyStack{},st),m,10n),m,10n)

def finish(+i: Nat,+u: Nat,next: W.Code) -> W.Code:
  W.Step{W.Tee{u},W.Step{W.Set{i},next}}

def ready(+ls: W.Locals,st: W.State,end: Nat) -> W.Flow:
  W.Run{ls,W.Push{W.Frame{end},W.EmptyStack{}},st}

def checked(+p: D.Site,+r: D.Rest,+i: Nat,+u: Nat,+next: W.Code,+ls: W.Locals,+st: W.State,+end: Nat,+m: Nat,
            room: G.Le(end,D.budget(p))) ->
  {R.after(p,r,finish(i,u,next),W.Fork{Nat.is_le(end,D.budget(p)),ready(ls,st,end),W.Trap{}},m) ==
   R.after(p,r,next,T.run(saved(i,u,end,ls),st),m) : S.Value}:
  +test = Nat.is_le(end,D.budget(p))
  +step = finish(i,u,next)
  +out = T.run(saved(i,u,end,ls),st)
  %Equal.sym(Bool,test,True{},H.le(end,D.budget(p),room)) :
    {R.after(p,r,step,W.Fork{_,ready(ls,st,end),W.Trap{}},m) == R.after(p,r,next,out,m) : S.Value}
  R.selected(p,r,step,W.Fork{True{},ready(ls,st,end),W.Trap{}},m)

def setup_step(+p: D.Site,+r: D.Rest,+i: Nat,+u: Nat,+next: W.Code,+ls: W.Locals,+st: W.State,+a: Nat,+m: Nat,
               loc: {W.get(ls,u) == W.Frame{a} : W.Slot},room: G.Le(Nat.add(a,32n),D.budget(p))) ->
  {R.after(p,r,setup(i,u,next),T.run(ls,st),m) ==
   R.after(p,r,next,T.run(saved(i,u,Nat.add(a,32n),ls),st),m) : S.Value}:
  %Equal.sym(W.Slot,W.get(ls,u),W.Frame{a},loc) :
    {addressed(p,r,i,u,next,ls,st,_,m) == R.after(p,r,next,T.run(saved(i,u,Nat.add(a,32n),ls),st),m) : S.Value}
  checked(p,r,i,u,next,ls,st,Nat.add(a,32n),m,room)

def different(+i: Nat,+j: Nat) -> Data:
  {Nat.is_eq(i,j) == False{} : Bool}

def Slots(+i: Nat,+j: Nat,+s: Nat,+u: Nat) -> Type:
  different(j,i) & different(s,i) & different(s,j) & different(u,i) & different(u,j) & different(u,s)

def unchanged(+wide: Bool,+j: Nat,+s: Nat,+u: Nat,b: Bool,+ls: W.Locals,+x: Nat,
              uj: different(u,j),us: different(u,s)) ->
  {W.get(converted(wide,j,s,b,ls,x),u) == W.get(ls,u) : W.Slot}:
  match b:
    case True{}:
      +v : W.Slot = I.slot(wide,S.difference(64n,0n,x))
      +ns = marked(s,True{},ls)
      Equal.trans(W.Slot,W.get(W.SetAt{j,v,ns},u),W.get(ns,u),W.get(ls,u),
        I.skip(j,u,ns,v,uj),I.skip(s,u,ls,W.Flag{True{}},us))
    case False{}: I.skip(s,u,ls,W.Flag{False{}},us)

def number(+wide: Bool,+j: Nat,+s: Nat,b: Bool,+ls: W.Locals,+x: Nat,
           sj: different(s,j),num: {W.get(ls,j) == I.slot(wide,x) : W.Slot}) ->
  {W.get(converted(wide,j,s,b,ls,x),j) == I.slot(wide,absolute(64n,b,x)) : W.Slot}:
  match b:
    case True{}: I.same(j,I.slot(wide,S.difference(64n,0n,x)),marked(s,True{},ls))
    case False{}:
      Equal.trans(W.Slot,W.get(marked(s,False{},ls),j),W.get(ls,j),I.slot(wide,x),
        I.skip(s,j,ls,W.Flag{False{}},I.reverse(j,s,sj)),num)

def flag(+wide: Bool,+j: Nat,+s: Nat,b: Bool,+ls: W.Locals,+x: Nat,sj: different(s,j)) ->
  {W.get(converted(wide,j,s,b,ls,x),s) == W.Flag{b} : W.Slot}:
  match b:
    case True{}:
      +v : W.Slot = I.slot(wide,S.difference(64n,0n,x))
      +ns = marked(s,True{},ls)
      Equal.trans(W.Slot,W.get(W.SetAt{j,v,ns},s),W.get(ns,s),W.Flag{True{}},
        I.skip(j,s,ns,v,sj),I.same(s,W.Flag{True{}},ls))
    case False{}: I.same(s,W.Flag{False{}},ls)

def preserved(+i: Nat,+u: Nat,+k: Nat,+end: Nat,+ls: W.Locals,+w: W.Slot,
              ki: different(k,i),uk: different(u,k),value: {W.get(ls,k) == w : W.Slot}) ->
  {W.get(saved(i,u,end,ls),k) == w : W.Slot}:
  +ns : W.Locals = W.SetAt{u,W.Frame{end},ls}
  Equal.trans(W.Slot,W.get(saved(i,u,end,ls),k),W.get(ns,k),w,I.skip(i,k,ns,W.Frame{end},ki),
    Equal.trans(W.Slot,W.get(ns,k),W.get(ls,k),w,I.skip(u,k,ls,W.Frame{end},I.reverse(k,u,uk)),value))

def begun(+wide: Bool,+i: Nat,+j: Nat,+s: Nat,+u: Nat,+ls: W.Locals,a: Nat,+x: Nat) -> W.Locals:
  saved(i,u,Nat.add(32n,a),converted(wide,j,s,Z.high(63n,x),ls,x))

def begin(+wide: Bool,+p: D.Site,+r: D.Rest,+i: Nat,+j: Nat,+s: Nat,+u: Nat,+next: W.Code,+ls: W.Locals,
          +st: W.State,+a: Nat,+x: Nat,+m: Nat,
          sj: different(s,j),uj: different(u,j),us: different(u,s),
          loc: {W.get(ls,u) == W.Frame{a} : W.Slot},num: {W.get(ls,j) == I.slot(wide,x) : W.Slot},
          room: G.Le(Nat.add(32n,a),D.budget(p))) ->
  {R.after(p,r,start(i,j,s,u,next),T.run(ls,st),m) ==
   R.after(p,r,next,T.run(begun(wide,i,j,s,u,ls,a,x),st),m) : S.Value}:
  +b = Z.high(63n,x)
  +ns = converted(wide,j,s,b,ls,x)
  +step = setup(i,u,next)
  +out = R.after(p,r,next,T.run(begun(wide,i,j,s,u,ls,a,x),st),m)
  +moved = Equal.trans(W.Slot,W.get(ns,u),W.get(ls,u),W.Frame{a},unchanged(wide,j,s,u,b,ls,x,uj,us),loc)
  %Equal.sym(S.Value,R.after(p,r,start(i,j,s,u,next),T.run(ls,st),m),R.after(p,r,step,T.run(ns,st),m),
    converted_step(wide,p,r,j,s,step,ls,st,x,m,I.reverse(j,s,sj),num)) :
    {_ == out : S.Value}
  %A.swap(a,32n) :
    {R.after(p,r,step,T.run(ns,st),m) == R.after(p,r,next,T.run(saved(i,u,_,ns),st),m) : S.Value}
  setup_step(p,r,i,u,next,ns,st,a,m,moved,%Equal.sym(Nat,Nat.add(a,32n),Nat.add(32n,a),A.swap(a,32n)) : G.Le(_,D.budget(p)) room)

def body(+i: Nat,+j: Nat,+s: Nat,+u: Nat,ops: W.Code,tail: W.Code) -> W.Code:
  start(i,j,s,u,W.Loop{ops,T.test(i,s,tail)})

# The complete path from the signed comparison to the byte span passed
# to append. The caller needs no extra premise on the input word.
def apply(+wide: Bool,+p: D.Site,+r: D.Rest,+i: Nat,+j: Nat,+s: Nat,+u: Nat,+ops: W.Code,+tail: W.Code,
          +ls: W.Locals,+buf: I.Buffer,+top: Nat,+a: Nat,+mem: W.Locals,+x: Nat,+m: Nat,
          site: R.Site(i,j,ops),slots: Slots(i,j,s,u),
          loc: {W.get(ls,u) == W.Frame{a} : W.Slot},+num: {W.get(ls,j) == I.slot(wide,x) : W.Slot},
          budget: G.Le(Nat.add(32n,a),D.budget(p)),room: G.Le(Nat.add(32n,a),top)) ->
  T.Spelled(wide,p,r,i,j,begun(wide,i,j,s,u,ls,a,x),tail,buf,top,Nat.add(32n,a),mem,S.signed_digits(x),m,
    R.after(p,r,body(i,j,s,u,ops,tail),T.run(ls,I.state(buf,top,mem)),m)):
  (+ji,+si,+sj,ui,+uj,us) = slots
  +us : different(u,s) = us
  +b = Z.high(63n,x)
  +end = Nat.add(32n,a)
  +st = I.state(buf,top,mem)
  +ns = converted(wide,j,s,b,ls,x)
  +base = saved(i,u,end,ns)
  +next : W.Code = W.Loop{ops,T.test(i,s,tail)}
  +value = R.after(p,r,next,T.run(base,st),m)
  %Equal.sym(S.Value,R.after(p,r,body(i,j,s,u,ops,tail),T.run(ls,st),m),value,
    begin(wide,p,r,i,j,s,u,next,ls,st,a,x,m,sj,uj,us,loc,num,budget)) :
    T.Spelled(wide,p,r,i,j,base,tail,buf,top,end,mem,S.signed_digits(x),m,_)
  %signed(64n,b,x) :
    T.Spelled(wide,p,r,i,j,base,tail,buf,top,end,mem,_,m,value)
  T.apply(wide,p,r,i,j,s,b,ops,tail,base,buf,top,Nat.add(11n,a),mem,absolute(64n,b,x),m,site,ji,si,sj,
    preserved(i,u,s,end,ns,W.Flag{b},si,us,flag(wide,j,s,b,ls,x,sj)),magnitude(63n,b,x,{==}),
    I.same(i,W.Frame{end},W.SetAt{u,W.Frame{end},ns}),
    preserved(i,u,j,end,ns,I.slot(wide,absolute(64n,b,x)),ji,uj,number(wide,j,s,b,ls,x,sj,num)),C.twice(end,1n+top,room))
