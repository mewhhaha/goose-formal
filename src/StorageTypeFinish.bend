import Base
import ./CodeJoin.bend as J
import ./DecimalSite.bend as D
import ./Grid.bend as G
import ./InlineAppend.bend as A
import ./InlineDigits.bend as I
import ./InlineFormat.bend as Format
import ./InlineLiteral.bend as L
import ./InlinePush.bend as P
import ./InlineRun.bend as R
import ./InlineSlice.bend as X
import ./InlineStart.bend as F
import ./InlineTail.bend as T
import ./InlineText.bend as H
import ./InlineView.bend as V
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./StorageTypeFlow.bend as O
import ./StorageTypeText.bend as Text
import ./Store.bend as Store
import ./Wasm.bend as W

def buffer(xs: List<&2,Nat>,ys: List<&2,Nat>,mem: W.Locals) -> W.State:
  A.complete(W.Saved{},xs,ys,70n,64n,mem)

def done(+ls: W.Locals,+pre: List<&2,Nat>,+ys: List<&2,Nat>,+mem: W.Locals,+m: Nat,
         frame: {W.get(ls,5n) == W.Frame{0n} : W.Slot}) ->
  {R.after(O.site(),O.later(),W.End{},T.run(ls,buffer(pre,ys,mem)),m) ==
   S.Good{S.Buffer{pre,ys}} : S.Value}:
  +st = buffer(pre,ys,mem)
  %Equal.sym(W.Slot,W.get(ls,5n),W.Frame{0n},frame) :
    {R.after(O.site(),D.Returns{},W.Step{W.WriteFrame{},W.End{}},W.push(_,ls,W.EmptyStack{},st),m) ==
     S.Good{S.Buffer{pre,ys}} : S.Value}
  P.observed(pre,ys,70n)

def before(+ls: W.Locals,a: Nat,+x: Nat) -> W.Locals:
  F.begun(False{},7n,11n,6n,4n,ls,a,x)

def after(+ls: W.Locals,x: Nat) -> W.Locals:
  X.saved(4n,S.count(S.signed_digits(x)),ls)

def kept(+k: Nat,+w: W.Slot,+ls: W.Locals,+a: Nat,+x: Nat,+ns: W.Locals,
         track: I.tracked(False{},7n,11n,before(ls,a,x),ns),
         +ki: F.different(k,7n),+kj: F.different(k,11n),ks: F.different(k,6n),+uk: F.different(4n,k),
         source: {W.get(ls,k) == w : W.Slot}) ->
  {W.get(after(ns,x),k) == w : W.Slot}:
  +b = Z.high(63n,x)
  +middle = F.converted(False{},11n,6n,b,ls,x)
  +end = Nat.add(32n,a)
  X.retained(4n,k,ns,S.count(S.signed_digits(x)),w,uk,
    Format.read(False{},7n,11n,k,before(ls,a,x),ns,w,track,ki,kj,
      F.preserved(7n,4n,k,end,middle,w,ki,uk,
        Equal.trans(W.Slot,W.get(middle,k),W.get(ls,k),w,F.unchanged(False{},11n,6n,k,b,ls,x,kj,ks),source))))

def digits(+r: D.Rest,+tail: W.Code,+ls: W.Locals,+a: Nat,+x: Nat,+pre: List<&2,Nat>,+ys: List<&2,Nat>,
           +m: Nat,+v: S.Value) -> Type:
  Format.Appended(False{},O.site(),r,7n,11n,4n,before(ls,a,x),tail,W.Saved{},pre,ys,70n,64n,
    Nat.add(32n,a),W.BaseLocals{},S.signed_digits(x),m,v)

# The last 32 bytes of the frame contain the formatted type identifier.
def plain(+ls: W.Locals,+pre: List<&2,Nat>,+i: Nat,+m: Nat,+v: S.Value,
          frame: {W.get(ls,5n) == W.Frame{0n} : W.Slot},
          proof: digits(O.later(),W.End{},ls,32n,i,pre,O.plain(),m,v)) ->
  {v == S.Good{S.Buffer{pre,Text.generic(i)}} : S.Value}:
  (+at,+ns,eq,_,_,_,track) = proof
  +mem = D.digits(S.signed_digits(i),at,W.BaseLocals{})
  Equal.trans(S.Value,v,R.after(O.site(),O.later(),W.End{},T.run(after(ns,i),buffer(pre,Text.generic(i),mem)),m),
    S.Good{S.Buffer{pre,Text.generic(i)}},eq,
    done(after(ns,i),pre,Text.generic(i),mem,m,kept(5n,W.Frame{0n},ls,32n,i,ns,track,{==},{==},{==},{==},frame)))

# The other field is followed by the two static bytes "_t".
def place() -> V.Site:
  V.At{3n,11n,4n,6n,W.Large32{W.Groups{15n,4n}},W.Large{W.number(W.Groups{15n,4n})},W.Groups{126n,23n}}

def suffix(body: W.Code) -> J.Prefix:
  V.lead(place(),body,23n,24n,7n,2n)

def out() -> W.Code:
  W.Step{W.Br{1n},W.End{}}

def enough(+x: Nat) -> G.Le(Nat.add(S.count(S.concat(O.sized(),S.signed_digits(x))),2n),70n):
  +data = S.signed_digits(x)
  %Equal.sym(Nat,S.count(S.concat(O.sized(),data)),Nat.add(4n,S.count(data)),Store.count(O.sized(),data)) :
    G.Le(Nat.add(_,2n),70n)
  G.right(2n,Nat.add(4n,S.count(data)),68n,Format.space(x,4n,68n,Unit{}))

def exit(+fall: W.Code,+ls: W.Locals,+pre: List<&2,Nat>,+ys: List<&2,Nat>,+mem: W.Locals,+m: Nat,
         frame: {W.get(ls,5n) == W.Frame{0n} : W.Slot}) ->
  {R.after(O.site(),D.Later{W.Step{W.Get{1n},fall},O.later()},out(),T.run(ls,buffer(pre,ys,mem)),m) ==
   S.Good{S.Buffer{pre,ys}} : S.Value}:
  done(ls,pre,ys,mem,m,frame)

def end_bytes() -> List<&2,Nat>:
  [95n,116n]

def image(+ls: W.Locals,+addr: Nat) -> Type:
  {W.read_view(ls,23n,24n,7n,2n) == W.Packed{addr,2n,end_bytes()} : W.Slot}

def initial_image(+ls: W.Locals,+x: Nat,b: Bool) ->
  {W.shared(F.converted(False{},11n,6n,b,ls,x)) == W.shared(ls) : W.Locals}:
  match b:
    case True{}: {==}
    case False{}: {==}

def retained(+ls: W.Locals,+ns: W.Locals,p: I.kept(7n,11n,ls,ns)) ->
  {W.shared(ns) == W.shared(ls) : W.Locals}:
  (same,_) = p
  same

def still(+ls: W.Locals,+ns: W.Locals,+x: Nat,+addr: Nat,
          track: I.tracked(False{},7n,11n,before(ls,0n,x),ns),input: image(W.shared(ls),addr)) ->
  image(after(ns,x),addr):
  shared = retained(before(ls,0n,x),ns,I.visible(False{},7n,11n,before(ls,0n,x),ns,track))
  +out = after(ns,x)
  %Equal.sym(W.Slot,W.read_view(out,23n,24n,7n,2n),W.read_view(W.shared(out),23n,24n,7n,2n),H.common(out,23n,24n,7n,2n)) :
    {_ == W.Packed{addr,2n,end_bytes()} : W.Slot}
  %Equal.sym(W.Locals,W.shared(ns),W.shared(before(ls,0n,x)),shared) :
    image(_,addr)
  %Equal.sym(W.Locals,W.shared(before(ls,0n,x)),W.shared(ls),initial_image(ls,x,Z.high(63n,x))) :
    image(_,addr)
  input

def skip(fall: W.Code) -> D.Rest:
  D.Later{W.Step{W.Get{1n},fall},O.later()}

def ending(+body: W.Code,+fall: W.Code,+ls: W.Locals,+pre: List<&2,Nat>,+x: Nat,+ptr: Nat,+m: Nat,
           +mem: W.Locals,+addr: Nat,layout: V.Layout(place(),body),proof: L.Helper(body),input: image(ls,addr),
           frame: {W.get(ls,5n) == W.Frame{0n} : W.Slot},dest: {W.get(ls,3n) == A.out(ptr,pre,70n) : W.Slot}) ->
  {R.after(O.site(),skip(fall),J.emit(suffix(body),out()),
     T.run(ls,buffer(pre,S.concat(O.sized(),S.signed_digits(x)),mem)),m) ==
   S.Good{S.Buffer{pre,S.concat(S.concat(O.sized(),S.signed_digits(x)),end_bytes())}} : S.Value}:
  +ys = S.concat(O.sized(),S.signed_digits(x))
  +zs = S.concat(ys,end_bytes())
  +ns = V.slots(place(),ls,addr,end_bytes())
  +start = T.run(ls,buffer(pre,ys,mem))
  +end = T.run(ns,buffer(pre,zs,mem))
  step = V.append(O.site(),place(),body,23n,24n,7n,2n,ls,ptr,m,W.Saved{},pre,ys,70n,64n,mem,addr,end_bytes(),
    layout,proof,input,dest,enough(x))
  Equal.trans(S.Value,R.after(O.site(),skip(fall),J.emit(suffix(body),out()),start,m),
    R.after(O.site(),skip(fall),out(),end,m),S.Good{S.Buffer{pre,zs}},
    R.forward(O.site(),skip(fall),suffix(body),out(),start,end,m,step),exit(fall,ns,pre,zs,mem,m,frame))

def integer(+body: W.Code,+fall: W.Code,+ls: W.Locals,+pre: List<&2,Nat>,+n: Nat,+ptr: Nat,+m: Nat,+addr: Nat,
            +v: S.Value,layout: V.Layout(place(),body),helper: L.Helper(body),input: image(W.shared(ls),addr),
            frame: {W.get(ls,5n) == W.Frame{0n} : W.Slot},dest: {W.get(ls,3n) == A.out(ptr,pre,70n) : W.Slot},
            proof: digits(skip(fall),J.emit(suffix(body),out()),ls,0n,S.multiply(64n,n,8n),pre,O.sized(),m,v)) ->
  {v == S.Good{S.Buffer{pre,Text.integer(n)}} : S.Value}:
  (+at,+ns,eq,_,_,_,history) = proof
  +x = S.multiply(64n,n,8n)
  +track : I.tracked(False{},7n,11n,before(ls,0n,x),ns) = history
  +mem = D.digits(S.signed_digits(x),at,W.BaseLocals{})
  +ys = S.concat(O.sized(),S.signed_digits(x))
  +first = T.run(after(ns,x),buffer(pre,ys,mem))
  Equal.trans(S.Value,v,R.after(O.site(),skip(fall),J.emit(suffix(body),out()),first,m),
    S.Good{S.Buffer{pre,Text.integer(n)}},eq,
    ending(body,fall,after(ns,x),pre,x,ptr,m,mem,addr,layout,helper,
      still(ls,ns,x,addr,track,input),
      kept(5n,W.Frame{0n},ls,0n,x,ns,track,{==},{==},{==},{==},frame),
      kept(3n,A.out(ptr,pre,70n),ls,0n,x,ns,track,{==},{==},{==},{==},dest)))
