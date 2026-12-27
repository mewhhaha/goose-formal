import Base
import ./Bounds.bend as B
import ./Complement.bend as C
import ./DecimalSite.bend as D
import ./Grid.bend as G
import ./InlineAppend.bend as A
import ./InlineDigits.bend as I
import ./InlineFormat.bend as Format
import ./InlineRun.bend as R
import ./InlineSlice.bend as X
import ./InlineStart.bend as F
import ./InlineTail.bend as T
import ./InlineView.bend as V
import ./Links.bend as Use
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Threshold.bend as H
import ./Wasm.bend as W

def site() -> D.Site:
  D.Site{194n,259n,280n}

def closing() -> W.Code:
  W.Step{W.Get{8n},W.Step{W.WriteFrame{},W.End{}}}

def rest() -> D.Rest:
  D.Later{closing(),D.Returns{}}

def buffer(xs: List<&2,Nat>,ys: List<&2,Nat>,mem: W.Locals) -> W.State:
  A.complete(W.Saved{},xs,ys,194n,280n,mem)

def start(ls: W.Locals,xs: List<&2,Nat>,ys: List<&2,Nat>,mem: W.Locals) -> W.Flow:
  T.run(ls,buffer(xs,ys,mem))

def run(code: W.Code,ls: W.Locals,xs: List<&2,Nat>,ys: List<&2,Nat>,mem: W.Locals,m: Nat) -> S.Value:
  R.after(site(),rest(),code,start(ls,xs,ys,mem),m)

# Local 9 points to the copied row until t.count is loaded. It then
# becomes the temporary scratch pointer for the last two numbers.
def cursor(first: Bool) -> Nat:
  Bool.pick(Nat,first,13n,12n)

def sign(first: Bool) -> Nat:
  Bool.pick(Nat,first,12n,11n)

def end_slot(first: Bool) -> Nat:
  Bool.pick(Nat,first,11n,9n)

def offset(first: Bool,a: Nat) -> Nat:
  Bool.pick(Nat,first,180n,a)

def place(+first: Bool) -> V.Site:
  V.At{10n,3n,end_slot(first),sign(first),W.Small32{56n},W.Small{56n},W.Groups{126n,23n}}

def ready(+first: Bool,ls: W.Locals,a: Nat,x: Nat) -> W.Locals:
  W.SetAt{sign(first),W.Flag{False{}},W.SetAt{end_slot(first),W.Frame{offset(first,a)},W.SetAt{3n,W.Long{x},ls}}}

def begun(+first: Bool,ls: W.Locals,+a: Nat,+x: Nat) -> W.Locals:
  F.begun(False{},cursor(first),3n,sign(first),end_slot(first),ready(first,ls,a,x),offset(first,a),x)

def Pointer(first: Bool,ls: W.Locals) -> Type:
  match first:
    case True{}: {W.get(ls,9n) == W.Frame{0n} : W.Slot}
    case False{}: Unit

def Stable(first: Bool,+base: W.Locals,ptr: Nat,xs: List<&2,Nat>,+ls: W.Locals) -> Type:
  {W.shared(ls) == W.shared(base) : W.Locals} &
  {W.get(ls,0n) == W.get(base,0n) : W.Slot} &
  {W.get(ls,2n) == W.get(base,2n) : W.Slot} &
  {W.get(ls,8n) == W.Frame{0n} : W.Slot} &
  {W.get(ls,10n) == A.out(ptr,xs,194n) : W.Slot} &
  Pointer(first,ls)

def Count(first: Bool,mem: W.Locals,count: Nat) -> Type:
  match first:
    case True{}: {W.saved_word(16n,mem) == W.Long{count} : W.Slot}
    case False{}: Unit

# Even the longest signed decimal fits in 21 bytes. As the first
# scratch array ends at 212, all its stores lie beyond bytes 16..23.
def clear(+x: Nat,+at: Nat,span: {Nat.add(S.count(S.signed_digits(x)),at) == 212n : Nat}) ->
  G.Le(24n,at):
  +n = S.count(S.signed_digits(x))
  G.chain(45n,212n,Nat.add(21n,at),Unit{},
    %span : G.Le(_,Nat.add(21n,at))
    G.right(at,n,21n,Format.space(x,0n,21n,Unit{})))

def preserved(+zs: List<&2,Nat>,+at: Nat,+mem: W.Locals,fit: G.Le(24n,at)) ->
  {W.saved_word(16n,D.digits(zs,at,mem)) == W.saved_word(16n,mem) : W.Slot}:
  match zs:
    case Nil{}: {==}
    case +b <> +tail:
      Use.twice(G.Le(24n,at),
        {W.saved_word(16n,D.digits(b <> tail,at,mem)) == W.saved_word(16n,mem) : W.Slot},
        C.twice(24n,1n+at,fit),here => next =>
          %Equal.sym(Bool,Nat.is_le(24n,at),True{},H.le(24n,at,here)) :
            {Bool.pick(W.Slot,Bool.or(_,Nat.is_lt(at,16n)),W.saved_word(16n,D.digits(tail,1n+at,mem)),W.Unknown{}) ==
              W.saved_word(16n,mem) : W.Slot}
          preserved(tail,1n+at,mem,B.weaken(24n,1n+at,next)))

def memory(+first: Bool,+mem: W.Locals,+count: Nat,+x: Nat,+a: Nat,+at: Nat,
           span: {Nat.add(S.count(S.signed_digits(x)),at) == Nat.add(32n,offset(first,a)) : Nat},
           prior: Count(first,mem,count)) ->
  Count(first,D.digits(S.signed_digits(x),at,mem),count):
  match first:
    case False{}: Unit{}
    case True{}:
      Equal.trans(W.Slot,W.saved_word(16n,D.digits(S.signed_digits(x),at,mem)),W.saved_word(16n,mem),W.Long{count},
        preserved(S.signed_digits(x),at,mem,clear(x,at,span)),prior)

def same_image(+first: Bool,+ls: W.Locals,+x: Nat,b: Bool) ->
  {W.shared(F.converted(False{},3n,sign(first),b,ls,x)) == W.shared(ls) : W.Locals}:
  match b:
    case True{}: {==}
    case False{}: {==}

def prior(+first: Bool,+before: W.Locals,+after: W.Locals,kept: I.kept(cursor(first),3n,before,after)) ->
  {W.shared(after) == W.shared(before) : W.Locals}:
  (p,_) = kept
  p

def held(+first: Bool,+k: Nat,+a: Nat,+x: Nat,+w: W.Slot,+ls: W.Locals,+ns: W.Locals,
         track: I.tracked(False{},cursor(first),3n,begun(first,ls,a,x),ns),
         +ki: F.different(k,cursor(first)),+kj: F.different(k,3n),ks: F.different(k,sign(first)),+uk: F.different(end_slot(first),k),
         value: {W.get(ready(first,ls,a,x),k) == w : W.Slot}) ->
  {W.get(X.saved(end_slot(first),S.count(S.signed_digits(x)),ns),k) == w : W.Slot}:
  +b = Z.high(63n,x)
  +start = ready(first,ls,a,x)
  +middle = F.converted(False{},3n,sign(first),b,start,x)
  +end = Nat.add(32n,offset(first,a))
  +base = F.saved(cursor(first),end_slot(first),end,middle)
  X.retained(end_slot(first),k,ns,S.count(S.signed_digits(x)),w,uk,
    Format.read(False{},cursor(first),3n,k,base,ns,w,track,ki,kj,
      F.preserved(cursor(first),end_slot(first),k,end,middle,w,ki,uk,
        Equal.trans(W.Slot,W.get(middle,k),W.get(start,k),w,F.unchanged(False{},3n,sign(first),k,b,start,x,kj,ks),value))))

def kept_with(+first: Bool,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+ns: W.Locals,+a: Nat,+x: Nat,
         +track: I.tracked(False{},cursor(first),3n,begun(first,ls,a,x),ns),
              image: {W.shared(ns) == W.shared(base) : W.Locals},stable: Stable(first,base,ptr,xs,ls)) ->
  Stable(first,base,ptr,xs,X.saved(end_slot(first),S.count(S.signed_digits(x)),ns)):
  match first:
    case True{}:
      (_,record,index,frame,out,row) = stable
      (image,
       held(True{},0n,a,x,W.get(base,0n),ls,ns,track,{==},{==},{==},{==},record),
       held(True{},2n,a,x,W.get(base,2n),ls,ns,track,{==},{==},{==},{==},index),
       held(True{},8n,a,x,W.Frame{0n},ls,ns,track,{==},{==},{==},{==},frame),
       held(True{},10n,a,x,A.out(ptr,xs,194n),ls,ns,track,{==},{==},{==},{==},out),
       held(True{},9n,a,x,W.Frame{0n},ls,ns,track,{==},{==},{==},{==},row))
    case False{}:
      (_,record,index,frame,out,row) = stable
      (image,
       held(False{},0n,a,x,W.get(base,0n),ls,ns,track,{==},{==},{==},{==},record),
       held(False{},2n,a,x,W.get(base,2n),ls,ns,track,{==},{==},{==},{==},index),
       held(False{},8n,a,x,W.Frame{0n},ls,ns,track,{==},{==},{==},{==},frame),
       held(False{},10n,a,x,A.out(ptr,xs,194n),ls,ns,track,{==},{==},{==},{==},out),
       Unit{})

def kept(+first: Bool,+base: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+ns: W.Locals,+a: Nat,+x: Nat,
         +track: I.tracked(False{},cursor(first),3n,begun(first,ls,a,x),ns),stable: Stable(first,base,ptr,xs,ls)) ->
  Stable(first,base,ptr,xs,X.saved(end_slot(first),S.count(S.signed_digits(x)),ns)):
  (+shared,record,index,frame,out,row) = stable
  +start = begun(first,ls,a,x)
  same = prior(first,start,ns,I.visible(False{},cursor(first),3n,start,ns,track))
  image = Equal.trans(W.Locals,W.shared(ns),W.shared(start),W.shared(base),same,
    Equal.trans(W.Locals,W.shared(start),W.shared(ls),W.shared(base),
      same_image(first,ready(first,ls,a,x),x,Z.high(63n,x)),shared))
  kept_with(first,base,ptr,xs,ls,ns,a,x,track,image,(shared,record,index,frame,out,row))
